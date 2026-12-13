import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

/-! The equatorial value of the sixth-order rotation operator on the polynomial seed. -/

namespace CRSpheres

open MvPolynomial

noncomputable section

abbrev Poly3 := MvPolynomial (Fin 3) ℂ

local notation "x₀" => (X (0 : Fin 3) : Poly3)
local notation "y₀" => (X (1 : Fin 3) : Poly3)
local notation "z₀" => (X (2 : Fin 3) : Poly3)

/-- Rotation in the plane spanned by coordinate `j` and the vertical coordinate. -/
def rotation {R : Type*} [CommRing R] (j : Fin 3) :
    Derivation R (MvPolynomial (Fin 3) R) (MvPolynomial (Fin 3) R) :=
  (X 2 : MvPolynomial (Fin 3) R) • pderiv j - (X j : MvPolynomial (Fin 3) R) • pderiv 2

def K : Derivation ℂ Poly3 Poly3 := rotation 0 + Complex.I • rotation 1
def L : Derivation ℂ Poly3 Poly3 := rotation 0 - Complex.I • rotation 1

/-- First apply `L` twice, then apply `K` four times. -/
def T (p : Poly3) : Poly3 := K (K (K (K (L (L p)))))

def phi0 : Poly3 := -x₀ * y₀ * (1 + z₀ ^ 2) ^ 2

/-- The horizontal complex coordinate on the real sphere. -/
def zeta : Poly3 := x₀ + C Complex.I * y₀

/-- Its conjugate on real points, represented as an ambient polynomial. -/
def zetaBar : Poly3 := x₀ - C Complex.I * y₀

private lemma i_sq : (C Complex.I : Poly3) ^ 2 = -1 := by
  rw [← map_pow, Complex.I_sq, map_neg, map_one]

theorem rotation_coordinates :
    K zeta = 0 ∧ K zetaBar = 2 * z₀ ∧ K z₀ = -zeta ∧
    L zeta = 2 * z₀ ∧ L zetaBar = 0 ∧ L z₀ = -zetaBar := by
  simp [K, L, rotation, Derivation.add_apply, Derivation.sub_apply, Derivation.smul_apply,
    zeta, zetaBar, pderiv_X, Algebra.smul_def, algebraMap_eq, ← mul_assoc]
  ring_nf
  simp [i_sq]
  ring

private lemma seed_coordinates :
    (4 : ℂ) • phi0 = Complex.I • ((zeta ^ 2 - zetaBar ^ 2) * (1 + z₀ ^ 2) ^ 2) := by
  simp [phi0, zeta, zetaBar, Algebra.smul_def, algebraMap_eq, map_ofNat]
  ring_nf
  simp [i_sq]
  ring

private lemma T_smul (a : ℂ) (p : Poly3) : T (a • p) = a • T p := by
  simp [T, Derivation.map_smul]

private lemma deriv_numeral (D : Derivation ℂ Poly3 Poly3) (n : ℕ) [n.AtLeastTwo] :
    D (OfNat.ofNat n : Poly3) = 0 := D.map_natCast n

attribute [local simp] rotation_coordinates

local macro "rotate_once" : conv =>
  `(conv| (simp [deriv_numeral K, deriv_numeral L, smul_eq_mul, nsmul_eq_mul]; ring_nf))

-- Normalize each derivative before taking the next one. In the adapted coordinates
-- zeta = x + iy and zetaBar = x − iy the six coordinate rules suffice at every step.
private lemma symbol_at_height_zero (w : Fin 3 → ℂ) (hz : w 2 = 0) :
    eval w (T ((zeta ^ 2 - zetaBar ^ 2) * (1 + z₀ ^ 2) ^ 2)) =
      1440 * (eval w zeta) ^ 4 * (1 - eval w zeta * eval w zetaBar) -
      576 * (eval w zeta * eval w zetaBar) ^ 2 + 1152 * (eval w zeta * eval w zetaBar) ^ 3 := by
  unfold T
  conv_lhs =>
    enter [2, 2, 2, 2, 2, 2]
    rotate_once
  conv_lhs => enter [2, 2, 2, 2, 2]; rotate_once
  conv_lhs => enter [2, 2, 2, 2]; rotate_once
  conv_lhs => enter [2, 2, 2]; rotate_once
  conv_lhs => enter [2, 2]; rotate_once
  conv_lhs => enter [2]; rotate_once
  simp [hz]
  ring

/-- On the real equator of the unit sphere, the sixth-order operator on the seed
has the constant value `144 I`. -/
theorem equator (x y : ℝ) (h : x ^ 2 + y ^ 2 = 1) :
    eval ![(x : ℂ), (y : ℂ), 0] (T phi0) = 144 * Complex.I := by
  let w : Fin 3 → ℂ := ![(x : ℂ), (y : ℂ), 0]
  change eval w (T phi0) = _
  have huv : eval w zeta * eval w zetaBar = 1 := by
    calc
      _ = (x : ℂ) ^ 2 + (y : ℂ) ^ 2 := by
        simp [zeta, zetaBar, w]
        ring_nf
        simp [Complex.I_sq]
      _ = 1 := by exact_mod_cast h
  have hT := congrArg (fun p => eval w (T p)) seed_coordinates
  simp only [T_smul] at hT
  simp only [Algebra.smul_def, algebraMap_eq, map_mul, eval_C, map_ofNat,
    symbol_at_height_zero w (by simp [w]), huv] at hT
  linear_combination hT / 4

end
end CRSpheres
