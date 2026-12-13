import CRSpheres.Hopf
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! The sixth-order polynomial determinant and its value on the standard defining function. -/

namespace CRSpheres

open Complex MvPolynomial

noncomputable section

/-- The choice −i gives a holomorphic partial, and +i an antiholomorphic partial. -/
def wirtinger4 (j k : Fin 4) (s : ℂ) : Derivation ℂ Poly4 Poly4 :=
  (2 : ℂ)⁻¹ • (pderiv j + s • pderiv k)

local notation "∂z" => wirtinger4 0 1 (-I)
local notation "∂w" => wirtinger4 2 3 (-I)

/-- For a real defining polynomial, s = −i gives Lρ and s = i gives Kρ. -/
def definingField (s : ℂ) (ρ : Poly4) : Derivation ℂ Poly4 Poly4 :=
  -(wirtinger4 2 3 s ρ) • wirtinger4 0 1 s + (wirtinger4 0 1 s ρ) • wirtinger4 2 3 s

def cartanJ (ρ : Poly4) : Poly4 :=
  (∂w ρ) ^ 2 * ∂z (∂z ρ) - 2 * ∂z ρ * ∂w ρ * ∂z (∂w ρ) + (∂z ρ) ^ 2 * ∂w (∂w ρ)

def cartanRows (ρ : Poly4) : Fin 5 → Poly4 :=
  ![(∂w ρ) ^ 3, ∂z ρ * (∂w ρ) ^ 2, (∂z ρ) ^ 2 * ∂w ρ, (∂z ρ) ^ 3, cartanJ ρ]

def cartanMatrix (ρ : Poly4) : Matrix (Fin 5) (Fin 5) Poly4 :=
  fun j k => ((definingField I ρ)^[k.val]) (cartanRows ρ j)

def cartanQ (ρ : Poly4) : Poly4 := (cartanMatrix ρ).det

def rho0 : Poly4 := radiusSq4 X - 1

theorem wirtinger4_rho0 (s : ℂ) :
    wirtinger4 0 1 s rho0 = X 0 + C s * X 1 ∧ wirtinger4 2 3 s rho0 = X 2 + C s * X 3 := by
  have hh : C (2 : ℂ)⁻¹ * (2 : Poly4) = 1 := by
    rw [← map_ofNat C 2, ← map_mul]; norm_num
  constructor <;> simp [wirtinger4, rho0, radiusSq4, Derivation.smul_apply, Derivation.add_apply,
    Algebra.smul_def, algebraMap_eq, pderiv_X, smul_eq_mul] <;>
    first | linear_combination (X 0 + C s * X 1) * hh | linear_combination (X 2 + C s * X 3) * hh

theorem definingField_rho0 (s : ℂ) : definingField s rho0 = sphereField s := by
  unfold definingField
  rw [(wirtinger4_rho0 s).1, (wirtinger4_rho0 s).2]
  ext1 p
  simp [sphereField,
    wirtinger4, Derivation.add_apply, Derivation.smul_apply, smul_eq_mul, Algebra.smul_def, algebraMap_eq]
  ring

theorem rho0_second_partials : ∂z (∂z rho0) = 0 ∧ ∂z (∂w rho0) = 0 ∧ ∂w (∂w rho0) = 0 := by
  have hi : (C I : Poly4) ^ 2 = -1 := by rw [← map_pow, I_sq, map_neg, map_one]
  rw [(wirtinger4_rho0 (-I)).1, (wirtinger4_rho0 (-I)).2]
  simp [wirtinger4, Derivation.smul_apply, Derivation.add_apply, Algebra.smul_def, algebraMap_eq,
    pderiv_X, ← sq, hi]

theorem cartanJ_rho0 : cartanJ rho0 = 0 := by
  simp [cartanJ, rho0_second_partials.1, rho0_second_partials.2.1, rho0_second_partials.2.2]

theorem cartanQ_rho0 : cartanQ rho0 = 0 := by
  apply Matrix.det_eq_zero_of_row_eq_zero (4 : Fin 5)
  intro k
  change ((definingField I rho0)^[k.val]) (cartanJ rho0) = 0
  rw [cartanJ_rho0]
  exact Function.iterate_fixed (map_zero (definingField I rho0)) _

end
end CRSpheres
