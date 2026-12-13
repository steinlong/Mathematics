import CRSpheres.Equator
import CRSpheres.SeedPolynomial

/-! The horizontal differential terms of the sixfold rotation, in Wirtinger coordinates. -/

namespace CRSpheres

open MvPolynomial

noncomputable section

abbrev Poly2 := MvPolynomial (Fin 2) ℂ

local notation "Z" => (X (2 : Fin 3) : Poly3)

/-- Include a polynomial in x and y into the ambient three-variable polynomial ring. -/
def horizontalLift : Poly2 →ₐ[ℂ] Poly3 := rename Fin.castSucc

def dZeta (f : Poly2) : Poly2 :=
  C (2 : ℂ)⁻¹ * (pderiv 0 f - C Complex.I * pderiv 1 f)

def dBarZeta (f : Poly2) : Poly2 :=
  C (2 : ℂ)⁻¹ * (pderiv 0 f + C Complex.I * pderiv 1 f)

/-- Apply the two-variable Wirtinger derivatives before including the result in three variables. -/
def horizontalPartial (a b : ℕ) (f : Poly2) : Poly3 :=
  horizontalLift (dBarZeta^[b] ((dZeta^[a]) f))

private lemma pderiv_height_lift (f : Poly2) : pderiv 2 (horizontalLift f) = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro h
  obtain ⟨i, _, hi⟩ := mem_vars_rename Fin.castSucc f h
  fin_cases i <;> contradiction

private lemma horizontal_actions (f : Poly2) :
    K (horizontalLift f) = 2 * Z * horizontalLift (dBarZeta f) ∧
    L (horizontalLift f) = 2 * Z * horizontalLift (dZeta f) := by
  have hx : pderiv 0 (horizontalLift f) = horizontalLift (pderiv 0 f) :=
    pderiv_rename (Fin.castSucc_injective 2) 0 f
  have hy : pderiv 1 (horizontalLift f) = horizontalLift (pderiv 1 f) :=
    pderiv_rename (Fin.castSucc_injective 2) 1 f
  have hh : (2 : Poly3) * C (2 : ℂ)⁻¹ = 1 := by
    rw [← map_ofNat C 2, ← map_mul]; norm_num
  have half (g : Poly2) : 2 * Z * horizontalLift (C (2 : ℂ)⁻¹ * g) = Z * horizontalLift g := by
    simp only [horizontalLift, map_mul, rename_C]
    linear_combination (Z * rename Fin.castSucc g) * hh
  simp only [dZeta, dBarZeta, half, K, L, rotation, Derivation.add_apply,
    Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul, Algebra.smul_def,
    algebraMap_eq, hx, hy, pderiv_height_lift, mul_zero, sub_zero]
  simp only [horizontalLift, map_add, map_sub, map_mul, rename_C]
  constructor <;> ring

private lemma K_partial (a b : ℕ) (f : Poly2) :
    K (horizontalPartial a b f) = 2 * Z * horizontalPartial a (b + 1) f := by
  simpa only [horizontalPartial, Function.iterate_succ_apply'] using
    (horizontal_actions ((dBarZeta^[b]) ((dZeta^[a]) f))).1

private lemma L_partial (a : ℕ) (f : Poly2) :
    L (horizontalPartial a 0 f) = 2 * Z * horizontalPartial (a + 1) 0 f := by
  simpa only [horizontalPartial, Function.iterate_succ_apply', Function.iterate_zero_apply] using
    (horizontal_actions ((dZeta^[a]) f)).2

/-- All lower-order terms, grouped by the horizontal partial derivative they multiply. -/
def rotationRemainder (f : Poly2) : Poly3 :=
  624 * zeta ^ 2 * Z ^ 2 * horizontalPartial 2 2 f -
   96 * zeta ^ 3 * horizontalPartial 2 1 f +
   (96 * zeta * zetaBar * Z ^ 2 - 128 * Z ^ 4) * horizontalPartial 1 3 f +
   (288 * zeta * Z ^ 2 - 24 * zeta ^ 2 * zetaBar) * horizontalPartial 1 2 f -
   48 * zeta ^ 2 * horizontalPartial 1 1 f

private lemma rotation_numeral (D : Derivation ℂ Poly3 Poly3) (n : ℕ) [n.AtLeastTwo] :
    D (OfNat.ofNat n : Poly3) = 0 := D.map_natCast n

attribute [local simp] rotation_coordinates K_partial L_partial

local macro "differentiate_horizontal" : conv =>
  `(conv| (simp [rotation_numeral K, rotation_numeral L, smul_eq_mul, nsmul_eq_mul]; ring_nf))

/-- The exact sixth-, fifth-, and lower-order parts of `K⁴L²` on an arbitrary
horizontal polynomial. The same remainder operator works for every input. -/
theorem rotation_horizontal_expansion (f : Poly2) :
    T (horizontalLift f) =
      64 * Z ^ 6 * horizontalPartial 2 4 f -
      448 * zeta * Z ^ 4 * horizontalPartial 2 3 f -
      32 * zetaBar * Z ^ 4 * horizontalPartial 1 4 f + rotationRemainder f := by
  change K (K (K (K (L (L (horizontalPartial 0 0 f)))))) = _
  conv_lhs => enter [2, 2, 2, 2, 2]; differentiate_horizontal
  conv_lhs => enter [2, 2, 2, 2]; differentiate_horizontal
  conv_lhs => enter [2, 2, 2]; differentiate_horizontal
  conv_lhs => enter [2, 2]; differentiate_horizontal
  conv_lhs => enter [2]; differentiate_horizontal
  conv_lhs => differentiate_horizontal
  unfold rotationRemainder
  ring

/-- The rational two-variable seed after extending coefficients to the complex numbers. -/
def horizontalSeed (N : ℕ) : Poly2 := map (algebraMap ℚ ℂ) (seedPolynomial N)

/-- The actual perturbation of the equatorial seed from the paper, in `ℂ[x,y,z]`. -/
def perturbedSeed (N : ℕ) : Poly3 :=
  phi0 + C ((N : ℂ) ^ 5)⁻¹ * horizontalLift (horizontalSeed N)

/-- Linearity and the horizontal expansion applied to the constructed family. -/
theorem T_perturbedSeed (N : ℕ) :
    T (perturbedSeed N) = T phi0 + C ((N : ℂ) ^ 5)⁻¹ *
      (64 * Z ^ 6 * horizontalPartial 2 4 (horizontalSeed N) -
       448 * zeta * Z ^ 4 * horizontalPartial 2 3 (horizontalSeed N) -
       32 * zetaBar * Z ^ 4 * horizontalPartial 1 4 (horizontalSeed N) +
       rotationRemainder (horizontalSeed N)) := by
  rw [← rotation_horizontal_expansion]
  simp only [perturbedSeed, C_mul', T, map_add, Derivation.map_smul]

end
end CRSpheres
