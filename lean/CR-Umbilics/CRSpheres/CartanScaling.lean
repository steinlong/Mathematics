import CRSpheres.Cartan

/-! Homogeneity of the sixth-order determinant under constant rescaling. -/

namespace CRSpheres

open Complex MvPolynomial

noncomputable section

private lemma derivative_scale (D : Derivation ℂ Poly4 Poly4) (c : ℂ) (p : Poly4) :
    D (C c * p) = C c * D p := by simp [Derivation.leibniz, derivation_C, smul_eq_mul]

private lemma definingField_scale (s c : ℂ) (ρ f : Poly4) :
    definingField s (C c * ρ) f = C c * definingField s ρ f := by
  simp only [definingField, derivative_scale, Derivation.smul_apply, Derivation.add_apply, smul_eq_mul]
  ring

private lemma rows_scale (c : ℂ) (ρ : Poly4) (j : Fin 5) :
    cartanRows (C c * ρ) j = C (c ^ 3) * cartanRows ρ j := by
  fin_cases j <;> simp [cartanRows, cartanJ, map_pow] <;> ring

/-- Rows start in degree three and column k adds k powers of the constant. -/
theorem cartanQ_scale (c : ℂ) (ρ : Poly4) : cartanQ (C c * ρ) = C c ^ 25 * cartanQ ρ := by
  let D := definingField I ρ
  let E := definingField I (C c * ρ)
  have hi (n : ℕ) (f : Poly4) :
      (E^[n]) (C (c ^ 3) * f) = C (c ^ (n+3)) * (D^[n]) f := by
    induction n with
    | zero => rfl
    | succ n hn =>
      rw [Function.iterate_succ_apply', hn, Function.iterate_succ_apply']
      change definingField I (C c * ρ) (C (c ^ (n + 3)) * _) = _
      rw [definingField_scale, derivative_scale]
      change C c * (C (c ^ (n+3)) * D ((D^[n]) f)) = C (c ^ ((n+3)+1)) * D ((D^[n]) f)
      rw [pow_succ c (n+3), map_mul]
      ac_rfl
  let w (k : Fin 5) := (C c : Poly4) ^ (k.val + 3)
  have hm : cartanMatrix (C c * ρ) = Matrix.of (fun i k => w k * cartanMatrix ρ i k) := by
    funext i k
    change (E^[k.val]) (cartanRows (C c * ρ) i) = w k * (D^[k.val]) (cartanRows ρ i)
    rw [rows_scale, hi, map_pow]
  unfold cartanQ
  rw [hm, Matrix.det_mul_row]
  apply congrArg (fun a : Poly4 => a * (cartanMatrix ρ).det)
  rw [Fin.prod_univ_five]
  change (C c : Poly4) ^ 3 * C c ^ 4 * C c ^ 5 * C c ^ 6 * C c ^ 7 = C c ^ 25
  ring

end
end CRSpheres
