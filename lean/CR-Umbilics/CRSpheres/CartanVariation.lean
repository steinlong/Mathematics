import CRSpheres.CartanMinor

/-! Extract the parameter from the last row of the Cartan determinant. -/

namespace CRSpheres

open Complex MvPolynomial

noncomputable section

local notation "∂z" => wirtinger4 0 1 (-I)
local notation "∂w" => wirtinger4 2 3 (-I)

private lemma derivative_const_mul (D : Derivation ℂ Poly4 Poly4) (a : ℂ) (p : Poly4) :
    D (C a * p) = C a * D p := by simp [Derivation.leibniz, derivation_C, smul_eq_mul]

private lemma mixed_wirtinger (P : Poly4) : ∂w (∂z P) = ∂z (∂w P) := by
  simp only [wirtinger4, Derivation.smul_apply, Derivation.add_apply, Algebra.smul_def,
    algebraMap_eq, map_add, pderiv_C_mul, partials_commute 2 0 P, partials_commute 2 1 P,
    partials_commute 3 0 P, partials_commute 3 1 P]
  ring

/-- Use the first derivatives of ρ and the holomorphic Hessian of P. -/
private def hessianRow (ρ P : Poly4) : Poly4 :=
  (∂w ρ) ^ 2 * ∂z (∂z P) - 2 * ∂z ρ * ∂w ρ * ∂z (∂w P) + (∂z ρ) ^ 2 * ∂w (∂w P)

private lemma hessianRow_rho0 (P : Poly4) : hessianRow rho0 P = L3 (L3 P) := by
  rw [show L3 = definingField (-I) rho0 from (definingField_rho0 _).symm]
  obtain ⟨hzz, hzw, hww⟩ := rho0_second_partials
  simp only [hessianRow, definingField, Derivation.smul_apply, Derivation.add_apply,
    smul_eq_mul, map_add, map_neg, Derivation.leibniz, mixed_wirtinger, hzz, hzw, hww]
  ring

private lemma cartanJ_factor (e : ℂ) (P : Poly4) :
    cartanJ (rho0 + C e * P) = C e * hessianRow (rho0 + C e * P) P := by
  obtain ⟨hzz, hzw, hww⟩ := rho0_second_partials
  simp only [cartanJ, hessianRow, map_add, derivative_const_mul, hzz, hzw, hww, zero_add]
  ring

private def dividedRow (ρ P : Poly4) (k : Fin 5) : Poly4 :=
  ((definingField I ρ)^[k.val]) (hessianRow ρ P)

private def dividedMatrix (ρ P : Poly4) : Matrix (Fin 5) (Fin 5) Poly4 :=
  (cartanMatrix ρ).updateRow 4 (dividedRow ρ P)

private lemma cartanQ_factor (e : ℂ) (P : Poly4) :
    cartanQ (rho0 + C e * P) = C e * (dividedMatrix (rho0 + C e * P) P).det := by
  let ρ := rho0 + C e * P
  have hm : Function.Commute (definingField I ρ) (fun f => C e * f) :=
    fun f => derivative_const_mul _ _ _
  have hrow : (cartanMatrix ρ) 4 = (C e : Poly4) • dividedRow ρ P := by
    funext k
    change ((definingField I ρ)^[k.val]) (cartanJ (rho0 + C e * P)) = _
    rw [cartanJ_factor, hm.iterate_left k.val]
    rfl
  change (cartanMatrix ρ).det = _
  calc
    _ = ((cartanMatrix ρ).updateRow 4 ((C e : Poly4) • dividedRow ρ P)).det := by rw [← hrow, Matrix.updateRow_eq_self]
    _ = _ := Matrix.det_updateRow_smul _ _ _ _

private lemma dividedMatrix_rho0_det (P : Poly4) :
    (dividedMatrix rho0 P).det = 12 * (radiusSq4 X) ^ 6 * T3 P := by
  let A := dividedMatrix rho0 P
  have htop (i : Fin 5) (hi : i ≠ 4) (j : Fin 5) : A i j = cartanMatrix rho0 i j := by
    simp [A, dividedMatrix, Matrix.updateRow_apply, hi]
  have hminor : A.submatrix Fin.castSucc Fin.castSucc =
      (cartanMatrix rho0).submatrix Fin.castSucc Fin.castSucc := by
    funext i j
    exact htop i.castSucc (Fin.ne_of_lt (Fin.castSucc_lt_last i)) _
  have hcorner : A 4 4 = T3 P := by
    change (dividedMatrix rho0 P) 4 4 = _
    simp only [dividedMatrix, Matrix.updateRow_self, dividedRow, hessianRow_rho0, definingField_rho0]
    rfl
  change A.det = _
  rw [Matrix.det_succ_column A (4 : Fin 5), Finset.sum_eq_single (4 : Fin 5)]
  · rw [show (4 : Fin 5).succAbove = Fin.castSucc from Fin.succAbove_last, hminor,
      cartan_cubic_minor_rho0, hcorner]
    norm_num
    ring
  · intro i _ hi
    simp [htop i hi, cartanMatrix_rho0_last_column]
  · simp

-- A spatial derivative acts coefficientwise on polynomial dependence in the parameter.
private def InParameter (f : ℂ → Poly4) : Prop :=
  ∃ q : Polynomial Poly4, ∀ e, q.eval (C e) = f e

private theorem InParameter.const (a : Poly4) : InParameter (fun _ => a) :=
  ⟨Polynomial.C a, fun _ => Polynomial.eval_C⟩

private theorem InParameter.add {f g} (hf : InParameter f) (hg : InParameter g) :
    InParameter (fun e => f e + g e) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p + q, fun e => by simp [hp, hq]⟩

private theorem InParameter.mul {f g} (hf : InParameter f) (hg : InParameter g) :
    InParameter (fun e => f e * g e) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p * q, fun e => by simp [hp, hq]⟩

private theorem InParameter.sub {f g} (hf : InParameter f) (hg : InParameter g) :
    InParameter (fun e => f e - g e) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p - q, fun e => by simp [hp, hq]⟩

private theorem InParameter.pow {f} (hf : InParameter f) (n : ℕ) :
    InParameter (fun e => f e ^ n) := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨p ^ n, fun e => by simp [hp]⟩

private theorem InParameter.spatial {f} (hf : InParameter f) (D : Derivation ℂ Poly4 Poly4) :
    InParameter (fun e => D (f e)) := by
  obtain ⟨p, hp⟩ := hf
  simp_rw [← hp]
  clear hp f
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add, map_add] using hp.add hq
  | monomial n a =>
    refine ⟨Polynomial.monomial n (D a), fun e => ?_⟩
    simp only [Polynomial.eval_monomial, ← map_pow, mul_comm a, derivative_const_mul]
    ring

private lemma determinant_in_parameter {M : ℂ → Matrix (Fin 5) (Fin 5) Poly4}
    (h : ∀ i j, InParameter (fun e => M e i j)) : InParameter (fun e => (M e).det) := by
  choose A hA using h
  refine ⟨Matrix.det A, fun e => ?_⟩
  have hm : Matrix.map A (Polynomial.evalRingHom (C e)) = M e := by funext i j; exact hA i j e
  exact ((Polynomial.evalRingHom (C e)).map_det A).trans (congrArg Matrix.det hm)

private lemma dividedMatrix_polynomial (P : Poly4) :
    InParameter (fun e => (dividedMatrix (rho0 + C e * P) P).det) := by
  let ρ (e : ℂ) := rho0 + C e * P
  have hvar : InParameter C := ⟨Polynomial.X, fun _ => Polynomial.eval_X⟩
  have hρ : InParameter ρ := (InParameter.const rho0).add (hvar.mul (.const P))
  have hz := hρ.spatial ∂z
  have hw := hρ.spatial ∂w
  have hJ : InParameter (fun e => hessianRow (ρ e) P) :=
    (((hw.pow 2).mul (.const _)).sub ((((InParameter.const 2).mul hz).mul hw).mul (.const _))).add
      ((hz.pow 2).mul (.const _))
  have hstep {f : ℂ → Poly4} (hf : InParameter f) :
      InParameter (fun e => definingField I (ρ e) (f e)) := by
    let wz := wirtinger4 0 1 I
    let ww := wirtinger4 2 3 I
    have h := ((hρ.spatial wz).mul (hf.spatial ww)).sub ((hρ.spatial ww).mul (hf.spatial wz))
    convert h using 1
    funext e
    simp [definingField, wz, ww, Derivation.smul_apply, Derivation.add_apply, smul_eq_mul]
    ring
  have hiter {f : ℂ → Poly4} (hf : InParameter f) (n : ℕ) :
      InParameter (fun e => ((definingField I (ρ e))^[n]) (f e)) := by
    induction n with
    | zero => exact hf
    | succ n ih => simpa only [Function.iterate_succ_apply'] using hstep ih
  apply determinant_in_parameter
  intro i j
  fin_cases i
  · exact hiter (hw.pow 3) j.val
  · exact hiter (hz.mul (hw.pow 2)) j.val
  · exact hiter ((hz.pow 2).mul hw) j.val
  · exact hiter (hz.pow 3) j.val
  · exact hiter hJ j.val

/-- Exact first variation. The remainder is a polynomial in the parameter with
four-variable polynomial coefficients, valid for every parameter value. -/
theorem cartanQ_first_variation (P : Poly4) :
    ∃ R : Polynomial Poly4, ∀ e : ℂ, cartanQ (rho0 + C e * P) =
      C e * (12 * (radiusSq4 X) ^ 6 * T3 P) + C e ^ 2 * R.eval (C e) := by
  obtain ⟨F, hF⟩ := dividedMatrix_polynomial P
  dsimp only at hF
  have h₀ : F.coeff 0 = 12 * (radiusSq4 X) ^ 6 * T3 P := by
    simpa [Polynomial.coeff_zero_eq_eval_zero, dividedMatrix_rho0_det] using hF 0
  refine ⟨F.divX, fun e => ?_⟩
  have h := congrArg (Polynomial.eval (C e)) (Polynomial.X_mul_divX_add F)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, h₀] at h
  rw [cartanQ_factor, ← hF e, ← h]
  ring

end
end CRSpheres
