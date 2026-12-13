import CRSpheres.CartanVariation

/-! Uniform quadratic error and nonvanishing on the moving zero set inside a compact set. -/

namespace CRSpheres

open Complex MvPolynomial Set

noncomputable section

/-- Evaluate a complex polynomial in the four real coordinates of ℂ². -/
def realEval4 (v : Fin 4 → ℝ) : Poly4 →+* ℂ := eval (fun j => (v j : ℂ))

theorem continuous_realEval4 (p : Poly4) : Continuous (fun v => realEval4 v p) :=
  (MvPolynomial.continuous_eval p).comp (continuous_pi fun j => by fun_prop)

@[simp] theorem realEval4_C (v : Fin 4 → ℝ) (a : ℂ) : realEval4 v (C a) = a := eval_C a

@[simp] theorem realEval4_radiusSq (v : Fin 4 → ℝ) :
    realEval4 v (radiusSq4 X) = ((radiusSq4 v : ℝ) : ℂ) := by
  simp [realEval4, radiusSq4]

private lemma continuous_remainder (R : Polynomial Poly4) :
    Continuous (fun q : ℝ × (Fin 4 → ℝ) => realEval4 q.2 (R.eval (C (q.1 : ℂ)))) := by
  induction R using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [Polynomial.eval_add, map_add]
    exact continuous_add.comp (hf.prodMk hg)
  | monomial n a =>
    simp only [Polynomial.eval_monomial, map_mul, map_pow, realEval4_C]
    exact ((continuous_realEval4 a).comp continuous_snd).mul ((continuous_ofReal.comp continuous_fst).pow n)

/-- The quadratic error has a single bound on any compact set of spatial points,
uniformly for all real parameters with absolute value at most one. -/
theorem cartanQ_uniform_remainder (P : Poly4) {K : Set (Fin 4 → ℝ)} (hK : IsCompact K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ v ∈ K, ∀ e : ℝ, |e| ≤ 1 →
      ‖realEval4 v (cartanQ (rho0 + C (e : ℂ) * P)) -
        (e : ℂ) * realEval4 v (12 * (radiusSq4 X) ^ 6 * T3 P)‖ ≤ |e| ^ 2 * M := by
  obtain ⟨R, hR⟩ := cartanQ_first_variation P
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn (continuous_remainder R).continuousOn
    (s := Icc (-1 : ℝ) 1 ×ˢ K)
  refine ⟨max B 0, le_max_right .., fun v hv e he => ?_⟩
  have hb := (hB (e, v) ⟨abs_le.mp he, hv⟩).trans (le_max_left B 0)
  rw [hR, map_add, map_mul, realEval4_C, add_sub_cancel_left, map_mul, map_pow, realEval4_C,
    norm_mul, norm_pow, norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)

/-- On a fixed compact set, every zero of the perturbed defining polynomial has
nonzero Cartan determinant for all sufficiently small nonzero real parameters. -/
theorem cartanQ_nonzero_on_compact_level (P : Poly4)
    (hp : ∀ v : Fin 4 → ℝ, radiusSq4 v = 1 → realEval4 v (T3 P) ≠ 0)
    {K : Set (Fin 4 → ℝ)} (hK : IsCompact K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e : ℝ, 0 < |e| → |e| < δ → ∀ v ∈ K,
      realEval4 v (rho0 + C (e : ℂ) * P) = 0 →
      realEval4 v (cartanQ (rho0 + C (e : ℂ) * P)) ≠ 0 := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, zero_lt_one, by simp⟩
  let A : Poly4 := 12 * (radiusSq4 X) ^ 6 * T3 P
  let g (v : Fin 4 → ℝ) := ‖realEval4 v rho0‖ + ‖realEval4 v A‖
  have hg : Continuous g := (continuous_realEval4 rho0).norm.add (continuous_realEval4 A).norm
  have hpos (v : Fin 4 → ℝ) : 0 < g v := by
    by_cases h : realEval4 v rho0 = 0
    · have hv : radiusSq4 v = 1 := by
        simpa [rho0, sub_eq_zero] using h
      have hA : realEval4 v A ≠ 0 := by simp [A, hv, hp v hv, map_ofNat]
      simpa [g, h] using norm_pos_iff.mpr hA
    · exact add_pos_of_pos_of_nonneg (norm_pos_iff.mpr h) (norm_nonneg _)
  obtain ⟨w, _, hmin⟩ := hK.exists_isMinOn hne hg.continuousOn
  obtain ⟨M, hM, herror⟩ := cartanQ_uniform_remainder P hK
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (continuous_realEval4 P).continuousOn
  let D := max B 0 + M + 1
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨min 1 (g w / D), lt_min zero_lt_one (div_pos (hpos w) hD), ?_⟩
  intro e he hδ v hv hlevel hzero
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hδ
  have hlim := (lt_div_iff₀ hD).mp h₂
  have hρ : ‖realEval4 v rho0‖ ≤ |e| * max B 0 := by
    simp only [map_add, map_mul, realEval4_C, add_eq_zero_iff_eq_neg] at hlevel
    rw [hlevel, norm_neg, norm_mul, norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((hB v hv).trans (le_max_left B 0)) he.le
  have herr := herror v hv e h₁.le
  rw [hzero, zero_sub, norm_neg, norm_mul, norm_real, Real.norm_eq_abs] at herr
  change |e| * ‖realEval4 v A‖ ≤ |e| ^ 2 * M at herr
  have hA : ‖realEval4 v A‖ ≤ |e| * M :=
    (le_of_mul_le_mul_left (a := |e|) (by simpa only [sq, mul_assoc] using herr) he)
  have hmin' : g w ≤ g v := hmin hv
  change g w ≤ ‖realEval4 v rho0‖ + ‖realEval4 v A‖ at hmin'
  dsimp only [D] at hlim
  linarith

end
end CRSpheres
