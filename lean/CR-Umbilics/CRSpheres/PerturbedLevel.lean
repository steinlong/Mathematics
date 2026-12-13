import CRSpheres.CartanEstimate
import CRSpheres.RadialBound

/-! Global control of the perturbed level with rational parameters. -/

namespace CRSpheres

open MvPolynomial Set

noncomputable section

def rationalDefining (B : RationalPoly4) (e : ℚ) : RationalPoly4 :=
  radiusSq4 X - 1 + C e * B

theorem eval_rationalDefining (B : RationalPoly4) (e : ℚ) (v : Fin 4 → ℝ) :
    aeval v (rationalDefining B e) = radiusSq4 v - 1 + (e : ℝ) * aeval v B := by
  simp [rationalDefining, radiusSq4]

private lemma map_rationalDefining (B : RationalPoly4) (e : ℚ) :
    map (algebraMap ℚ ℂ) (rationalDefining B e) = rho0 + C (e : ℂ) * map (algebraMap ℚ ℂ) B := by
  simp [rationalDefining, rho0, radiusSq4]

theorem realEval4_map_rat (P : RationalPoly4) (v : Fin 4 → ℝ) :
    realEval4 v (map (algebraMap ℚ ℂ) P) = ((aeval v P : ℝ) : ℂ) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [realEval4]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [realEval4] at hp ⊢; exact Or.inl hp

private lemma continuous_aeval_rat (P : RationalPoly4) : Continuous (fun v : Fin 4 → ℝ => aeval v P) := by
  change Continuous (fun v => eval₂ (algebraMap ℚ ℝ) v P)
  have h := MvPolynomial.continuous_eval (map (algebraMap ℚ ℝ) P)
  simpa only [eval_map] using h

/-- The defining polynomial encloses the origin, its zero level is nonempty, the
closed sublevel stays in the unit ball, and Q is nonzero on the entire zero level. -/
structure CartanLevelProperties (S : RationalPoly4) : Prop where
  origin : aeval (0 : Fin 4 → ℝ) S < 0
  has_zero : ∃ v : Fin 4 → ℝ, aeval v S = 0
  in_ball : ∀ v : Fin 4 → ℝ, aeval v S ≤ 0 → radiusSq4 v ≤ 1
  nonzero : ∀ v : Fin 4 → ℝ, aeval v S = 0 →
    realEval4 v (cartanQ (map (algebraMap ℚ ℂ) S)) ≠ 0

/-- Nonnegativity of the correction localizes the full moving level. Every
sufficiently small positive rational parameter then gives a valid level. -/
theorem rationalDefining_small (B : RationalPoly4) (hB : ∀ v : Fin 4 → ℝ, 0 ≤ aeval v B)
    (hT : ∀ v : Fin 4 → ℝ, radiusSq4 v = 1 → realEval4 v (T3 (map (algebraMap ℚ ℂ) B)) ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e : ℚ, 0 < e → (e : ℝ) < δ → CartanLevelProperties (rationalDefining B e) := by
  let box : Set (Fin 4 → ℝ) := Icc (fun _ => -1) (fun _ => 1)
  obtain ⟨δ, hδ, hQ⟩ := cartanQ_nonzero_on_compact_level _ hT (show IsCompact box from isCompact_Icc)
  let b : ℝ := aeval (0 : Fin 4 → ℝ) B
  have hb : 0 < b + 1 := by linarith [show 0 ≤ b from hB 0]
  refine ⟨min δ (1 / (b + 1)), lt_min hδ (by positivity), fun e he hsmall => ?_⟩
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  obtain ⟨hδ', he₀⟩ := lt_min_iff.mp hsmall
  have horig : aeval (0 : Fin 4 → ℝ) (rationalDefining B e) < 0 := by
    rw [eval_rationalDefining]
    change 0 ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2 - 1 + (e : ℝ) * b < 0
    linarith [(lt_div_iff₀ hb).mp he₀]
  have hball (v : Fin 4 → ℝ) (hv : aeval v (rationalDefining B e) ≤ 0) : radiusSq4 v ≤ 1 := by
    rw [eval_rationalDefining] at hv
    linarith [mul_nonneg he'.le (hB v)]
  refine ⟨horig, ?_, hball, ?_⟩
  · let ray (t : ℝ) : Fin 4 → ℝ := ![t, 0, 0, 0]
    have hr : Continuous ray := continuous_pi fun i => by fin_cases i <;> first | exact continuous_id | exact continuous_const
    let f (t : ℝ) : ℝ := aeval (ray t) (rationalDefining B e)
    have hf : Continuous f := (continuous_aeval_rat _).comp hr
    have hf₀ : f 0 ≤ 0 := by
      have hr₀ : ray 0 = 0 := by funext i; fin_cases i <;> rfl
      simpa only [f, hr₀] using horig.le
    have hf₁ : 0 ≤ f 1 := by
      have hr₁ : radiusSq4 (ray 1) = 1 := by change (1 : ℝ)^2 + 0^2 + 0^2 + 0^2 = 1; norm_num
      simpa only [f, eval_rationalDefining, hr₁, sub_self, zero_add] using mul_nonneg he'.le (hB (ray 1))
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc (zero_le_one' ℝ) hf.continuousOn
      (show 0 ∈ Icc (f 0) (f 1) from ⟨hf₀, hf₁⟩)
    exact ⟨ray t, ht⟩
  · intro v hv
    have hmem : v ∈ box := by
      have hs := hball v hv.le
      constructor <;> intro i <;> dsimp <;> nlinarith [coord_sq_le_radiusSq4 v i]
    have hlevel := congrArg (fun x : ℝ => (x : ℂ)) hv
    rw [← realEval4_map_rat, map_rationalDefining] at hlevel
    rw [map_rationalDefining]
    simpa only [Complex.ofReal_ratCast] using hQ (e : ℝ) (abs_pos.mpr he'.ne')
      (by simpa only [abs_of_pos he'] using hδ') v hmem (by simpa using hlevel)

theorem exists_rational_cartan_level : ∃ S : RationalPoly4, CartanLevelProperties S := by
  obtain ⟨P, hP⟩ := exists_rational_three_sphere_polynomial
  obtain ⟨c, m, hbound⟩ := polynomial_radial_bound P
  let B := radialCorrection P c m
  have hB (v : Fin 4 → ℝ) : 0 ≤ aeval v B := by
    change 0 ≤ aeval v (radialCorrection P c m)
    rw [eval_radialCorrection]
    linarith [(abs_le.mp (hbound v)).1]
  have hT (v : Fin 4 → ℝ) (hv : radiusSq4 v = 1) : realEval4 v (T3 (map (algebraMap ℚ ℂ) B)) ≠ 0 := by
    simpa only [B, map_radialCorrection, T3_add_radial, realEval4] using hP v hv
  obtain ⟨δ, hδ, h⟩ := rationalDefining_small B hB hT
  obtain ⟨e, he, heδ⟩ := exists_pos_rat_lt hδ
  exact ⟨_, h e he heδ⟩

end
end CRSpheres
