import CRSpheres.SphereAsymptotic

/-! The coordinates and range of the sixth-order trigonometric phase. -/

namespace CRSpheres

open Complex

noncomputable section

/-- The phase expressed as a polynomial in the two cosine values. -/
def phaseValue (u v : ℝ) : ℂ :=
  ⟨(v - u) / 64, u * v / 8 + 2 * (2 * u ^ 2 - 1) * (2 * v ^ 2 - 1)⟩

/-- Evaluate the Wirtinger derivative of the actual trigonometric seed. -/
theorem seedPhase_eq (x y : ℝ) : seedPhase x y = phaseValue (Real.cos x) (Real.cos y) := by
  have dc₆ : iteratedDeriv 6 Real.cos = -Real.cos := by simp
  have ds₁ : iteratedDeriv 1 Real.sin = Real.cos := by simp
  have ds₂ : iteratedDeriv 2 Real.sin = -Real.sin := by simpa using Real.iteratedDeriv_even_sin 1
  have ds₃ : iteratedDeriv 3 Real.sin = -Real.cos := by simp
  have ds₄ : iteratedDeriv 4 Real.sin = Real.sin := by simpa using Real.iteratedDeriv_even_sin 2
  have ds₅ : iteratedDeriv 5 Real.sin = Real.cos := by simp
  have ds₆ : iteratedDeriv 6 Real.sin = -Real.sin := by funext t; simp
  have h := wirtingerMixed_two_four trigSeed x y
  change 64 * seedPhase x y = _ at h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat, zero_mul, mul_zero, add_zero, zero_add,
    sub_zero, mul_one] at hr hi
  norm_num [mixedDeriv_trigSeed, dc₆, ds₁, ds₂, ds₃, ds₄, ds₅, ds₆, Real.cos_two_mul] at hr hi
  apply Complex.ext
  · change _ = (_ - _) / 64
    linear_combination hr / 64
  · unfold phaseValue
    dsimp only
    linear_combination hi / 64

/-- On the imaginary axis the value lies strictly above the origin. -/
theorem phaseValue_im_pos {u v : ℝ} (h : (phaseValue u v).re = 0) :
    0 < (phaseValue u v).im := by
  change (v - u) / 64 = 0 at h
  have huv : v = u := by linarith
  subst v
  change 0 < u * u / 8 + 2 * (2 * u ^ 2 - 1) * (2 * u ^ 2 - 1)
  by_cases hu : u = 0
  · subst u; norm_num
  · nlinarith [sq_pos_of_ne_zero hu, sq_nonneg (2 * u ^ 2 - 1)]

theorem phaseValue_ne_zero (u v : ℝ) : phaseValue u v ≠ 0 := by
  intro h
  have hpos := phaseValue_im_pos (show (phaseValue u v).re = 0 by simp [h])
  simp [h] at hpos

theorem continuous_phaseValue : Continuous (fun p : ℝ × ℝ => phaseValue p.1 p.2) := by
  have h (p : ℝ × ℝ) := (Complex.re_add_im (phaseValue p.1 p.2)).symm
  rw [show (fun p : ℝ × ℝ => phaseValue p.1 p.2) = _ from funext h]
  unfold phaseValue
  dsimp only
  fun_prop

theorem seedPhase_avoids_ray (x y : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    seedPhase x y ≠ -(t : ℂ) * I := by
  rw [seedPhase_eq]
  intro h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp at hr hi
  linarith [phaseValue_im_pos hr]

/-- A single positive lower bound works for every pair of real phases. -/
theorem seedPhase_uniform_lower_bound : ∃ g : ℝ, 0 < g ∧ ∀ x y, g ≤ ‖seedPhase x y‖ := by
  let box := Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1
  have hK : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have hne : (0, 0) ∈ box := by norm_num [box, Set.mem_Icc]
  obtain ⟨p, _, hmin⟩ := hK.exists_isMinOn ⟨_, hne⟩ continuous_phaseValue.norm.continuousOn
  refine ⟨‖phaseValue p.1 p.2‖, norm_pos_iff.mpr (phaseValue_ne_zero p.1 p.2), fun x y => ?_⟩
  rw [seedPhase_eq]
  exact hmin (show (Real.cos x, Real.cos y) ∈ box from
    ⟨⟨Real.neg_one_le_cos x, Real.cos_le_one x⟩, ⟨Real.neg_one_le_cos y, Real.cos_le_one y⟩⟩)

end
end CRSpheres
