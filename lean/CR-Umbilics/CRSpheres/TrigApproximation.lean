import CRSpheres.OscillationEstimate
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! The real and imaginary components of the oscillating polynomial approximate
the derivatives of the cosine and sine used in the two-variable seed. -/

namespace CRSpheres

open Complex

noncomputable section

def cosApprox (N : ℕ) (t : ℝ) : ℝ := (oscillation N t).re
def sinApprox (N : ℕ) (t : ℝ) : ℝ := (oscillation N t).im

private lemma projected_derivative (g : ℂ →L[ℝ] ℝ) (N j : ℕ) (t : ℝ) :
    iteratedDeriv j (g ∘ oscillation N) t = g (iteratedDeriv j (oscillation N) t) := by
  have hf : ContDiff ℝ j (oscillation N) :=
    (contDiff_const.add (contDiff_const.mul ofRealCLM.contDiff)).pow (N^3)
  rw [iteratedDeriv_eq_iteratedFDeriv, g.iteratedFDeriv_comp_left hf.contDiffAt le_rfl]
  rfl

private lemma phase_components (j : ℕ) (s : ℝ) :
    (I^j * exp ((s : ℂ) * I)).re = iteratedDeriv j Real.cos s ∧
    (I^j * exp ((s : ℂ) * I)).im = iteratedDeriv j Real.sin s := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc, I_mul_re, I_mul_im, ih.1, ih.2]
    simp

/-- Simultaneous derivative estimates for the two real polynomial factors of the seed. -/
theorem trig_approximation_error {N j : ℕ} (hN : 2 ≤ N) (hj : j ≤ N)
    {t : ℝ} (ht : |t| ≤ 1) :
    |iteratedDeriv j (cosApprox N) t - (N : ℝ)^j * iteratedDeriv j Real.cos (N*t)| ≤
        4 * (N : ℝ)^j / N ∧
    |iteratedDeriv j (sinApprox N) t - (N : ℝ)^j * iteratedDeriv j Real.sin (N*t)| ≤
        4 * (N : ℝ)^j / N := by
  have h := iteratedDeriv_oscillation_error hN hj ht
  have hmain : (I * (N : ℂ))^j * exp (I * (N : ℂ) * (t : ℂ)) =
      (((N : ℝ)^j : ℝ) : ℂ) * (I^j * exp ((((N : ℝ)*t : ℝ) : ℂ) * I)) := by
    push_cast
    rw [show I * (N : ℂ) * (t : ℂ) = ((N : ℂ) * t) * I by ring, mul_pow]
    ring
  rw [hmain] at h
  obtain ⟨hre, him⟩ := phase_components j ((N : ℝ) * t)
  change |iteratedDeriv j (reCLM ∘ oscillation N) t - _| ≤ _ ∧
         |iteratedDeriv j (imCLM ∘ oscillation N) t - _| ≤ _
  rw [projected_derivative, projected_derivative]
  constructor
  · simpa only [sub_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, hre, reCLM_apply]
      using (abs_re_le_norm _).trans h
  · simpa only [sub_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, him, imCLM_apply]
      using (abs_im_le_norm _).trans h

end
end CRSpheres
