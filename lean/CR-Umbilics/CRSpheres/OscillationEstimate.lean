import CRSpheres.Oscillation
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic

/-! Uniform bounds for the oscillating polynomial and its real-variable derivatives. -/

namespace CRSpheres

open Complex

noncomputable section

/-- Accumulation of a small one-step error over at most `m` multiplications. -/
private lemma power_error {a b : ℂ} {δ : ℝ} {m : ℕ} (hb : ‖b‖ = 1)
    (hab : ‖a - b‖ ≤ δ) (hm : 2 * ((m : ℝ) * δ) ≤ 1) (k : ℕ) (hk : k ≤ m) :
    ‖a ^ k - b ^ k‖ ≤ 2 * ((k : ℝ) * δ) := by
  have hδ := (norm_nonneg (a - b)).trans hab
  induction k with
  | zero => simp
  | succ k ih =>
    have hkm : k ≤ m := by omega
    have hprev := ih hkm
    have hsmall : 2 * ((k : ℝ) * δ) ≤ 1 := by
      calc
        _ ≤ 2 * ((m : ℝ) * δ) := by gcongr
        _ ≤ 1 := hm
    have ha : ‖a ^ k‖ ≤ 2 := by
      have h := norm_add_le (a ^ k - b ^ k) (b ^ k)
      rw [sub_add_cancel, norm_pow b, hb, one_pow] at h
      linarith
    calc
      ‖a ^ (k+1) - b ^ (k+1)‖ =
          ‖a ^ k * (a-b) + (a ^ k-b ^ k) * b‖ := by rw [pow_succ, pow_succ]; ring_nf
      _ ≤ ‖a ^ k‖ * ‖a-b‖ + ‖a ^ k-b ^ k‖ * ‖b‖ := by
        simpa only [norm_mul] using norm_add_le (a ^ k * (a-b)) ((a ^ k-b ^ k) * b)
      _ ≤ 2 * δ + 2 * ((k : ℝ) * δ) := by rw [hb, mul_one]; gcongr
      _ = _ := by push_cast; ring

/-- The derivative after removing its main factor `(iN)^j`, for degree `m = N³`. -/
private def normalizedPower (m j : ℕ) (a : ℂ) : ℂ :=
  (m.descFactorial j : ℂ) / (m : ℂ)^j * a^(m-j)

private lemma normalizedPower_step {m j : ℕ} (hj : j < m) (a : ℂ) :
    a * normalizedPower m (j+1) a =
      (1 - (j : ℂ) / m) * normalizedPower m j a := by
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hp : a^(m-j) = a^(m-(j+1)) * a := by
    rw [← pow_succ]; congr 1; omega
  simp only [normalizedPower, Nat.descFactorial_succ, Nat.cast_mul,
    Nat.cast_sub hj.le, pow_succ, hp]
  field_simp

/-- Error in one derivative step when the normalized coefficient has norm at most one. -/
private lemma derivative_step_error {a q d d' b : ℂ} (h : a * d' = q * d)
    (ha : 1 ≤ ‖a‖) (hq : ‖q‖ ≤ 1) (hb : ‖b‖ = 1) :
    ‖d' - b‖ ≤ ‖d-b‖ + ‖q-1‖ + ‖a-1‖ := by
  have hqa : ‖q - a‖ ≤ ‖q - 1‖ + ‖a - 1‖ := by
    simpa only [dist_eq_norm, norm_sub_rev (1 : ℂ) a] using dist_triangle q 1 a
  calc
    ‖d' - b‖ ≤ ‖a * (d' - b)‖ := by rw [norm_mul]; exact le_mul_of_one_le_left (norm_nonneg _) ha
    _ = ‖q * (d-b) + (q-a) * b‖ := by congr 1; linear_combination h
    _ ≤ ‖q‖ * ‖d-b‖ + ‖q-a‖ * ‖b‖ := by
      simpa only [norm_mul] using norm_add_le (q * (d-b)) ((q-a) * b)
    _ ≤ _ := by rw [hb, mul_one]; linarith [mul_le_mul_of_nonneg_right hq (norm_nonneg (d-b))]

/-- Approximate the phase by taking `N³` Euler steps of size at most `N⁻²`. -/
private lemma euler_phase_error {N : ℕ} (hN : 2 ≤ N) {s : ℝ}
    (hs : |s| ≤ 1 / (N : ℝ)^2) :
    ‖(1 + (s : ℂ) * I)^(N^3) - (exp ((s : ℂ) * I))^(N^3)‖ ≤ 2 / N := by
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hnpos : (0 : ℝ) < N := by linarith
  have hz : ‖(s : ℂ) * I‖ ≤ 1 / (N : ℝ)^2 := by
    simpa only [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs] using hs
  have hsmall : 1 / (N : ℝ)^2 ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    nlinarith
  have hlocal : ‖(1 + (s : ℂ)*I) - exp ((s : ℂ)*I)‖ ≤ 1 / (N : ℝ)^4 := by
    calc
      _ = ‖exp ((s : ℂ)*I) - 1 - (s : ℂ)*I‖ := by rw [← norm_neg]; congr 1; ring
      _ ≤ ‖(s : ℂ)*I‖ ^ 2 := Complex.norm_exp_sub_one_sub_id_le (hz.trans hsmall)
      _ ≤ (1 / (N : ℝ)^2)^2 := by gcongr
      _ = _ := by ring
  have hscale : ((N^3 : ℕ) : ℝ) * (1 / (N : ℝ)^4) = 1 / N := by
    push_cast; field_simp
  have hbudget : 2 * (((N^3 : ℕ) : ℝ) * (1 / (N : ℝ)^4)) ≤ 1 := by
    rw [hscale, mul_one_div, div_le_one hnpos]; exact hn
  simpa only [hscale, mul_one_div] using
    power_error (norm_exp_ofReal_mul_I s) hlocal hbudget (N^3) le_rfl

private lemma normalized_derivative_error {N : ℕ} (hN : 2 ≤ N) {a b : ℂ}
    (ha : 1 ≤ ‖a‖) (hstep : ‖a-1‖ ≤ 1 / (N : ℝ)^2) (hb : ‖b‖ = 1)
    (hzero : ‖a^(N^3) - b‖ ≤ 2 / (N : ℝ)) (j : ℕ) (hj : j ≤ N) :
    ‖normalizedPower (N^3) j a - b‖ ≤ 2 / (N : ℝ) + j * (2 / (N : ℝ)^2) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  induction j with
  | zero => simpa [normalizedPower] using hzero
  | succ j ih =>
    have hjN : j ≤ N := by omega
    have hjm : j < N^3 := lt_of_lt_of_le (by omega : j < N) (Nat.le_self_pow (by decide) N)
    let q : ℝ := 1 - j / (N : ℝ)^3
    have hq₀ : 0 ≤ q := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by exact_mod_cast hjm.le))
    have hq : ‖(q : ℂ)‖ ≤ 1 := by
      rw [norm_real, Real.norm_eq_abs, abs_of_nonneg hq₀]
      exact sub_le_self _ (by positivity)
    have hq₁ : ‖(q : ℂ) - 1‖ ≤ 1 / (N : ℝ)^2 := by
      calc
        _ = (j : ℝ) / (N : ℝ)^3 := by
          rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs]
          simp [q]; positivity
        _ ≤ (N : ℝ) / (N : ℝ)^3 := by gcongr
        _ = _ := by field_simp
    have hrec : a * normalizedPower (N^3) (j+1) a = (q : ℂ) * normalizedPower (N^3) j a := by
      simpa [q] using normalizedPower_step hjm a
    calc
      _ ≤ _ := derivative_step_error hrec ha hq hb
      _ ≤ (2 / (N : ℝ) + j * (2 / (N : ℝ)^2)) + 1 / (N : ℝ)^2 + 1 / (N : ℝ)^2 :=
        add_le_add (add_le_add (ih hjN) hq₁) hstep
      _ = _ := by push_cast; ring

/-- Uniform error bound for every derivative order up to `N` on `[-1, 1]`.
The quotient by `N` also gives the correct decay for order zero. -/
theorem iteratedDeriv_oscillation_error {N j : ℕ} (hN : 2 ≤ N) (hj : j ≤ N)
    {t : ℝ} (ht : |t| ≤ 1) :
    ‖iteratedDeriv j (oscillation N) t -
      (I * (N : ℂ))^j * exp (I * (N : ℂ) * (t : ℂ))‖ ≤ 4 * (N : ℝ)^j / N := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hnc : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  let s := t / (N : ℝ)^2
  let a := 1 + (s : ℂ) * I
  let b := (exp ((s : ℂ) * I))^(N^3)
  have hs : |s| ≤ 1 / (N : ℝ)^2 := by
    dsimp [s]; rw [abs_div, abs_of_pos (sq_pos_of_pos hn)]; gcongr
  have ha : 1 ≤ ‖a‖ := by simpa [a] using abs_re_le_norm a
  have hstep : ‖a-1‖ ≤ 1 / (N : ℝ)^2 := by
    simpa [a, norm_mul, norm_real, Real.norm_eq_abs] using hs
  have hb : ‖b‖ = 1 := by simp [b, norm_pow, norm_exp_ofReal_mul_I]
  have herror := normalized_derivative_error hN ha hstep hb (euler_phase_error hN hs) j hj
  have hphase : b = exp (I * (N : ℂ) * (t : ℂ)) := by
    dsimp [b, s]; rw [← exp_nat_mul]; congr 1; push_cast; field_simp
  have hbase : 1 + I / (N : ℂ)^2 * (t : ℂ) = a := by dsimp [a, s]; push_cast; ring
  have hderiv : iteratedDeriv j (oscillation N) t = (I * (N : ℂ))^j * normalizedPower (N^3) j a := by
    rw [iteratedDeriv_oscillation, hbase, normalizedPower, Nat.cast_pow]
    have hf : I / (N : ℂ)^2 = (I * (N : ℂ)) / (N : ℂ)^3 := by field_simp
    rw [hf, div_pow]; ring
  have hbudget : (j : ℝ) * (2 / (N : ℝ)^2) ≤ 2 / N := by
    calc
      _ ≤ (N : ℝ) * (2 / (N : ℝ)^2) := by gcongr
      _ = _ := by field_simp
  rw [hderiv, ← hphase, ← mul_sub, norm_mul, norm_pow, norm_mul, norm_I, one_mul, Complex.norm_natCast]
  calc
    _ ≤ (N : ℝ)^j * (2 / (N : ℝ) + 2 / N) :=
      mul_le_mul_of_nonneg_left (herror.trans (add_le_add le_rfl hbudget)) (by positivity)
    _ = _ := by ring

/-- A single constant and threshold work for all seven orders used in the seed. -/
theorem oscillation_error_through_six {N j : ℕ} (hN : 6 ≤ N) (hj : j ≤ 6)
    {t : ℝ} (ht : |t| ≤ 1) :
    ‖iteratedDeriv j (oscillation N) t -
      (I * (N : ℂ))^j * exp (I * (N : ℂ) * (t : ℂ))‖ ≤ 4 * (N : ℝ)^j / N :=
  iteratedDeriv_oscillation_error (by omega) (hj.trans hN) ht

end
end CRSpheres
