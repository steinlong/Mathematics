import CRSpheres.TrigApproximation
import Mathlib.Data.Nat.Choose.Sum

/-! Mixed derivatives of the two-variable trigonometric seed and its approximation. -/

namespace CRSpheres

open Finset
open scoped ContDiff

noncomputable section

private def seedWith (c s : ℝ → ℝ) (x y : ℝ) : ℝ :=
  c x + c y + s x * s y * (1 + c x * c y)

def trigSeed := seedWith Real.cos Real.sin
def polynomialSeed (N : ℕ) := seedWith (cosApprox N) (sinApprox N)

/-- Take `b` derivatives in the second coordinate, then `a` in the first. -/
def mixedDeriv (a b : ℕ) (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  iteratedDeriv a (fun u => iteratedDeriv b (f u) y) x

-- Dividing out the frequency makes products of derivatives of different orders comparable.
private def scaledD (r : ℝ) (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  iteratedDeriv n f x / r ^ n

private lemma scaledD_mul (r : ℝ) (n : ℕ) (x : ℝ) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    scaledD r n (f * g) x = ∑ i ∈ range (n + 1),
      (n.choose i : ℝ) * (scaledD r i f x * scaledD r (n - i) g x) := by
  simp only [scaledD, iteratedDeriv_mul hf.contDiffAt hg.contDiffAt, Finset.sum_div]
  apply sum_congr rfl
  intro i hi
  have hpow : r ^ n = r ^ i * r ^ (n - i) := by
    rw [← pow_add]; congr 1; have := mem_range.mp hi; omega
  rw [hpow]
  ring

-- Bounds on two values and on their difference, propagated through Leibniz sums.
private structure Bounds (δ M E x y : ℝ) : Prop where
  left : |x| ≤ M
  right : |y| ≤ M
  error : |x - y| ≤ E * δ

private lemma Bounds.add {δ M E P H x y u v : ℝ}
    (h : Bounds δ M E x y) (g : Bounds δ P H u v) :
    Bounds δ (M + P) (E + H) (x + u) (y + v) := by
  refine ⟨(abs_add_le _ _).trans (add_le_add h.left g.left),
    (abs_add_le _ _).trans (add_le_add h.right g.right), ?_⟩
  rw [show x + u - (y + v) = (x - y) + (u - v) by ring, add_mul]
  exact (abs_add_le _ _).trans (add_le_add h.error g.error)

private lemma Bounds.mul {δ M E P H x y u v : ℝ}
    (h : Bounds δ M E x y) (g : Bounds δ P H u v) :
    Bounds δ (M * P) (E * P + M * H) (x * u) (y * v) := by
  have hM := (abs_nonneg x).trans h.left
  constructor
  · rw [abs_mul]; exact mul_le_mul h.left g.left (abs_nonneg _) hM
  · rw [abs_mul]; exact mul_le_mul h.right g.right (abs_nonneg _) hM
  · calc
      _ = |(x - y) * u + y * (u - v)| := by congr 1; ring
      _ ≤ |x - y| * |u| + |y| * |u - v| := by simpa only [abs_mul] using abs_add_le ((x - y) * u) (y * (u - v))
      _ ≤ (E * δ) * P + M * (H * δ) := add_le_add
        (mul_le_mul h.error g.left (abs_nonneg _) ((abs_nonneg _).trans h.error))
        (mul_le_mul h.right g.error (abs_nonneg _) hM)
      _ = _ := by ring

private lemma abs_weighted_sum {n : ℕ} {w f : ℕ → ℝ} {A : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hf : ∀ i ∈ range n, |f i| ≤ A) :
    |∑ i ∈ range n, w i * f i| ≤ (∑ i ∈ range n, w i) * A := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  exact sum_le_sum fun i hi => by
    rw [abs_mul, abs_of_nonneg (hw i)]
    exact mul_le_mul_of_nonneg_left (hf i hi) (hw i)

private lemma binomial_bounds {n : ℕ} {δ M E : ℝ} {f g : ℕ → ℝ}
    (h : ∀ i ≤ n, Bounds δ M E (f i) (g i)) :
    Bounds δ (2 ^ n * M) (2 ^ n * E)
      (∑ i ∈ range (n + 1), (n.choose i : ℝ) * f i)
      (∑ i ∈ range (n + 1), (n.choose i : ℝ) * g i) := by
  have hsum : (∑ i ∈ range (n + 1), (n.choose i : ℝ)) = 2 ^ n := by exact_mod_cast Nat.sum_range_choose n
  have hw (i : ℕ) : 0 ≤ (n.choose i : ℝ) := by positivity
  have h' (i : ℕ) (hi : i ∈ range (n + 1)) := h i (by have := mem_range.mp hi; omega)
  constructor
  · simpa only [hsum] using abs_weighted_sum hw (fun i hi => (h' i hi).left)
  · simpa only [hsum] using abs_weighted_sum hw (fun i hi => (h' i hi).right)
  · rw [← sum_sub_distrib]
    simp_rw [← mul_sub]
    simpa only [hsum, mul_assoc] using abs_weighted_sum hw (fun i hi => (h' i hi).error)

private def oneFun : ℝ → ℝ := fun _ => 1

private def separatedValue (dx dy : (ℝ → ℝ) → ℝ) (c s : ℝ → ℝ) : ℝ :=
  dx c * dy oneFun + dx oneFun * dy c + dx s * dy s + dx (s * c) * dy (s * c)

private lemma deriv_four (n : ℕ) (x : ℝ) {f g h k : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) (hk : ContDiff ℝ ∞ k) :
    iteratedDeriv n (fun t => f t + g t + h t + k t) x =
      iteratedDeriv n f x + iteratedDeriv n g x + iteratedDeriv n h x + iteratedDeriv n k x := by
  rw [iteratedDeriv_fun_add (contDiff_infty.mp ((hf.add hg).add hh) n).contDiffAt
        (contDiff_infty.mp hk n).contDiffAt,
      iteratedDeriv_fun_add (contDiff_infty.mp (hf.add hg) n).contDiffAt (contDiff_infty.mp hh n).contDiffAt,
      iteratedDeriv_fun_add (contDiff_infty.mp hf n).contDiffAt (contDiff_infty.mp hg n).contDiffAt]

private lemma seed_mixed_formula (r : ℝ) (a b : ℕ) (x y : ℝ) {c s : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ c) (hs : ContDiff ℝ ∞ s) :
    mixedDeriv a b (seedWith c s) x y / r ^ (a + b) =
      separatedValue (fun f => scaledD r a f x) (fun f => scaledD r b f y) c s := by
  have hsep : seedWith c s = fun u v =>
      c u * oneFun v + oneFun u * c v + s u * s v + (s * c) u * (s * c) v := by
    funext u v; simp [seedWith, oneFun]; ring
  have hone : ContDiff ℝ ∞ oneFun := contDiff_const
  have hp : ContDiff ℝ ∞ (s * c) := hs.mul hc
  rw [mixedDeriv, hsep]
  have inner (u : ℝ) := deriv_four b y
    ((contDiff_const (c := c u)).mul hone) ((contDiff_const (c := oneFun u)).mul hc)
    ((contDiff_const (c := s u)).mul hs) ((contDiff_const (c := (s * c) u)).mul hp)
  simp only [iteratedDeriv_const_mul_field] at inner
  simp_rw [inner]
  rw [deriv_four a x (hc.mul contDiff_const) (hone.mul contDiff_const) (hs.mul contDiff_const)
    (hp.mul contDiff_const)]
  simp only [iteratedDeriv_mul_const_field]
  simp only [separatedValue, scaledD, pow_add]
  ring

/-- Derivatives of the four separated trigonometric terms, with the last term
written using the double-angle formula. -/
theorem mixedDeriv_trigSeed (a b : ℕ) (x y : ℝ) :
    mixedDeriv a b trigSeed x y =
      iteratedDeriv a Real.cos x * (if b = 0 then 1 else 0) +
      (if a = 0 then 1 else 0) * iteratedDeriv b Real.cos y +
      iteratedDeriv a Real.sin x * iteratedDeriv b Real.sin y +
      (2 ^ a * iteratedDeriv a Real.sin (2 * x) / 2) *
      (2 ^ b * iteratedDeriv b Real.sin (2 * y) / 2) := by
  have hd (n : ℕ) (t : ℝ) : iteratedDeriv n (Real.sin * Real.cos) t =
      2 ^ n * iteratedDeriv n Real.sin (2 * t) / 2 := by
    have h : Real.sin * Real.cos = fun u => Real.sin (2 * u) / 2 := by
      funext u
      simp only [Pi.mul_apply, Real.sin_two_mul]
      ring
    rw [h, iteratedDeriv_div_const, iteratedDeriv_comp_const_mul Real.contDiff_sin]
  have hone (n : ℕ) (t : ℝ) : iteratedDeriv n oneFun t = (if n = 0 then 1 else 0) :=
    iteratedDeriv_const
  simpa only [trigSeed, scaledD, separatedValue, one_pow, div_one, hone, hd] using
    seed_mixed_formula 1 a b x y Real.contDiff_cos Real.contDiff_sin

private lemma smooth_approximations (N : ℕ) :
    ContDiff ℝ ∞ (cosApprox N) ∧ ContDiff ℝ ∞ (sinApprox N) := by
  have h : ContDiff ℝ ∞ (oscillation N) :=
    (contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff)).pow (N ^ 3)
  exact ⟨Complex.reCLM.contDiff.comp h, Complex.imCLM.contDiff.comp h⟩

private lemma scaled_trig_bound {N j : ℕ} (hN : 6 ≤ N) {u v : ℝ}
    (hv : |v| ≤ 1) (hu : |u - (N : ℝ) ^ j * v| ≤ 4 * (N : ℝ) ^ j / N) :
    Bounds (1 / (N : ℝ)) 2 4 (u / (N : ℝ) ^ j) v := by
  have hn : (6 : ℝ) ≤ N := by exact_mod_cast hN
  have hn₀ : (0 : ℝ) < N := by linarith
  have hp : (0 : ℝ) < (N : ℝ) ^ j := by positivity
  have he : |u / (N : ℝ) ^ j - v| ≤ 4 * (1 / (N : ℝ)) := by
    calc
      _ = |u - (N : ℝ) ^ j * v| / (N : ℝ) ^ j := by
        rw [show u / (N : ℝ) ^ j - v = (u - (N : ℝ) ^ j * v) / (N : ℝ) ^ j by field_simp,
          abs_div, abs_of_pos hp]
      _ ≤ (4 * (N : ℝ) ^ j / N) / (N : ℝ) ^ j := by gcongr
      _ = _ := by field_simp
  have hδ : 4 * (1 / (N : ℝ)) ≤ 1 := by rw [mul_one_div, div_le_one hn₀]; linarith
  refine ⟨?_, hv.trans (by norm_num), he⟩
  have h := abs_add_le (u / (N : ℝ) ^ j - v) v
  rw [sub_add_cancel] at h
  linarith

private lemma trig_bounds {N j : ℕ} (hN : 6 ≤ N) (hj : j ≤ 6) {t : ℝ} (ht : |t| ≤ 1) :
    Bounds (1 / (N : ℝ)) 2 4 (scaledD N j (cosApprox N) t) (scaledD 1 j Real.cos (N * t)) ∧
    Bounds (1 / (N : ℝ)) 2 4 (scaledD N j (sinApprox N) t) (scaledD 1 j Real.sin (N * t)) := by
  obtain ⟨hc, hs⟩ := trig_approximation_error (by omega : 2 ≤ N) (hj.trans hN) ht
  simpa only [scaledD, one_pow, div_one] using
    And.intro (scaled_trig_bound hN (Real.abs_iteratedDeriv_cos_le_one j _) hc)
      (scaled_trig_bound hN (Real.abs_iteratedDeriv_sin_le_one j _) hs)

private lemma sin_cos_bounds {N j : ℕ} (hN : 6 ≤ N) (hj : j ≤ 6) {t : ℝ} (ht : |t| ≤ 1) :
    Bounds (1 / (N : ℝ)) (2 ^ j * 4) (2 ^ j * 16)
      (scaledD N j (sinApprox N * cosApprox N) t) (scaledD 1 j (Real.sin * Real.cos) (N * t)) := by
  obtain ⟨hc, hs⟩ := smooth_approximations N
  rw [scaledD_mul _ _ _ (contDiff_infty.mp hs j) (contDiff_infty.mp hc j),
      scaledD_mul _ _ _ Real.contDiff_sin Real.contDiff_cos]
  apply binomial_bounds
  intro i hi
  have hs' := (trig_bounds hN (hi.trans hj) ht).2
  have hc' := (trig_bounds hN (show j - i ≤ 6 by omega) ht).1
  convert hs'.mul hc' using 1 <;> norm_num

private lemma one_bounds (N j : ℕ) (t : ℝ) :
    Bounds (1 / (N : ℝ)) 1 0 (scaledD N j oneFun t) (scaledD 1 j oneFun (N * t)) := by
  by_cases hj : j = 0
  · subst j; constructor <;> simp [scaledD, oneFun]
  · have hconst (p : ℝ) : iteratedDeriv j oneFun p = 0 :=
      (iteratedDeriv_const (n := j) (c := (1 : ℝ)) (x := p)).trans (if_neg hj)
    constructor <;> simp [scaledD, hconst]

private lemma scaled_seed_bounds {N a b : ℕ} (hN : 6 ≤ N) (hab : a + b ≤ 6)
    {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    Bounds (1 / (N : ℝ)) (8 + 16 * 2 ^ (a + b)) (24 + 128 * 2 ^ (a + b))
      (mixedDeriv a b (polynomialSeed N) x y / (N : ℝ) ^ (a + b))
      (mixedDeriv a b trigSeed (N * x) (N * y)) := by
  have ha : a ≤ 6 := by omega
  have hb : b ≤ 6 := by omega
  obtain ⟨cx, sx⟩ := trig_bounds hN ha hx
  obtain ⟨cy, sy⟩ := trig_bounds hN hb hy
  have px := sin_cos_bounds hN ha hx
  have py := sin_cos_bounds hN hb hy
  have he := ((((cx.mul (one_bounds N b y)).add ((one_bounds N a x).mul cy)).add
    (sx.mul sy)).add (px.mul py))
  obtain ⟨hc, hs⟩ := smooth_approximations N
  have hmodel := seed_mixed_formula 1 a b ((N : ℝ) * x) ((N : ℝ) * y)
    Real.contDiff_cos Real.contDiff_sin
  simp only [one_pow, div_one] at hmodel
  rw [polynomialSeed, trigSeed, seed_mixed_formula _ _ _ _ _ hc hs, hmodel, pow_add (2 : ℝ)]
  unfold separatedValue
  convert he using 1 <;> ring

/-- A uniform absolute bound for all horizontal derivatives of the seed through order six. -/
theorem mixedDeriv_polynomialSeed_bound {N a b : ℕ} (hN : 6 ≤ N) (hab : a + b ≤ 6)
    {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |mixedDeriv a b (polynomialSeed N) x y| ≤ 1032 * (N : ℝ) ^ (a + b) := by
  have he := (scaled_seed_bounds hN hab hx hy).left
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hp : (0 : ℝ) < (N : ℝ) ^ (a + b) := by positivity
  rw [abs_div, abs_of_pos hp] at he
  apply (div_le_iff₀ hp).mp
  have hpow : (2 : ℝ) ^ (a + b) ≤ 2 ^ 6 := by gcongr; norm_num
  linarith

/-- The seed estimate on the closed square, with one constant for all mixed
derivative orders appearing in the sixth-order rotation operator. -/
theorem mixedDeriv_polynomialSeed_error {N a b : ℕ} (hN : 6 ≤ N) (hab : a + b ≤ 6)
    {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |mixedDeriv a b (polynomialSeed N) x y -
      (N : ℝ) ^ (a + b) * mixedDeriv a b trigSeed (N * x) (N * y)| ≤
        8216 * (N : ℝ) ^ (a + b) / N := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hnorm : |mixedDeriv a b (polynomialSeed N) x y / (N : ℝ) ^ (a + b) -
      mixedDeriv a b trigSeed (N * x) (N * y)| ≤ 8216 / N := by
    apply (scaled_seed_bounds hN hab hx hy).error.trans
    have hpow : (2 : ℝ) ^ (a + b) ≤ 2 ^ 6 := by gcongr; norm_num
    simp only [div_eq_mul_inv, one_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith
  have hp : 0 < (N : ℝ) ^ (a + b) := by positivity
  let d := mixedDeriv a b (polynomialSeed N) x y
  let e := mixedDeriv a b trigSeed (N * x) (N * y)
  change |d - (N : ℝ) ^ (a + b) * e| ≤ _
  calc
    _ = |(d / (N : ℝ) ^ (a + b) - e) * (N : ℝ) ^ (a + b)| := by congr 1; field_simp
    _ = |d / (N : ℝ) ^ (a + b) - e| * (N : ℝ) ^ (a + b) := by rw [abs_mul, abs_of_pos hp]
    _ ≤ (8216 / (N : ℝ)) * (N : ℝ) ^ (a + b) := mul_le_mul_of_nonneg_right hnorm hp.le
    _ = _ := by ring

end
end CRSpheres
