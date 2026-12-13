import CRSpheres.SeedPhase
import Mathlib.Topology.Algebra.MvPolynomial

/-! Nonvanishing of the polynomial rotation on the real unit two-sphere. -/

namespace CRSpheres

open Complex MvPolynomial Set

noncomputable section

private abbrev Point := Fin 3 → ℝ
private abbrev Parameters := (Point × (ℝ × ℝ)) × ℝ

private def spherePoints : Set Point :=
  Icc (fun _ => -1) (fun _ => 1) ∩ {p | p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1}

private lemma mem_spherePoints {x y z : ℝ} (hs : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    ![x, y, z] ∈ spherePoints := by
  refine ⟨⟨?_, ?_⟩, hs⟩ <;> intro i <;> fin_cases i <;>
    simp <;> nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]

private def parameters : Set Parameters :=
  (spherePoints ×ˢ (Icc (-1) 1 ×ˢ Icc (-1) 1)) ×ˢ Icc 0 1

private lemma compact_parameters : IsCompact parameters := by
  have hc : IsClosed {p : Point | p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  exact ((isCompact_Icc.inter_right hc).prod (isCompact_Icc.prod isCompact_Icc)).prod isCompact_Icc

private def base (p : Point) : ℂ := eval (fun i => (p i : ℂ)) (T phi0)

private lemma continuous_base : Continuous base :=
  (MvPolynomial.continuous_eval (T phi0)).comp (continuous_pi fun i => by fun_prop)

/-- The weight s = 1/(1+64Nz⁶) keeps both terms bounded. At a limiting
zero either s = 0 or z = 0, as expressed by the second summand. -/
private def defect (q : Parameters) : ℝ :=
  ‖(q.2 : ℂ) * base q.1.1 + (1 - (q.2 : ℂ)) * phaseValue q.1.2.1 q.1.2.2‖ +
    q.2 * q.1.1 2 ^ 6

private lemma continuous_defect : Continuous defect := by
  have hA : Continuous (fun q : Parameters => base q.1.1) :=
    continuous_base.comp (continuous_fst.comp continuous_fst)
  have hG : Continuous (fun q : Parameters => phaseValue q.1.2.1 q.1.2.2) :=
    continuous_phaseValue.comp (continuous_snd.comp continuous_fst)
  unfold defect
  fun_prop (disch := assumption)

private lemma equator_mix_ne_zero (u v s : ℝ) (hs : s ∈ Icc 0 1) :
    (s : ℂ) * (144 * I) + (1 - (s : ℂ)) * phaseValue u v ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  norm_num [Complex.mul_re, Complex.mul_im] at hr hi
  rcases eq_or_lt_of_le hs.2 with he | hlt
  · linarith [show s = 1 from he, show (1 - s) * (phaseValue u v).im = 0 by rw [he]; ring]
  · have hr₀ : (phaseValue u v).re = 0 := hr.resolve_left (by linarith)
    have him := mul_pos (sub_pos.mpr hlt) (phaseValue_im_pos hr₀)
    linarith [hs.1]

private lemma defect_pos {q : Parameters} (hq : q ∈ parameters) : 0 < defect q := by
  obtain ⟨⟨p, u, v⟩, s⟩ := q
  obtain ⟨⟨hp, _⟩, hs⟩ := hq
  change s ∈ Icc 0 1 at hs
  let A := (s : ℂ) * base p + (1 - (s : ℂ)) * phaseValue u v
  change 0 < ‖A‖ + s * p 2 ^ 6
  have hzle := mul_nonneg hs.1 (by positivity : 0 ≤ p 2 ^ 6)
  by_contra! h
  have hA := norm_eq_zero.mp (show ‖A‖ = 0 by linarith [norm_nonneg A])
  rcases mul_eq_zero.mp (show s * p 2 ^ 6 = 0 by linarith [norm_nonneg A]) with hs₀ | hz
  · exact phaseValue_ne_zero u v (by simpa [A, hs₀] using hA)
  · have hz₀ : p 2 = 0 := by simpa using hz
    have hxy : p 0 ^ 2 + p 1 ^ 2 = 1 := by simpa [hz₀] using hp.2
    have hw : (fun i => (p i : ℂ)) = ![(p 0 : ℂ), (p 1 : ℂ), 0] := by
      funext i; fin_cases i <;> simp [hz₀]
    have hb : base p = 144 * I := by rw [base, hw, equator _ _ hxy]
    exact equator_mix_ne_zero u v s hs (by simpa only [A, hb] using hA)

private lemma defect_lower_bound : ∃ δ : ℝ, 0 < δ ∧ ∀ q ∈ parameters, δ ≤ defect q := by
  let q : Parameters := ((![0, 0, 1], 0, 0), 0)
  have hq : q ∈ parameters := by
    refine ⟨⟨mem_spherePoints (by norm_num), ?_⟩, ?_⟩ <;> norm_num [mem_Icc, q]
  obtain ⟨p, hp, hmin⟩ := compact_parameters.exists_isMinOn ⟨q, hq⟩ continuous_defect.continuousOn
  exact ⟨defect p, defect_pos hp, hmin⟩

-- Bound the fourth-order error using the sixth power controlled by the weight.
private lemma weighted_fourth {s z r h : ℝ} (hs : s ∈ Icc 0 1) (hr : 0 ≤ r)
    (hh : h ∈ Ioc 0 1) (h₆ : s * z ^ 6 ≤ r) : s * z ^ 4 ≤ h + r / h := by
  by_cases hz : z ^ 2 ≤ h
  · have hz' : z ^ 2 ≤ 1 := hz.trans hh.2
    have h₄ : z ^ 4 ≤ z ^ 2 := by nlinarith [mul_nonneg (sq_nonneg z) (sub_nonneg.mpr hz')]
    have hs₄ := mul_le_mul_of_nonneg_right hs.2 (by positivity : 0 ≤ z ^ 4)
    linarith [div_nonneg hr hh.1.le]
  · have hmul := mul_le_mul_of_nonneg_right (le_of_not_ge hz) (mul_nonneg hs.1 (by positivity : 0 ≤ z ^ 4))
    have : s * z ^ 4 ≤ r / h := (le_div_iff₀ hh.1).mpr (by linarith only [hmul, h₆])
    linarith [hh.1]

private lemma defect_bound_at_zero {N : ℕ} (hN : 6 ≤ N) {x y z : ℝ}
    (hsph : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hzero : eval ![(x : ℂ), (y : ℂ), (z : ℂ)] (T (perturbedSeed N)) = 0)
    {h : ℝ} (hh : h ∈ Ioc 0 1) :
    ∃ q ∈ parameters, defect q ≤ 1021184 * h + (1021184 / h + 1345729) / N := by
  let t : ℝ := 64 * N * z ^ 6
  let s : ℝ := (1 + t)⁻¹
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hden : 0 < 1 + t := by linarith
  have hs : s ∈ Icc 0 1 := ⟨(inv_pos.mpr hden).le, (inv_le_one₀ hden).mpr (by linarith)⟩
  have hst : s * t = 1 - s := by dsimp [s]; field_simp; ring
  have hstℂ : (s : ℂ) * (t : ℂ) = 1 - (s : ℂ) := by exact_mod_cast hst
  have hn : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h₆ : s * z ^ 6 ≤ 1 / N := by
    apply (le_div_iff₀ hn).mpr
    dsimp [t] at hst
    linarith only [hst, hs.1]
  let u := Real.cos (N * x)
  let v := Real.cos (N * y)
  let p : Point := ![x, y, z]
  let q : Parameters := ((p, u, v), s)
  have hq : q ∈ parameters := ⟨⟨mem_spherePoints hsph,
    ⟨⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩, ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩⟩⟩, hs⟩
  refine ⟨q, hq, ?_⟩
  have hw : (fun i => (p i : ℂ)) = ![(x : ℂ), (y : ℂ), (z : ℂ)] := by
    funext i; fin_cases i <;> rfl
  have he := sphere_seed_asymptotic hN hsph
  rw [map_sub, hzero, zero_sub, seedPhase_eq] at he
  have hE : ‖base p + (t : ℂ) * phaseValue u v‖ ≤ 1021184 * z ^ 4 + 1345728 / N := by
    rw [← norm_neg, neg_add, base, hw]
    simpa only [t, u, v, ofReal_mul, ofReal_pow, ofReal_ofNat, ofReal_natCast, sub_eq_add_neg,
      neg_mul, pow_abs, abs_of_nonneg (by positivity : 0 ≤ z ^ 4)] using he
  have h₄ := weighted_fourth hs (by positivity) hh h₆
  have hN' := mul_le_mul_of_nonneg_right hs.2 (by positivity : 0 ≤ (1345728 : ℝ) / N)
  calc
    defect q = s * ‖base p + (t : ℂ) * phaseValue u v‖ + s * z ^ 6 := by
      change ‖(s : ℂ) * base p + (1 - (s : ℂ)) * phaseValue u v‖ + _ = _
      rw [← hstℂ, mul_assoc, ← mul_add, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
      rfl
    _ ≤ s * (1021184 * z ^ 4 + 1345728 / N) + s * z ^ 6 := by gcongr
    _ ≤ 1021184 * (h + (1 / N) / h) + 1345728 / N + 1 / N := by
      linarith only [h₄, h₆, hN']
    _ = _ := by ring

/-- For every sufficiently large frequency, the explicit seed polynomial has
nowhere-vanishing sixth-order rotation on the full real unit sphere. -/
theorem sphere_eventually_nonzero :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 = 1 →
      eval ![(x : ℂ), (y : ℂ), (z : ℂ)] (T (perturbedSeed N)) ≠ 0 := by
  obtain ⟨δ, hδ, hmin⟩ := defect_lower_bound
  let h := min 1 (δ / (4 * 1021184))
  have hh : h ∈ Ioc 0 1 := ⟨lt_min (by norm_num) (by positivity), min_le_left ..⟩
  have hsmall : 1021184 * h ≤ δ / 4 := by
    linarith only [show h ≤ δ / (4 * 1021184) from min_le_right ..]
  obtain ⟨n, hn⟩ := exists_nat_gt ((1021184 / h + 1345729) * 2 / δ)
  refine ⟨max 6 n, fun N hN x y z hs hzero => ?_⟩
  have h₆ := (le_max_left 6 n).trans hN
  have hnN : (n : ℝ) ≤ N := by exact_mod_cast (le_max_right 6 n).trans hN
  have hpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlarge := (div_lt_iff₀ hδ).mp (hn.trans_le hnN)
  have hrem : (1021184 / h + 1345729) / N < δ / 2 :=
    (div_lt_iff₀ hpos).mpr (by linarith only [hlarge])
  obtain ⟨q, hq, hzero'⟩ := defect_bound_at_zero h₆ hs hzero hh
  linarith [hmin q hq]

/-- The same explicit perturbation before extending scalars to ℂ. -/
def rationalPerturbedSeed (N : ℕ) : MvPolynomial (Fin 3) ℚ :=
  -(X 0) * X 1 * (1 + X 2 ^ 2) ^ 2 +
    C ((N : ℚ) ^ 5)⁻¹ * rename Fin.castSucc (seedPolynomial N)

theorem map_rationalPerturbedSeed (N : ℕ) :
    map (algebraMap ℚ ℂ) (rationalPerturbedSeed N) = perturbedSeed N := by
  simp [rationalPerturbedSeed, perturbedSeed, phi0, horizontalLift, horizontalSeed, map_rename]

/-- A rational polynomial satisfying the nonvanishing criterion on the two-sphere. -/
theorem exists_rational_sphere_polynomial :
    ∃ p : MvPolynomial (Fin 3) ℚ, ∀ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 = 1 →
      eval ![(x : ℂ), (y : ℂ), (z : ℂ)] (T (map (algebraMap ℚ ℂ) p)) ≠ 0 := by
  obtain ⟨N, h⟩ := sphere_eventually_nonzero
  exact ⟨rationalPerturbedSeed N, by simpa only [map_rationalPerturbedSeed] using h N le_rfl⟩

end
end CRSpheres
