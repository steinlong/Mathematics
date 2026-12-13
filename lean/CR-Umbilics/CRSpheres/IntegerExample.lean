import CRSpheres.ConvexCorrection
import CRSpheres.CartanScaling

/-! An integer defining polynomial satisfying the algebraic nonvanishing criterion. -/

namespace CRSpheres

open MvPolynomial

noncomputable section

private lemma clear_denominators (P : RationalPoly4) :
    ∃ n : ℕ, 0 < n ∧ ∃ Z : MvPolynomial (Fin 4) ℤ,
      map (algebraMap ℤ ℚ) Z = C (n : ℚ) * P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a.den, Nat.pos_of_ne_zero a.den_ne_zero, C a.num, ?_⟩
    rw [map_C, ← map_mul]
    congr 1
    change (a.num : ℚ) = a.den * a
    have h := (eq_div_iff (by exact_mod_cast a.den_ne_zero : (a.den : ℚ) ≠ 0)).mp a.num_div_den.symm
    linarith
  | add p q hp hq =>
    obtain ⟨n, hn, u, hu⟩ := hp
    obtain ⟨m, hm, v, hv⟩ := hq
    refine ⟨n*m, Nat.mul_pos hn hm, C (m : ℤ) * u + C (n : ℤ) * v, ?_⟩
    simp only [map_add, map_mul, map_C, hu, hv, Nat.cast_mul]
    simp
    ring
  | mul_X p i hp =>
    obtain ⟨n, hn, u, hu⟩ := hp
    exact ⟨n, hn, u * X i, by simp only [map_mul, map_X, hu, mul_assoc]⟩

private lemma eval_integer_map (Z : MvPolynomial (Fin 4) ℤ) (v : Fin 4 → ℝ) :
    aeval v (map (algebraMap ℤ ℚ) Z) = aeval v Z := by
  change eval₂ (algebraMap ℚ ℝ) v (map (algebraMap ℤ ℚ) Z) = eval₂ (algebraMap ℤ ℝ) v Z
  rw [eval₂_map]
  congr 1

/-- The Hessian inequality is stated directly in the real coordinates of the
integer polynomial. The origin is interior and the entire zero set lies in
the closed unit ball. -/
theorem exists_integer_strongly_convex_cartan_level :
    ∃ S : MvPolynomial (Fin 4) ℤ,
      aeval (0 : Fin 4 → ℝ) S < 0 ∧
      (∃ v : Fin 4 → ℝ, aeval v S = 0) ∧
      (∀ v : Fin 4 → ℝ, aeval v S ≤ 0 → radiusSq4 v ≤ 1) ∧
      (∀ v h : Fin 4 → ℝ, 2 * radiusSq4 h ≤
        ∑ i, ∑ j, h i * h j * aeval v (pderiv i (pderiv j S))) ∧
      ∀ v : Fin 4 → ℝ, aeval v S = 0 → realEval4 v (cartanQ (map (algebraMap ℤ ℂ) S)) ≠ 0 := by
  obtain ⟨P, hP, hH⟩ := exists_strongly_convex_rational_cartan_level
  obtain ⟨n, hn, S, hS⟩ := clear_denominators P
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have he (v : Fin 4 → ℝ) : aeval v S = (n : ℝ) * aeval v P := by
    rw [← eval_integer_map S v, hS]
    simp
  have hc : map (algebraMap ℤ ℂ) S = C (n : ℂ) * map (algebraMap ℚ ℂ) P := by
    have ht : map (algebraMap ℤ ℂ) S = map (algebraMap ℚ ℂ) (map (algebraMap ℤ ℚ) S) := by
      rw [map_map]
      exact congrArg (fun f : ℤ →+* ℂ => map f S) (Subsingleton.elim _ _)
    rw [ht, hS]
    simp
  refine ⟨S, ?_, ?_, ?_, ?_, ?_⟩
  · rw [he]
    exact mul_neg_of_pos_of_neg hnR hP.origin
  · obtain ⟨v, hv⟩ := hP.has_zero
    exact ⟨v, by rw [he, hv, mul_zero]⟩
  · intro v hv
    exact hP.in_ball v (nonpos_of_mul_nonpos_right (he v ▸ hv) hnR)
  · intro v h
    have hZ : hessian4 (map (algebraMap ℤ ℚ) S) v h =
        ∑ i, ∑ j, h i * h j * aeval v (pderiv i (pderiv j S)) := by
      simp only [hessian4, pderiv_map, eval_integer_map]
    rw [← hZ, hS, hessian4_C_mul]
    have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
    have hnon := (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (radiusSq4_nonneg h)).trans (hH v h)
    push_cast
    exact (hH v h).trans (le_mul_of_one_le_left hnon hn₁)
  · intro v hv
    have hzero : aeval v P = 0 := (mul_eq_zero.mp ((he v).symm.trans hv)).resolve_left hnR.ne'
    rw [hc, cartanQ_scale, map_mul, map_pow, realEval4_C]
    exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hn.ne')) (hP.nonzero v hzero)

end
end CRSpheres
