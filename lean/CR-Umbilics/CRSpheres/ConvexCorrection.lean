import CRSpheres.PerturbedLevel

/-! A rational radial correction dominating both the seed and its Hessian. -/

namespace CRSpheres

open MvPolynomial Finset

noncomputable section

/-- The real coordinate Hessian, evaluated twice on the same vector. -/
def hessian4 (P : RationalPoly4) (v h : Fin 4 → ℝ) : ℝ :=
  ∑ i, ∑ j, h i * h j * aeval v (pderiv i (pderiv j P))

theorem hessian4_add (P Q : RationalPoly4) (v h : Fin 4 → ℝ) :
    hessian4 (P + Q) v h = hessian4 P v h + hessian4 Q v h := by
  simp [hessian4, mul_add, sum_add_distrib]

theorem hessian4_C_mul (c : ℚ) (P : RationalPoly4) (v h : Fin 4 → ℝ) :
    hessian4 (C c * P) v h = (c : ℝ) * hessian4 P v h := by
  simp only [hessian4, pderiv_C_mul, map_mul, aeval_C, Finset.mul_sum]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  change _ * ((c : ℝ) * _) = _
  ring

private lemma partial_radius (i : Fin 4) :
    pderiv i (radiusSq4 X : RationalPoly4) = 2 * X i := by
  fin_cases i <;> simp [radiusSq4, pderiv_X]

private lemma hessian4_sphere (v h : Fin 4 → ℝ) :
    hessian4 (radiusSq4 X - 1) v h = 2 * radiusSq4 h := by
  simp [hessian4, Fin.sum_univ_four, radiusSq4, pderiv_X,
    show ∀ i : Fin 4, (pderiv i : Derivation ℚ RationalPoly4 RationalPoly4) 2 = 0 from
      fun i => (pderiv i).map_natCast 2]
  ring

private def radialBase : RationalPoly4 := 1 + radiusSq4 X

private lemma eval_radialBase (v : Fin 4 → ℝ) : aeval v radialBase = 1 + radiusSq4 v := by
  simp [radialBase, radiusSq4]

private lemma partial_radial_pow (i : Fin 4) (m : ℕ) :
    pderiv i (radialBase ^ (m + 1)) = C ((m : ℚ) + 1) * (radialBase ^ m * (2 * X i)) := by
  rw [pderiv_pow]
  simp [radialBase, partial_radius, map_natCast]
  ring

private lemma radial_quadratic (a b : ℝ) (v h : Fin 4 → ℝ) :
    (∑ i, ∑ j, h i * h j * (a * (v i * v j) + if i = j then b else 0)) =
      a * (∑ i, v i * h i) ^ 2 + b * radiusSq4 h := by
  simp [Fin.sum_univ_four, radiusSq4]
  ring

private lemma hessian4_radial (m : ℕ) (v h : Fin 4 → ℝ) :
    hessian4 (radialBase ^ (m + 2)) v h =
      (4 * (m + 2 : ℝ) * (m + 1) * (1 + radiusSq4 v) ^ m) * (∑ i, v i * h i) ^ 2 +
      (2 * (m + 2 : ℝ) * (1 + radiusSq4 v) ^ (m + 1)) * radiusSq4 h := by
  rw [← radial_quadratic]
  unfold hessian4
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  congr 1
  rw [partial_radial_pow j (m + 1), pderiv_C_mul, pderiv_mul, partial_radial_pow i m]
  have h₂ : (pderiv i : Derivation ℚ RationalPoly4 RationalPoly4) 2 = 0 := (pderiv i).map_natCast 2
  by_cases hij : i = j
  · subst j
    simp [h₂, eval_radialBase, map_ofNat]
    ring
  · simp [h₂, eval_radialBase, hij, Ne.symm hij, map_ofNat]
    ring

private lemma family_radial_bound {ι : Type*} [Fintype ι] (f : ι → RationalPoly4) :
    ∃ c m : ℕ, ∀ i v, |aeval v (f i)| ≤ (c : ℝ) * (1 + radiusSq4 v) ^ m := by
  classical
  choose c m hb using fun i => polynomial_radial_bound (f i)
  refine ⟨univ.sup c, univ.sup m, fun i v => (hb i v).trans ?_⟩
  have hc : c i ≤ univ.sup c := le_sup (mem_univ i)
  have hm : m i ≤ univ.sup m := le_sup (mem_univ i)
  have hr : 1 ≤ 1 + radiusSq4 v := by linarith [radiusSq4_nonneg v]
  gcongr

private lemma hessian4_abs_bound (P : RationalPoly4) (v h : Fin 4 → ℝ) (B : ℝ)
    (hb : ∀ i j, |aeval v (pderiv i (pderiv j P))| ≤ B) :
    |hessian4 P v h| ≤ 16 * B * radiusSq4 h := by
  have hentry (i j : Fin 4) : |h i * h j * aeval v (pderiv i (pderiv j P))| ≤ radiusSq4 h * B := by
    rw [abs_mul, abs_mul]
    have hi : |h i| * |h j| ≤ radiusSq4 h := by
      nlinarith [sq_nonneg (|h i| - |h j|), sq_abs (h i), sq_abs (h j),
        coord_sq_le_radiusSq4 h i, coord_sq_le_radiusSq4 h j]
    exact mul_le_mul hi (hb i j) (abs_nonneg _) (radiusSq4_nonneg h)
  unfold hessian4
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i : Fin 4, ∑ _j : Fin 4, radiusSq4 h * B := by
      apply sum_le_sum; intro i _
      exact (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => hentry i j)
    _ = _ := by simp; ring

/-- A single integral coefficient and exponent give a nonnegative correction
with positive semidefinite real Hessian everywhere. -/
theorem exists_convex_radialCorrection (P : RationalPoly4) :
    ∃ c m : ℕ, (∀ v : Fin 4 → ℝ, 0 ≤ aeval v (radialCorrection P c m)) ∧
      ∀ v h : Fin 4 → ℝ, 0 ≤ hessian4 (radialCorrection P c m) v h := by
  let f : Option (Fin 4 × Fin 4) → RationalPoly4 := fun t =>
    t.elim P (fun ij => pderiv ij.1 (pderiv ij.2 P))
  obtain ⟨c, m, hb⟩ := family_radial_bound f
  refine ⟨16 * c + 1, m + 2, ?_, ?_⟩
  · intro v
    have hr : 1 ≤ 1 + radiusSq4 v := by linarith [radiusSq4_nonneg v]
    have hp : |aeval v P| ≤ (c : ℝ) * (1 + radiusSq4 v) ^ m := hb none v
    have hc : (c : ℝ) ≤ ((16 * c + 1 : ℕ) : ℝ) := by exact_mod_cast (show c ≤ 16*c+1 by omega)
    have hdom : (c : ℝ) * (1 + radiusSq4 v) ^ m ≤ ((16*c+1 : ℕ) : ℝ) * (1 + radiusSq4 v) ^ (m+2) := by
      gcongr; omega
    rw [eval_radialCorrection]
    linarith [(abs_le.mp hp).1]
  · intro v h
    let r := 1 + radiusSq4 v
    have hr : 1 ≤ r := by dsimp [r]; linarith [radiusSq4_nonneg v]
    have hr₀ : 0 ≤ r := by linarith
    have hlow := (abs_le.mp (hessian4_abs_bound P v h (c * r ^ m)
      (fun i j => hb (some (i, j)) v))).1
    let k : ℝ := ((16*c+1 : ℕ) : ℝ)
    have hk : 0 ≤ k := by dsimp [k]; positivity
    have hk' : 16 * (c : ℝ) ≤ k := by dsimp [k]; push_cast; linarith
    have hdom : 16 * (c : ℝ) * r ^ m ≤ k * (2 * (m + 2 : ℝ) * r ^ (m + 1)) := by
      calc
        _ ≤ k * r ^ (m + 1) := by gcongr; omega
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ hk
          exact le_mul_of_one_le_left (pow_nonneg hr₀ _) (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have hdiag := mul_le_mul_of_nonneg_right hdom (radiusSq4_nonneg h)
    have hpos : 0 ≤ k * ((4 * (m + 2 : ℝ) * (m + 1) * r ^ m) * (∑ i, v i * h i) ^ 2) := by positivity
    rw [radialCorrection, hessian4_add, hessian4_C_mul]
    change 0 ≤ hessian4 P v h + k * hessian4 (radialBase ^ (m+2)) v h
    rw [hessian4_radial]
    dsimp only [r] at hlow hdiag hpos
    linarith only [hlow, hdiag, hpos]

/-- A rational defining polynomial with Hessian at least 2I on all of real four-space. -/
theorem exists_strongly_convex_rational_cartan_level :
    ∃ S : RationalPoly4, CartanLevelProperties S ∧
      ∀ v h : Fin 4 → ℝ, 2 * radiusSq4 h ≤ hessian4 S v h := by
  obtain ⟨P, hP⟩ := exists_rational_three_sphere_polynomial
  obtain ⟨c, m, hB, hH⟩ := exists_convex_radialCorrection P
  let B := radialCorrection P c m
  have hT (v : Fin 4 → ℝ) (hv : radiusSq4 v = 1) : realEval4 v (T3 (map (algebraMap ℚ ℂ) B)) ≠ 0 := by
    simpa only [B, map_radialCorrection, T3_add_radial, realEval4] using hP v hv
  obtain ⟨δ, hδ, hlevel⟩ := rationalDefining_small B hB hT
  obtain ⟨e, he, heδ⟩ := exists_pos_rat_lt hδ
  refine ⟨_, hlevel e he heδ, fun v h => ?_⟩
  rw [rationalDefining, hessian4_add, hessian4_C_mul, hessian4_sphere]
  exact le_add_of_nonneg_right (mul_nonneg (by exact_mod_cast he.le) (hH v h))

end
end CRSpheres
