import CRSpheres.Hopf

/-! A radial majorant for a polynomial on real four-space. -/

namespace CRSpheres

open MvPolynomial

noncomputable section

abbrev RationalPoly4 := MvPolynomial (Fin 4) ℚ

theorem coord_sq_le_radiusSq4 (v : Fin 4 → ℝ) (i : Fin 4) : v i ^ 2 ≤ radiusSq4 v := by
  unfold radiusSq4
  fin_cases i <;> dsimp <;> linarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]

theorem radiusSq4_nonneg (v : Fin 4 → ℝ) : 0 ≤ radiusSq4 v :=
  (sq_nonneg _).trans (coord_sq_le_radiusSq4 v 0)

/-- The exponent and coefficient can both be chosen as natural numbers. -/
theorem polynomial_radial_bound (P : RationalPoly4) :
    ∃ c m : ℕ, ∀ v : Fin 4 → ℝ, |aeval v P| ≤ c * (1 + radiusSq4 v) ^ m := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨c, hc⟩ := exists_nat_ge |(a : ℝ)|
    exact ⟨c, 0, fun v => by simpa using hc⟩
  | add p q hp hq =>
    obtain ⟨c, m, hp⟩ := hp
    obtain ⟨d, n, hq⟩ := hq
    refine ⟨c + d, m + n, fun v => ?_⟩
    have h₁ : 1 ≤ 1 + radiusSq4 v := by linarith [radiusSq4_nonneg v]
    have hm := pow_le_pow_right₀ h₁ (Nat.le_add_right m n)
    have hn := pow_le_pow_right₀ h₁ (Nat.le_add_left n m)
    rw [map_add, Nat.cast_add, add_mul]
    exact (abs_add_le ..).trans (add_le_add
      ((hp v).trans (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg c)))
      ((hq v).trans (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg d))))
  | mul_X p i hp =>
    obtain ⟨c, m, hp⟩ := hp
    refine ⟨c, m + 1, fun v => ?_⟩
    have hi : |v i| ≤ 1 + radiusSq4 v := by
      rw [abs_le]
      constructor <;> nlinarith [coord_sq_le_radiusSq4 v i, sq_nonneg (v i - 1), sq_nonneg (v i + 1),
        radiusSq4_nonneg v]
    rw [map_mul, aeval_X, abs_mul, pow_succ, ← mul_assoc]
    exact mul_le_mul (hp v) hi (abs_nonneg _) ((abs_nonneg _).trans (hp v))

def radialCorrection (P : RationalPoly4) (c m : ℕ) : RationalPoly4 :=
  P + C (c : ℚ) * (1 + radiusSq4 X) ^ m

theorem eval_radialCorrection (P : RationalPoly4) (c m : ℕ) (v : Fin 4 → ℝ) :
    aeval v (radialCorrection P c m) = aeval v P + c * (1 + radiusSq4 v) ^ m := by
  simp [radialCorrection, radiusSq4]

theorem map_radialCorrection (P : RationalPoly4) (c m : ℕ) :
    map (algebraMap ℚ ℂ) (radialCorrection P c m) =
      map (algebraMap ℚ ℂ) P + C (c : ℂ) * (1 + radiusSq4 X) ^ m := by
  simp [radialCorrection, radiusSq4]

end
end CRSpheres
