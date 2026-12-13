import CRSpheres.WirtingerEstimate
import CRSpheres.RotationBounds

/-! The uniform first-order oscillatory term on the two-sphere. -/

namespace CRSpheres

open MvPolynomial Complex

noncomputable section

/-- The function G of the two phase variables in the oscillating seed. -/
def seedPhase : ℝ → ℝ → ℂ := wirtingerMixed 2 4 trigSeed

/-- Uniform sphere estimate with absolute constants, including the equator.
The only hypotheses are the frequency threshold and the sphere equation. -/
theorem sphere_seed_asymptotic {N : ℕ} (hN : 6 ≤ N) {x y z : ℝ}
    (hs : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    ‖eval ![(x : ℂ), (y : ℂ), (z : ℂ)] (T (perturbedSeed N) - T phi0) -
      64 * (N : ℂ) * (z : ℂ) ^ 6 * seedPhase (N * x) (N * y)‖ ≤
        1021184 * |z|^4 + 1345728 / N := by
  let w : Fin 3 → ℂ := ![(x : ℂ), (y : ℂ), (z : ℂ)]
  let J := eval w (horizontalPartial 2 4 (horizontalSeed N))
  let G := seedPhase (N * x) (N * y)
  let c := 64 * (z : ℂ) ^ 6
  have hn : 0 < N := by omega
  have hn₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hnℝ : (0 : ℝ) < N := by exact_mod_cast hn
  have hnℂ : (N : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hx : |x| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg y, sq_nonneg z],
    by nlinarith [sq_nonneg y, sq_nonneg z]⟩
  have hy : |y| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg x, sq_nonneg z],
    by nlinarith [sq_nonneg x, sq_nonneg z]⟩
  have hz : |z| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg x, sq_nonneg y],
    by nlinarith [sq_nonneg x, sq_nonneg y]⟩
  have low (a b : ℕ) (hab : a + b ≤ 4) :
      ‖eval w (horizontalPartial a b (horizontalSeed N))‖ ≤ 1032 * (N : ℝ) ^ 4 := by
    refine (horizontalSeed_wirtinger_bound hN (by omega : a + b ≤ 6) z hx hy).trans ?_
    gcongr
  have fifth (a b : ℕ) (hab : a + b = 5) :
      ‖eval w (horizontalPartial a b (horizontalSeed N))‖ ≤ 1032 * (N : ℝ) ^ 5 := by
    simpa only [hab] using horizontalSeed_wirtinger_bound hN (by omega : a + b ≤ 6) z hx hy
  have htr := perturbedSeed_truncation_bound hn hs low fifth
  have hJ : ‖J - (N : ℂ) ^ 6 * G‖ ≤ 8216 * (N : ℝ) ^ 6 / N :=
    horizontalSeed_wirtinger_error hN (by decide : 2 + 4 ≤ 6) z hx hy
  have hlead : ‖((N : ℂ) ^ 5)⁻¹ * (c * J) - 64 * (N : ℂ) * (z : ℂ) ^ 6 * G‖ ≤
      525824 * |z|^4 := by
    have hfactor : ((N : ℂ) ^ 5)⁻¹ * (c * J) - 64 * (N : ℂ) * (z : ℂ) ^ 6 * G =
        (((N : ℂ) ^ 5)⁻¹ * c) * (J - (N : ℂ) ^ 6 * G) := by
      dsimp only [c]; field_simp
    rw [hfactor]
    have hcoef : ‖((N : ℂ) ^ 5)⁻¹ * c‖ = ((N : ℝ) ^ 5)⁻¹ * (64 * |z|^6) := by
      simp [c, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ (((N : ℝ) ^ 5)⁻¹ * (64 * |z|^6)) * (8216 * (N : ℝ) ^ 6 / N) :=
        norm_mul_le_of_le hcoef.le hJ
      _ = 525824 * |z|^6 := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (abs_nonneg z) hz (by decide : 4 ≤ 6)) (by positivity)
  let A := eval w (T (perturbedSeed N) - T phi0)
  change ‖A - 64 * (N : ℂ) * (z : ℂ) ^ 6 * G‖ ≤ _
  calc
    _ = ‖(A - ((N : ℂ) ^ 5)⁻¹ * (c * J)) +
          (((N : ℂ) ^ 5)⁻¹ * (c * J) - 64 * (N : ℂ) * (z : ℂ) ^ 6 * G)‖ := by congr 1; ring
    _ ≤ _ := (norm_add_le_of_le htr hlead).trans_eq (by ring)

end
end CRSpheres
