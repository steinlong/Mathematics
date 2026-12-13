import CRSpheres.RotationExpansion

/-! Bounds for the lower-order terms of the horizontal rotation expansion on the real sphere. -/

namespace CRSpheres

open MvPolynomial

noncomputable section

private lemma remainder_bound (w : Fin 3 → ℂ) (f : Poly2) {M : ℝ}
    (hu : ‖eval w zeta‖ ≤ 1) (hv : ‖eval w zetaBar‖ ≤ 1) (hz : ‖w 2‖ ≤ 1)
    (h : ∀ a b, a + b ≤ 4 → ‖eval w (horizontalPartial a b f)‖ ≤ M) :
    ‖eval w (rotationRemainder f)‖ ≤ 1304 * M := by
  let u := eval w zeta
  let v := eval w zetaBar
  let z := w 2
  have mono (c i j k : ℕ) : ‖(c : ℂ) * u ^ i * v ^ j * z ^ k‖ ≤ (c : ℝ) := by
    simp only [norm_mul, norm_pow, Complex.norm_natCast]
    calc
      _ ≤ (c : ℝ) * 1 ^ i * 1 ^ j * 1 ^ k := by gcongr
      _ = _ := by simp
  have c22 : ‖624 * u ^ 2 * z ^ 2‖ ≤ 624 := by simpa using mono 624 2 0 2
  have c21 : ‖96 * u ^ 3‖ ≤ 96 := by simpa using mono 96 3 0 0
  have c13 : ‖96 * u * v * z ^ 2 - 128 * z ^ 4‖ ≤ 96 + 128 := by
    apply norm_sub_le_of_le
    · simpa using mono 96 1 1 2
    · simpa using mono 128 0 0 4
  have c12 : ‖288 * u * z ^ 2 - 24 * u ^ 2 * v‖ ≤ 288 + 24 := by
    apply norm_sub_le_of_le
    · simpa using mono 288 1 0 2
    · simpa using mono 24 2 1 0
  have c11 : ‖48 * u ^ 2‖ ≤ 48 := by simpa using mono 48 2 0 0
  have h22 := norm_mul_le_of_le c22 (h 2 2 (by decide))
  have h21 := norm_mul_le_of_le c21 (h 2 1 (by decide))
  have h13 := norm_mul_le_of_le c13 (h 1 3 (by decide))
  have h12 := norm_mul_le_of_le c12 (h 1 2 (by decide))
  have h11 := norm_mul_le_of_le c11 (h 1 1 (by decide))
  simp only [rotationRemainder, map_sub, map_add, map_mul, map_pow, map_ofNat, eval_X]
  apply (norm_sub_le_of_le (norm_add_le_of_le (norm_add_le_of_le
    (norm_sub_le_of_le h22 h21) h13) h12) h11).trans_eq
  ring

private lemma sphere_coordinates {x y z : ℝ} (hs : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    ‖eval ![(x : ℂ), (y : ℂ), (z : ℂ)] zeta‖ ≤ 1 ∧
    ‖eval ![(x : ℂ), (y : ℂ), (z : ℂ)] zetaBar‖ ≤ 1 ∧ |z| ≤ 1 := by
  have hxy (t : ℝ) (ht : x ^ 2 + t ^ 2 ≤ 1) : ‖(x : ℂ) + (t : ℂ) * Complex.I‖ ≤ 1 := by
    have h := Complex.sq_norm ((x : ℂ) + (t : ℂ) * Complex.I)
    rw [Complex.normSq_add_mul_I] at h
    nlinarith
  constructor
  · simpa [zeta, mul_comm] using hxy y (by nlinarith [sq_nonneg z])
  constructor
  · simpa [zetaBar, mul_comm, sub_eq_add_neg] using hxy (-y) (by nlinarith [sq_nonneg z])
  · exact abs_le.mpr ⟨by nlinarith [sq_nonneg x, sq_nonneg y],
      by nlinarith [sq_nonneg x, sq_nonneg y]⟩

/-- After subtracting the sixth-order term, the fifth derivatives contribute at most
`480 |z|⁴ M₅`. The lower-order terms contribute at most `1304 M₄`. -/
theorem rotation_error_on_sphere (f : Poly2) {x y z M₄ M₅ : ℝ}
    (hs : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (h₄ : ∀ a b, a + b ≤ 4 →
      ‖eval ![(x : ℂ), (y : ℂ), (z : ℂ)] (horizontalPartial a b f)‖ ≤ M₄)
    (h₅ : ∀ a b, a + b = 5 →
      ‖eval ![(x : ℂ), (y : ℂ), (z : ℂ)] (horizontalPartial a b f)‖ ≤ M₅) :
    ‖eval ![(x : ℂ), (y : ℂ), (z : ℂ)] (T (horizontalLift f)) -
      64 * (z : ℂ) ^ 6 * eval ![(x : ℂ), (y : ℂ), (z : ℂ)] (horizontalPartial 2 4 f)‖ ≤
      480 * |z|^4 * M₅ + 1304 * M₄ := by
  let w : Fin 3 → ℂ := ![(x : ℂ), (y : ℂ), (z : ℂ)]
  obtain ⟨hu, hv, hz⟩ := sphere_coordinates hs
  have hz' : ‖w 2‖ ≤ 1 := by simpa [w, Complex.norm_real, Real.norm_eq_abs] using hz
  have hr := remainder_bound w f hu hv hz' h₄
  have fifth (c : ℕ) {u d : ℂ} (hU : ‖u‖ ≤ 1) (hd : ‖d‖ ≤ M₅) :
      ‖(c : ℂ) * u * (z : ℂ) ^ 4 * d‖ ≤ (c : ℝ) * |z|^4 * M₅ := by
    simp only [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ (c : ℝ) * 1 * |z|^4 * M₅ := by gcongr
      _ = _ := by ring
  have h23 := fifth 448 hu (h₅ 2 3 (by decide))
  have h14 := fifth 32 hv (h₅ 1 4 (by decide))
  change ‖eval w (T (horizontalLift f)) - 64 * (z : ℂ) ^ 6 * eval w (horizontalPartial 2 4 f)‖ ≤ _
  rw [rotation_horizontal_expansion]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, eval_X]
  change ‖64 * (z : ℂ) ^ 6 * _ - _ - _ + _ - 64 * (z : ℂ) ^ 6 * _‖ ≤ _
  rw [show ∀ a b c r : ℂ, a - b - c + r - a = r - b - c by intros; ring]
  apply (norm_sub_le_of_le (norm_sub_le_of_le hr h23) h14).trans_eq
  ring

/-- Multiplying by the perturbation scale `N⁻⁵` leaves a fifth-order error of size
`|z|⁴` and a lower-order error of size `1/N`, given the corresponding derivative bounds. -/
theorem perturbedSeed_truncation_bound {N : ℕ} (hN : 0 < N) {x y z M₄ M₅ : ℝ}
    (hs : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (h₄ : ∀ a b, a + b ≤ 4 → ‖eval ![(x : ℂ), (y : ℂ), (z : ℂ)]
      (horizontalPartial a b (horizontalSeed N))‖ ≤ M₄ * (N : ℝ) ^ 4)
    (h₅ : ∀ a b, a + b = 5 → ‖eval ![(x : ℂ), (y : ℂ), (z : ℂ)]
      (horizontalPartial a b (horizontalSeed N))‖ ≤ M₅ * (N : ℝ) ^ 5) :
    ‖eval ![(x : ℂ), (y : ℂ), (z : ℂ)] (T (perturbedSeed N) - T phi0) -
      ((N : ℂ) ^ 5)⁻¹ * (64 * (z : ℂ) ^ 6 *
        eval ![(x : ℂ), (y : ℂ), (z : ℂ)] (horizontalPartial 2 4 (horizontalSeed N)))‖ ≤
      480 * |z|^4 * M₅ + 1304 * M₄ / N := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have h := rotation_error_on_sphere (horizontalSeed N) hs h₄ h₅
  rw [T_perturbedSeed, ← rotation_horizontal_expansion, add_sub_cancel_left,
    map_mul, eval_C, ← mul_sub, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq
  field_simp

end
end CRSpheres
