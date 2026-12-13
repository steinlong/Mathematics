import CRSpheres.SeedEstimate
import Mathlib.Algebra.MvPolynomial.Eval

/-! A rational polynomial realizing the two-variable oscillating seed. -/

namespace CRSpheres

open MvPolynomial

noncomputable section

private abbrev RationalPoly := MvPolynomial (Fin 2) ℚ

/-- Real and imaginary polynomial parts of `(1 + i p)^k`. -/
private def powerParts (p : RationalPoly) : ℕ → RationalPoly × RationalPoly
  | 0 => (1, 0)
  | k + 1 =>
    let (u, v) := powerParts p k
    (u - p * v, v + p * u)

private lemma powerParts_eval (w : Fin 2 → ℝ) (p : RationalPoly) (k : ℕ) :
    ((aeval w (powerParts p k).1 : ℝ) : ℂ) +
      ((aeval w (powerParts p k).2 : ℝ) : ℂ) * Complex.I =
      (1 + ((aeval w p : ℝ) : ℂ) * Complex.I) ^ k := by
  induction k with
  | zero => simp [powerParts]
  | succ k ih =>
    rw [pow_succ, ← ih]
    simp only [powerParts, map_sub, map_add, map_mul, Complex.ofReal_sub,
      Complex.ofReal_add, Complex.ofReal_mul]
    ring_nf
    simp [Complex.I_sq]
    ring

private def coordinateParts (N : ℕ) (j : Fin 2) :=
  powerParts (C (1 / (N : ℚ) ^ 2) * X j) (N ^ 3)

private lemma coordinateParts_eval (w : Fin 2 → ℝ) (N : ℕ) (j : Fin 2) :
    aeval w (coordinateParts N j).1 = cosApprox N (w j) ∧
    aeval w (coordinateParts N j).2 = sinApprox N (w j) := by
  have h := powerParts_eval w (C (1 / (N : ℚ) ^ 2) * X j) (N ^ 3)
  have hbase : 1 + ((aeval w (C (1 / (N : ℚ) ^ 2) * X j) : ℝ) : ℂ) * Complex.I =
      1 + (Complex.I / (N : ℂ) ^ 2) * (w j : ℂ) := by
    simp
    ring
  rw [hbase] at h
  change ((aeval w (coordinateParts N j).1 : ℝ) : ℂ) +
    ((aeval w (coordinateParts N j).2 : ℝ) : ℂ) * Complex.I = oscillation N (w j) at h
  exact ⟨by simpa [cosApprox] using congrArg Complex.re h,
    by simpa [sinApprox] using congrArg Complex.im h⟩

/-- The polynomial `F_N` over the rationals in the two horizontal coordinates. -/
def seedPolynomial (N : ℕ) : MvPolynomial (Fin 2) ℚ :=
  let (cx, sx) := coordinateParts N 0
  let (cy, sy) := coordinateParts N 1
  cx + cy + sx * sy * (1 + cx * cy)

theorem eval_seedPolynomial (N : ℕ) (x y : ℝ) :
    aeval ![x, y] (seedPolynomial N) = polynomialSeed N x y := by
  obtain ⟨cx, sx⟩ := coordinateParts_eval ![x, y] N 0
  obtain ⟨cy, sy⟩ := coordinateParts_eval ![x, y] N 1
  simp only [seedPolynomial, map_add, map_mul, map_one, cx, cy, sx, sy]
  rfl

end
end CRSpheres
