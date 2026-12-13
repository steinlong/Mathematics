import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Ring

/-! Real-variable derivatives of the polynomial approximation to `exp (i N t)`. -/

namespace CRSpheres

noncomputable section

/-- The complex polynomial used in the oscillating part of the spherical seed. -/
def oscillation (N : ℕ) (t : ℝ) : ℂ :=
  (1 + (Complex.I / (N : ℂ) ^ 2) * (t : ℂ)) ^ (N ^ 3)

private theorem affine_pow_derivative (a : ℂ) (m j : ℕ) :
    iteratedDeriv j (fun t : ℝ => (1 + a * (t : ℂ)) ^ m) =
      fun t : ℝ => ((m.descFactorial j : ℂ) * a ^ j) * (1 + a * (t : ℂ)) ^ (m - j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    have ha : HasDerivAt (fun s : ℝ => 1 + a * (s : ℂ)) a t := by
      exact ((hasDerivAt_const_mul (x := (t : ℂ)) a).const_add 1).comp_ofReal
    rw [((ha.fun_pow (m - j)).const_mul ((m.descFactorial j : ℂ) * a ^ j)).deriv]
    rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ, Nat.sub_sub]
    ring

/-- Exact formula for every derivative order, with the falling factorial accounting
for the vanishing of derivatives above the degree. -/
theorem iteratedDeriv_oscillation (N j : ℕ) (t : ℝ) :
    iteratedDeriv j (oscillation N) t =
      (((N ^ 3).descFactorial j : ℂ) * (Complex.I / (N : ℂ) ^ 2) ^ j) *
        (1 + (Complex.I / (N : ℂ) ^ 2) * (t : ℂ)) ^ (N ^ 3 - j) :=
  congrFun (affine_pow_derivative (Complex.I / (N : ℂ) ^ 2) (N ^ 3) j) t

end
end CRSpheres
