import CRSpheres.SeedPolynomial
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! Relating formal partial derivatives over ℚ to derivatives of the evaluated real seed. -/

namespace CRSpheres

open MvPolynomial

noncomputable section

private abbrev QPoly2 := MvPolynomial (Fin 2) ℚ

private lemma coord_hasDerivAt (j : Fin 2) (w : ℝ → Fin 2 → ℝ) (t : ℝ)
    (hw : ∀ i, HasDerivAt (fun s => w s i) (if i = j then 1 else 0) t) (p : QPoly2) :
    HasDerivAt (fun s => aeval (w s) p) (aeval (w t) (pderiv j p)) t := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using hasDerivAt_const t (c : ℝ)
  | add p q hp hq => simpa using hp.fun_add hq
  | mul_X p i hp =>
    by_cases hij : i = j
    · subst i; simpa [pderiv_mul, mul_comm, add_comm] using hp.fun_mul (hw j)
    · simpa [pderiv_mul, pderiv_X_of_ne hij, hij, mul_comm] using hp.fun_mul (hw i)

private lemma iterated_coord_eval (j : Fin 2) (w : ℝ → Fin 2 → ℝ)
    (hw : ∀ t i, HasDerivAt (fun s => w s i) (if i = j then 1 else 0) t)
    (p : QPoly2) (n : ℕ) :
    iteratedDeriv n (fun t => aeval (w t) p) =
      fun t => aeval (w t) (((pderiv j : QPoly2 → QPoly2)^[n]) p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    rw [Function.iterate_succ_apply']
    exact (coord_hasDerivAt j w t (hw t) _).deriv

/-- Formal x and y partials, ordered as in `mixedDeriv`. -/
def cartesianPartial {R : Type*} [CommRing R] (a b : ℕ) (p : MvPolynomial (Fin 2) R) :
    MvPolynomial (Fin 2) R :=
  (pderiv 0)^[a] (((pderiv 1)^[b]) p)

theorem mixedDeriv_eval_rational (a b : ℕ) (p : MvPolynomial (Fin 2) ℚ) (x y : ℝ) :
    mixedDeriv a b (fun u v => aeval ![u, v] p) x y = aeval ![x, y] (cartesianPartial a b p) := by
  have hx (t : ℝ) (i : Fin 2) :
      HasDerivAt (fun s : ℝ => ![s, y] i) (if i = 0 then 1 else 0) t := by
    fin_cases i
    · exact hasDerivAt_id t
    · exact hasDerivAt_const t y
  have hy (u t : ℝ) (i : Fin 2) :
      HasDerivAt (fun s : ℝ => ![u, s] i) (if i = 1 then 1 else 0) t := by
    fin_cases i
    · exact hasDerivAt_const t u
    · exact hasDerivAt_id t
  unfold mixedDeriv cartesianPartial
  simp_rw [iterated_coord_eval 1 _ (hy _) p b]
  exact congrFun (iterated_coord_eval 0 _ hx _ a) x

/-- The formal derivatives of the constructed polynomial inherit its uniform analytic estimate. -/
theorem cartesianPartial_seed_error {N a b : ℕ} (hN : 6 ≤ N) (hab : a + b ≤ 6)
    {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |aeval ![x, y] (cartesianPartial a b (seedPolynomial N)) -
      (N : ℝ) ^ (a + b) * mixedDeriv a b trigSeed (N * x) (N * y)| ≤
        8216 * (N : ℝ) ^ (a + b) / N := by
  rw [← mixedDeriv_eval_rational]
  simpa only [eval_seedPolynomial] using mixedDeriv_polynomialSeed_error hN hab hx hy

end
end CRSpheres
