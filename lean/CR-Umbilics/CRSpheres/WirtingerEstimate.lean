import CRSpheres.PolynomialDerivatives
import CRSpheres.RotationExpansion

/-! Transfer Cartesian derivative estimates to horizontal Wirtinger derivatives. -/

namespace CRSpheres

open MvPolynomial Complex Function

noncomputable section

private abbrev Jet := ℕ → ℕ → ℂ

-- One Wirtinger derivative applied to an array of Cartesian mixed derivatives.
private def step (s : ℂ) (J : Jet) : Jet := fun i j =>
  (2 : ℂ)⁻¹ * (J (i + 1) j + s * J i (j + 1))

private def combine (a b : ℕ) (J : Jet) : ℂ :=
  (((step I)^[b]) (((step (-I))^[a]) J)) 0 0

/-- The Cartesian formula for the indicated Wirtinger derivative of a smooth real function. -/
def wirtingerMixed (a b : ℕ) (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℂ :=
  combine a b (fun i j => (mixedDeriv i j f x y : ℂ))

/-- Cartesian expansion of 64 times the (2,4) derivative. Its symbol is
`(X + iY)² (X² + Y²)²`, the operator used to compute the phase in the paper. -/
theorem wirtingerMixed_two_four (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    64 * wirtingerMixed 2 4 f x y =
      ((mixedDeriv 6 0 f x y + mixedDeriv 4 2 f x y -
        mixedDeriv 2 4 f x y - mixedDeriv 0 6 f x y : ℝ) : ℂ) +
      2 * I * ((mixedDeriv 5 1 f x y + 2 * mixedDeriv 3 3 f x y +
        mixedDeriv 1 5 f x y : ℝ) : ℂ) := by
  simp only [wirtingerMixed, combine, iterate_succ_apply', iterate_zero_apply, step]
  push_cast
  simp only [← div_eq_inv_mul]
  ring_nf
  simp [Complex.I_sq, pow_succ]
  ring

theorem partials_commute {n : ℕ} (i j : Fin n) :
    Function.Commute (pderiv i : MvPolynomial (Fin n) ℂ → _) (pderiv j) := by
  intro p
  by_cases h : i = j
  · subst j; rfl
  ext m
  simp [coeff_pderiv, h, Ne.symm h, add_right_comm,
    mul_comm, mul_left_comm, mul_assoc]

private def direction (s : ℂ) (p : Poly2) : Poly2 :=
  C (2 : ℂ)⁻¹ * (pderiv 0 p + C s * pderiv 1 p)

private lemma partial_direction (i : Fin 2) (s : ℂ) :
    Function.Commute (pderiv i : Poly2 → Poly2) (direction s) := by
  intro p
  simp only [direction, pderiv_C_mul, map_add, partials_commute i 0 p, partials_commute i 1 p]

private def evalJet (w : Fin 2 → ℂ) (p : Poly2) : Jet :=
  fun i j => eval w (cartesianPartial i j p)

private lemma evalJet_direction (s : ℂ) (w : Fin 2 → ℂ) :
    Semiconj (evalJet w) (direction s) (step s) := by
  intro p
  funext i j
  unfold evalJet cartesianPartial step
  rw [((partial_direction 1 s).iterate_left j) p, ((partial_direction 0 s).iterate_left i) _]
  simp only [direction, map_add, map_mul, eval_C, iterate_succ_apply']
  rw [((partials_commute 1 0).iterate_right i) _]

private lemma evalJet_zero (w : Fin 2 → ℂ) (p : Poly2) : evalJet w p 0 0 = eval w p := rfl

private lemma combine_evalJet (w : Fin 2 → ℂ) (p : Poly2) (a b : ℕ) :
    combine a b (evalJet w p) = eval w (((direction I)^[b]) (((direction (-I))^[a]) p)) :=
  let q := ((direction (-I))^[a]) p
  calc
    _ = ((step I)^[b] (evalJet w q)) 0 0 :=
      congrArg (fun J : Jet => ((step I)^[b] J) 0 0) ((evalJet_direction (-I) w).iterate_right a p).symm
    _ = evalJet w (((direction I)^[b]) q) 0 0 :=
      congrArg (fun J : Jet => J 0 0) ((evalJet_direction I w).iterate_right b q).symm
    _ = _ := evalJet_zero w _

private lemma eval_horizontal (x y z : ℝ) (p : Poly2) (a b : ℕ) :
    eval ![(x : ℂ), (y : ℂ), (z : ℂ)] (horizontalPartial a b p) =
      combine a b (evalJet ![(x : ℂ), (y : ℂ)] p) := by
  let w : Fin 2 → ℂ := ![(x : ℂ), (y : ℂ)]
  have hm : dZeta = direction (-I) := by
    funext f; simp [dZeta, direction, sub_eq_add_neg]
  have hw : ![(x : ℂ), (y : ℂ), (z : ℂ)] ∘ Fin.castSucc = w := by
    funext i; fin_cases i <;> rfl
  rw [combine_evalJet, horizontalPartial, horizontalLift, eval_rename, hw, hm]
  rfl

private lemma rational_evalJet (x y : ℝ) (p : MvPolynomial (Fin 2) ℚ) (i j : ℕ) :
    evalJet ![(x : ℂ), (y : ℂ)] (map (algebraMap ℚ ℂ) p) i j =
      ((aeval ![x, y] (cartesianPartial i j p) : ℝ) : ℂ) := by
  let m := MvPolynomial.map (σ := Fin 2) (algebraMap ℚ ℂ)
  have h (k : Fin 2) : Semiconj m (pderiv k) (pderiv k) :=
    fun _ => pderiv_map.symm
  change eval _ (((pderiv 0)^[i]) (((pderiv 1)^[j]) (m p))) = _
  rw [← (h 1).iterate_right j p, ← (h 0).iterate_right i _]
  change eval _ (m (cartesianPartial i j p)) = _
  generalize cartesianPartial i j p = q
  induction q using MvPolynomial.induction_on with
  | C c => simp [m]
  | add f g hf hg => simp [hf, hg]
  | mul_X f k hf => fin_cases k <;> simp [m] at hf ⊢ <;> simp [hf]

private lemma step_error {s c : ℂ} (hs : ‖s‖ = 1) {A B : Jet} (i j : ℕ) {E : ℝ}
    (hx : ‖A (i + 1) j - c * B (i + 1) j‖ ≤ E)
    (hy : ‖A i (j + 1) - c * B i (j + 1)‖ ≤ E) :
    ‖step s A i j - c * step s B i j‖ ≤ E := by
  have h := norm_add_le_of_le hx (norm_mul_le_of_le (le_of_eq hs) hy)
  calc
    _ = ‖(2 : ℂ)⁻¹ * ((A (i + 1) j - c * B (i + 1) j) + s * (A i (j + 1) - c * B i (j + 1)))‖ := by
      congr 1; unfold step; ring
    _ ≤ (2 : ℝ)⁻¹ * (E + 1 * E) := by
      rw [norm_mul, norm_inv]; norm_num only [Complex.norm_ofNat]; gcongr
    _ = _ := by ring

private lemma iter_step_error {s c : ℂ} (hs : ‖s‖ = 1) (A B : Jet) (n i j : ℕ) (E : ℝ)
    (h : ∀ u v, u + v = i + j + n → ‖A u v - c * B u v‖ ≤ E) :
    ‖((step s)^[n] A) i j - c * ((step s)^[n] B) i j‖ ≤ E := by
  induction n generalizing i j with
  | zero => exact h i j (by omega)
  | succ n ih =>
    simp only [iterate_succ_apply']
    apply step_error hs
    · exact ih _ _ fun u v huv => h u v (by omega)
    · exact ih _ _ fun u v huv => h u v (by omega)

private lemma combine_error (a b : ℕ) (A B : Jet) (c : ℂ) (E : ℝ)
    (h : ∀ i j, i + j = a + b → ‖A i j - c * B i j‖ ≤ E) :
    ‖combine a b A - c * combine a b B‖ ≤ E := by
  apply iter_step_error (s := I) (by simp)
  intro i j hij
  apply iter_step_error (s := -I) (by simp)
  exact fun u v huv => h u v (by omega)

/-- The Cartesian approximation error is also a bound for each Wirtinger partial. -/
theorem horizontalSeed_wirtinger_error {N a b : ℕ} (hN : 6 ≤ N) (hab : a + b ≤ 6)
    {x y : ℝ} (z : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    ‖eval ![(x : ℂ), (y : ℂ), (z : ℂ)] (horizontalPartial a b (horizontalSeed N)) -
      (N : ℂ) ^ (a + b) * wirtingerMixed a b trigSeed (N * x) (N * y)‖ ≤
        8216 * (N : ℝ) ^ (a + b) / N := by
  rw [eval_horizontal, wirtingerMixed]
  apply combine_error
  intro i j hij
  rw [horizontalSeed, rational_evalJet, ← Complex.ofReal_natCast N, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  simpa only [hij] using cartesianPartial_seed_error hN (hij.trans_le hab) hx hy

/-- A uniform size bound for every horizontal Wirtinger partial used in the expansion. -/
theorem horizontalSeed_wirtinger_bound {N a b : ℕ} (hN : 6 ≤ N) (hab : a + b ≤ 6)
    {x y : ℝ} (z : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    ‖eval ![(x : ℂ), (y : ℂ), (z : ℂ)] (horizontalPartial a b (horizontalSeed N))‖ ≤
      1032 * (N : ℝ) ^ (a + b) := by
  rw [eval_horizontal]
  let A := evalJet ![(x : ℂ), (y : ℂ)] (horizontalSeed N)
  suffices h : ‖combine a b A - 0 * combine a b A‖ ≤ 1032 * (N : ℝ) ^ (a + b) by simpa using h
  apply combine_error
  intro i j hij
  simp only [zero_mul, sub_zero, A, horizontalSeed, rational_evalJet, Complex.norm_real, Real.norm_eq_abs]
  rw [← mixedDeriv_eval_rational]
  simpa only [eval_seedPolynomial, hij] using mixedDeriv_polynomialSeed_bound hN (hij.trans_le hab) hx hy

end
end CRSpheres
