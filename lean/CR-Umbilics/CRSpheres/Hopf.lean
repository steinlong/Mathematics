import CRSpheres.SphereNonvanishing
import Mathlib.Algebra.MvPolynomial.Monad

/-! Polynomial pullback by (z,w) ↦ (2 Re(zw), 2 Im(zw), |z|² − |w|²). -/

namespace CRSpheres

open Complex MvPolynomial

noncomputable section

abbrev Poly4 := MvPolynomial (Fin 4) ℂ

/-- Coordinates are ordered as Re z, Im z, Re w, Im w. -/
def hopfMap {R : Type*} [CommRing R] (v : Fin 4 → R) : Fin 3 → R :=
  ![2 * (v 0 * v 2 - v 1 * v 3), 2 * (v 0 * v 3 + v 1 * v 2),
    v 0 ^ 2 + v 1 ^ 2 - (v 2 ^ 2 + v 3 ^ 2)]

def radiusSq4 {R : Type*} [CommRing R] (v : Fin 4 → R) : R :=
  v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2

theorem hopfMap_complex (z w : ℂ) :
    hopfMap ![z.re, z.im, w.re, w.im] =
      ![2 * (z * w).re, 2 * (z * w).im, normSq z - normSq w] := by
  funext i
  fin_cases i <;> simp [hopfMap, Complex.mul_re, Complex.mul_im, Complex.normSq_apply, pow_two]

theorem hopf_radius_identity {R : Type*} [CommRing R] (v : Fin 4 → R) :
    hopfMap v 0 ^ 2 + hopfMap v 1 ^ 2 + hopfMap v 2 ^ 2 = radiusSq4 v ^ 2 := by
  simp [hopfMap, radiusSq4]
  ring

/-- The coefficients of the quadratic substitution are integers. -/
def hopfPullback {R : Type*} [CommRing R] :
    MvPolynomial (Fin 3) R →ₐ[R] MvPolynomial (Fin 4) R := bind₁ (hopfMap X)

private lemma hom_hopfMap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (v : Fin 4 → R) :
    (fun i => f (hopfMap v i)) = hopfMap (fun j => f (v j)) := by
  funext i
  fin_cases i <;> simp [hopfMap, map_ofNat]

theorem map_hopfPullback {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (p : MvPolynomial (Fin 3) R) : map f (hopfPullback p) = hopfPullback (map f p) := by
  simp [hopfPullback, map_bind₁, hom_hopfMap]

theorem eval_hopfPullback {R : Type*} [CommRing R] (v : Fin 4 → R) (p : MvPolynomial (Fin 3) R) :
    eval v (hopfPullback p) = eval (hopfMap v) p := by
  change eval₂Hom (RingHom.id R) v (bind₁ _ p) = _
  simp [eval₂Hom_bind₁, hom_hopfMap]

/-- At s = −i this is −w̄ ∂z + z̄ ∂w. At s = i it is −w ∂z̄ + z ∂w̄.
The common factor 1/2 is the normalization of the Wirtinger derivatives. -/
def sphereField (s : ℂ) : Derivation ℂ Poly4 Poly4 :=
  (2 : ℂ)⁻¹ • (-(X 2 + C s * X 3 : Poly4) • (pderiv 0 + s • pderiv 1) +
    (X 0 + C s * X 1 : Poly4) • (pderiv 2 + s • pderiv 3))

def L3 : Derivation ℂ Poly4 Poly4 := sphereField (-I)
def K3 : Derivation ℂ Poly4 Poly4 := sphereField I
def T3 (p : Poly4) : Poly4 := K3 (K3 (K3 (K3 (L3 (L3 p)))))

private def planarField (s : ℂ) : Derivation ℂ Poly3 Poly3 := rotation 0 + s • rotation 1

private lemma sphereField_X (s : ℂ) (hs : s ^ 2 = -1) (j : Fin 3) :
    sphereField s (hopfPullback (X j)) = hopfPullback (planarField s (X j)) := by
  have hh : (2 : Poly4) * C (2 : ℂ)⁻¹ = 1 := by
    rw [← map_ofNat C 2, ← map_mul]; norm_num
  have hi : (C s : Poly4) ^ 2 = -1 := by rw [← map_pow, hs, map_neg, map_one]
  apply mul_left_cancel₀ (by norm_num : (2 : Poly4) ≠ 0)
  rw [sphereField, Derivation.smul_apply, Algebra.smul_def, algebraMap_eq, ← mul_assoc, hh, one_mul]
  fin_cases j <;>
    simp [hopfPullback, hopfMap, planarField, rotation, Derivation.smul_apply, Derivation.sub_apply,
      Derivation.add_apply, pderiv_X, smul_eq_mul, Algebra.smul_def, algebraMap_eq,
      show ∀ j : Fin 4, (pderiv j : Derivation ℂ Poly4 Poly4) 2 = 0 from
        fun j => (pderiv j).map_natCast 2] <;>
    ring_nf <;> simp [hi] <;> ring

private lemma sphereField_hopf (s : ℂ) (hs : s ^ 2 = -1) (p : Poly3) :
    sphereField s (hopfPullback p) = hopfPullback (planarField s p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [hopfPullback, derivation_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, hp, sphereField_X s hs]

theorem L3_hopfPullback (p : Poly3) : L3 (hopfPullback p) = hopfPullback (L p) := by
  rw [L3, sphereField_hopf (-I) (by simp)]
  simp [planarField, L, Derivation.add_apply, Derivation.smul_apply, Algebra.smul_def, sub_eq_add_neg]

theorem K3_hopfPullback (p : Poly3) : K3 (hopfPullback p) = hopfPullback (K p) :=
  sphereField_hopf I Complex.I_sq p

/-- Intertwining for all orders as an identity of ambient polynomials. -/
theorem hopf_intertwines_iterates (a b : ℕ) (p : Poly3) :
    (K3^[a]) ((L3^[b]) (hopfPullback p)) = hopfPullback ((K^[a]) ((L^[b]) p)) := by
  have hL : Function.Semiconj (hopfPullback (R := ℂ)) L L3 := fun f => (L3_hopfPullback f).symm
  have hK : Function.Semiconj (hopfPullback (R := ℂ)) K K3 := fun f => (K3_hopfPullback f).symm
  rw [← hL.iterate_right b p, ← hK.iterate_right a]

theorem T3_hopfPullback (p : Poly3) : T3 (hopfPullback p) = hopfPullback (T p) := by
  simp only [T3, T, L3_hopfPullback, K3_hopfPullback]

private lemma sphereField_radiusSq (s : ℂ) : sphereField s (radiusSq4 X) = 0 := by
  simp [sphereField, radiusSq4, Derivation.smul_apply, Derivation.add_apply, pderiv_X,
    smul_eq_mul, Algebra.smul_def, algebraMap_eq]
  ring

theorem L3_radiusSq : L3 (radiusSq4 X) = 0 := sphereField_radiusSq (-I)
theorem K3_radiusSq : K3 (radiusSq4 X) = 0 := sphereField_radiusSq I

/-- The radial term used to make the perturbation convex preserves its sixth-order rotation. -/
theorem T3_add_radial (P : Poly4) (c : ℂ) (m : ℕ) :
    T3 (P + C c * (1 + radiusSq4 X) ^ m) = T3 P := by
  simp [T3, L3_radiusSq, Derivation.leibniz_pow]

theorem hopf_seed_nonzero {p : MvPolynomial (Fin 3) ℚ}
    (hp : ∀ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 = 1 →
      eval ![(x : ℂ), (y : ℂ), (z : ℂ)] (T (map (algebraMap ℚ ℂ) p)) ≠ 0)
    (v : Fin 4 → ℝ) (hv : radiusSq4 v = 1) :
    eval (fun j => (v j : ℂ)) (T3 (map (algebraMap ℚ ℂ) (hopfPullback p))) ≠ 0 := by
  let u : Fin 3 → ℝ := hopfMap v
  have hreal : hopfMap (fun j => (v j : ℂ)) = fun i => (u i : ℂ) :=
    (hom_hopfMap Complex.ofRealHom v).symm
  rw [map_hopfPullback, T3_hopfPullback, eval_hopfPullback, hreal]
  have hw : (fun i => (u i : ℂ)) = ![(u 0 : ℂ), (u 1 : ℂ), (u 2 : ℂ)] := by
    funext i; fin_cases i <;> rfl
  rw [hw]
  exact hp _ _ _ ((hopf_radius_identity v).trans (by rw [hv, one_pow]))

theorem three_sphere_eventually_nonzero :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ v : Fin 4 → ℝ, radiusSq4 v = 1 →
      eval (fun j => (v j : ℂ))
        (T3 (map (algebraMap ℚ ℂ) (hopfPullback (rationalPerturbedSeed N)))) ≠ 0 := by
  obtain ⟨N₀, hN₀⟩ := sphere_eventually_nonzero
  exact ⟨N₀, fun N hN => hopf_seed_nonzero (by simpa only [map_rationalPerturbedSeed] using hN₀ N hN)⟩

theorem exists_rational_three_sphere_polynomial :
    ∃ P : MvPolynomial (Fin 4) ℚ, ∀ v : Fin 4 → ℝ, radiusSq4 v = 1 →
      eval (fun j => (v j : ℂ)) (T3 (map (algebraMap ℚ ℂ) P)) ≠ 0 := by
  obtain ⟨p, hp⟩ := exists_rational_sphere_polynomial
  exact ⟨hopfPullback p, hopf_seed_nonzero hp⟩

theorem isCompact_unitSphere4 : IsCompact {v : Fin 4 → ℝ | radiusSq4 v = 1} := by
  have hc : IsClosed {v : Fin 4 → ℝ | radiusSq4 v = 1} := isClosed_eq (by unfold radiusSq4; fun_prop) continuous_const
  apply isCompact_Icc.of_isClosed_subset hc (s := Set.Icc (fun _ => (-1 : ℝ)) (fun _ => 1))
  intro v hv
  change v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = 1 at hv
  constructor <;> intro i <;> fin_cases i <;>
    dsimp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]

/-- The first variation has a positive margin on the whole three-sphere. -/
theorem exists_rational_three_sphere_lower_bound :
    ∃ (P : MvPolynomial (Fin 4) ℚ) (μ : ℝ), 0 < μ ∧
      ∀ v : Fin 4 → ℝ, radiusSq4 v = 1 →
        μ ≤ ‖eval (fun j => (v j : ℂ)) (T3 (map (algebraMap ℚ ℂ) P))‖ := by
  obtain ⟨P, hp⟩ := exists_rational_three_sphere_polynomial
  let A := T3 (map (algebraMap ℚ ℂ) P)
  have hc : Continuous (fun v : Fin 4 → ℝ => ‖eval (fun j => (v j : ℂ)) A‖) :=
    ((MvPolynomial.continuous_eval A).comp (continuous_pi fun i => by fun_prop)).norm
  have hne : (![1, 0, 0, 0] : Fin 4 → ℝ) ∈ {v | radiusSq4 v = 1} := by
    change (1 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2 = 1
    norm_num
  obtain ⟨v, hv, hmin⟩ := isCompact_unitSphere4.exists_isMinOn ⟨_, hne⟩ hc.continuousOn
  exact ⟨P, _, norm_pos_iff.mpr (hp v hv), fun w hw => hmin hw⟩

end
end CRSpheres
