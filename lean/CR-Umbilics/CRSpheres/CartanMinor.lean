import CRSpheres.Cartan

/-! The cubic minor giving the factor 12|ξ|¹² in the first variation. -/

namespace CRSpheres

open Complex MvPolynomial

noncomputable section

private def cubicMatrix {R : Type*} [CommRing R] (a b c d : R) : Matrix (Fin 4) (Fin 4) R :=
  !![b ^ 3, 3 * b ^ 2 * d, 6 * b * d ^ 2, 6 * d ^ 3;
     a * b ^ 2, c * b ^ 2 + 2 * a * b * d, 4 * c * b * d + 2 * a * d ^ 2, 6 * c * d ^ 2;
     a ^ 2 * b, 2 * a * c * b + a ^ 2 * d, 2 * c ^ 2 * b + 4 * a * c * d, 6 * c ^ 2 * d;
     a ^ 3, 3 * a ^ 2 * c, 6 * a * c ^ 2, 6 * c ^ 3]

private lemma cubicMatrix_det {R : Type*} [CommRing R] (a b c d : R) :
    (cubicMatrix a b c d).det = 12 * (a * d - b * c) ^ 6 := by
  rw [Matrix.det_succ_row_zero]
  simp [Matrix.det_fin_three, Fin.sum_univ_succ, Matrix.submatrix_apply, cubicMatrix, Fin.succAbove]
  ring

private lemma cubicMatrix_derivatives (D : Derivation ℂ Poly4 Poly4) (a b c d : Poly4)
    (ha : D a = c) (hb : D b = d) (hc : D c = 0) (hd : D d = 0) :
    (fun j k : Fin 4 => (D^[k.val]) (![b ^ 3, a * b ^ 2, a ^ 2 * b, a ^ 3] j)) =
      cubicMatrix a b c d := by
  have hnum (n : ℕ) [n.AtLeastTwo] : D (OfNat.ofNat n : Poly4) = 0 := D.map_natCast n
  funext j k
  fin_cases j <;> fin_cases k <;>
    simp [cubicMatrix, Function.iterate_succ_apply', Derivation.leibniz_pow,
      smul_eq_mul, nsmul_eq_mul, hnum, ha, hb, hc, hd] <;> ring

private def zCoord (s : ℂ) : Poly4 := X 0 + C s * X 1
private def wCoord (s : ℂ) : Poly4 := X 2 + C s * X 3

private lemma K3_complex_coordinates :
    K3 (zCoord (-I)) = -wCoord I ∧ K3 (wCoord (-I)) = zCoord I ∧
    K3 (zCoord I) = 0 ∧ K3 (wCoord I) = 0 := by
  have hi : (C I : Poly4) ^ 2 = -1 := by rw [← map_pow, I_sq, map_neg, map_one]
  have hh : (2 : Poly4) * C (2 : ℂ)⁻¹ = 1 := by rw [← map_ofNat C 2, ← map_mul]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply mul_left_cancel₀ (by norm_num : (2 : Poly4) ≠ 0) <;>
    rw [K3, sphereField, Derivation.smul_apply, Algebra.smul_def, algebraMap_eq, ← mul_assoc, hh, one_mul] <;>
    simp [zCoord, wCoord, Derivation.add_apply, Derivation.smul_apply, Algebra.smul_def,
      algebraMap_eq, smul_eq_mul, pderiv_X, ← sq, hi] <;> ring

/-- The fourth antiholomorphic derivative kills every cubic row at the standard sphere. -/
theorem cartanMatrix_rho0_last_column (j : Fin 5) : cartanMatrix rho0 j 4 = 0 := by
  let a := zCoord (-I)
  let b := wCoord (-I)
  have hrows : cartanRows rho0 = ![b ^ 3, a * b ^ 2, a ^ 2 * b, a ^ 3, 0] := by
    simp [cartanRows, wirtinger4_rho0, cartanJ_rho0, a, b, zCoord, wCoord]
  obtain ⟨ha, hb, hd, hw⟩ := K3_complex_coordinates
  have hnum (n : ℕ) [n.AtLeastTwo] : K3 (OfNat.ofNat n : Poly4) = 0 := K3.map_natCast n
  unfold cartanMatrix
  rw [definingField_rho0, hrows]
  change K3 (K3 (K3 (K3 (![b ^ 3, a * b ^ 2, a ^ 2 * b, a ^ 3, 0] j)))) = 0
  fin_cases j <;> simp [a, b, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, hnum, ha, hb, hd, hw]

/-- The upper left 4×4 minor of the actual Cartan matrix for ρ₀, in real coordinates. -/
theorem cartan_cubic_minor_rho0 :
    ((cartanMatrix rho0).submatrix Fin.castSucc Fin.castSucc).det = 12 * (radiusSq4 X) ^ 6 := by
  let a := zCoord (-I)
  let b := wCoord (-I)
  let c := -wCoord I
  let d := zCoord I
  obtain ⟨ha, hb, hd, hw⟩ := K3_complex_coordinates
  have hc : K3 c = 0 := by simp [c, hw]
  have rows (j : Fin 4) : cartanRows rho0 j.castSucc = ![b ^ 3, a * b ^ 2, a ^ 2 * b, a ^ 3] j := by
    fin_cases j <;> simp [cartanRows, wirtinger4_rho0, a, b, zCoord, wCoord]
  have hmat : (cartanMatrix rho0).submatrix Fin.castSucc Fin.castSucc = cubicMatrix a b c d := by
    rw [← cubicMatrix_derivatives K3 a b c d ha hb hc hd]
    funext i j
    change ((definingField I rho0)^[j.val]) (cartanRows rho0 i.castSucc) = _
    rw [rows, definingField_rho0]
    rfl
  have hrad : a * d - b * c = radiusSq4 X := by
    have hi : (C I : Poly4) ^ 2 = -1 := by rw [← map_pow, I_sq, map_neg, map_one]
    simp [a, b, c, d, zCoord, wCoord, radiusSq4]
    ring_nf
    simp [hi]
    ring
  rw [hmat, cubicMatrix_det, hrad]

theorem eval_cartan_cubic_minor_on_sphere (v : Fin 4 → ℝ) (hv : radiusSq4 v = 1) :
    eval (fun j => (v j : ℂ)) ((cartanMatrix rho0).submatrix Fin.castSucc Fin.castSucc).det = 12 := by
  have he : eval (fun j => (v j : ℂ)) (radiusSq4 X) = ((radiusSq4 v : ℝ) : ℂ) := by
    simp [radiusSq4]
  simp [cartan_cubic_minor_rho0, he, hv, map_ofNat]

end
end CRSpheres
