import CRSpheres.IntegerExample

namespace CRSpheres

open MvPolynomial

/-- The infinitesimal rotation `z ∂ₓ − x ∂𝓏` acting on coordinate polynomials. -/
noncomputable def rotationXZ (p : MvPolynomial (Fin 3) ℤ) : MvPolynomial (Fin 3) ℤ :=
  rotation 0 p

/-- The coordinate rotation is tangent to every sphere centered at the origin. -/
theorem rotationXZ_radiusSq :
    rotationXZ (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2) = 0 := by
  simp [rotationXZ, rotation, Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul,
    pderiv_X, mul_left_comm, mul_comm]

end CRSpheres
