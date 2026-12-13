import CRSpheres.IntegerExample

/-! Print the formal statement and check its transitive axiom dependencies. -/

#check CRSpheres.exists_integer_strongly_convex_cartan_level

/-- info: 'CRSpheres.exists_integer_strongly_convex_cartan_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRSpheres.exists_integer_strongly_convex_cartan_level
