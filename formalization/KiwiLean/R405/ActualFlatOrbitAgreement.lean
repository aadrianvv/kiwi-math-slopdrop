import KiwiLean.R405.FlatPhysicalDifferential
import KiwiLean.R405.OriginalRationalNeighborhoods

namespace KiwiLean.R405.FlatDifferential
open Set Polynomial Function
open scoped OnePoint Polynomial
noncomputable section
local notation "S" => OnePoint ℂ

/-- Finite marked points and poles are the literal exceptions to the affine
iterated differential calculation; infinity itself is also excluded. -/
def flatOrbitBad (p:GenuineRationalPair) (D:ℂ[X]) : Set S :=
  {∞} ∪ ((↑):ℂ→S) '' {z | p.Q.eval z=0 ∨ D.eval z=0}

theorem flatOrbitBad_finite (p:GenuineRationalPair) (D:ℂ[X]) (dn:D≠0) :
    (flatOrbitBad p D).Finite := by
  have H : {z:ℂ | p.Q.eval z=0 ∨ D.eval z=0} =
      {z:ℂ | p.Q.IsRoot z} ∪ {z:ℂ | D.IsRoot z} := rfl
  unfold flatOrbitBad
  rw [H]
  exact (finite_singleton _).union
    (((finite_setOfPred_isRoot p.qne).union (finite_setOfPred_isRoot dn)).image _)

private theorem flatOrbitBad_coe (p:GenuineRationalPair) (D:ℂ[X]) {z:ℂ}
    (h:(z:S)∉flatOrbitBad p D) : p.Q.eval z≠0 ∧ D.eval z≠0 := by
  constructor
  · intro hn
    exact h (Or.inr ⟨z,Or.inl hn,rfl⟩)
  · intro hn
    exact h (Or.inr ⟨z,Or.inr hn,rfl⟩)

theorem affine_step_agrees (p:GenuineRationalPair) {z:ℂ} (nz:p.Q.eval z≠0) :
    p.f (z:S)=(affineMap p z:S) := by
  simp [GenuineRationalPair.f,sphereRational,projectiveValue,affineMap,nz]

/-- At every step of a genuine sphere orbit outside finitely many actual
exceptions, the affine iterate is the exact original homogeneous map read.
In particular its denominator and density are nonzero. -/
theorem affine_orbit_agrees (p:GenuineRationalPair) (D:ℂ[X]) (n:ℕ) (z:ℂ)
    (good:∀ j≤n,(p.f^[j]) (z:S)∉flatOrbitBad p D) :
    (p.f^[n]) (z:S)=(( (affineMap p)^[ n]) z:S) ∧
      p.Q.eval (( (affineMap p)^[ n]) z)≠0 ∧ D.eval (( (affineMap p)^[ n]) z)≠0 := by
  induction n with
  | zero =>
    simp only [iterate_zero,id_eq]
    exact ⟨True.intro,flatOrbitBad_coe p D (good 0 le_rfl)⟩
  | succ n ih =>
    obtain ⟨E,NZ,_⟩ := ih (fun j hj=>good j (Nat.le_succ_of_le hj))
    have L : (p.f^[n+1]) (z:S)=(( (affineMap p)^[ n+1]) z:S) := by
      rw [iterate_succ_apply',iterate_succ_apply',E,affine_step_agrees p NZ]
    have h := good (n+1) le_rfl
    rw [L] at h
    exact ⟨L,flatOrbitBad_coe p D h⟩

#print axioms flatOrbitBad_finite
#print axioms affine_orbit_agrees
end
end KiwiLean.R405.FlatDifferential
