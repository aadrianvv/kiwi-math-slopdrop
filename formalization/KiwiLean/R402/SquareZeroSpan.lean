module

public import KiwiLean.R401.PencilNecessity

@[expose] public section

/-!
# R402 §1: the actual algebra behind the square-zero span

A complementary trace test makes a linear form kill its selected
element. If the linear killers of two selected elements span degree
one, every linear form kills their product. Generation by degree one
and the perfect trace then force the product to vanish below the
socle. This file does not assume that any two geometric planes are
transverse, nor that a rational selection exists.
-/

namespace KiwiLean.R402.SquareZeroSpan

open Module
open KiwiLean.R401.PencilCost KiwiLean.R401.PencilNecessity

noncomputable section

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

/-- The degree-one subspace annihilating the specified element. -/
def linearKillers {d : ℕ} (S : GradedSource K A d) (u : A) : Submodule K A :=
  S.piece 1 ⊓ (LinearMap.mulLeft K u).ker

/-- The first cut kills the corresponding element if the complementary
functional vanishes after multiplication by the cut form. -/
theorem linearForm_kills_of_trace_test {d s : ℕ} (S : GradedSource K A d)
    {L u : A} (hL : L ∈ S.piece 1) (hu : u ∈ S.piece s) (inside : s+1 ≤ d)
    (test : ∀ q ∈ S.piece (d-(s+1)), S.trace (u * (L*q)) = 0) :
    L ∈ linearKillers S u := by
  constructor
  · exact hL
  · apply LinearMap.mem_ker.mpr
    have graded := S.piece_mul s 1 (Submodule.mul_mem_mul hu hL)
    apply S.perfect (s+1) inside graded (Submodule.zero_mem _)
    rw [map_zero]
    apply LinearMap.ext
    intro q
    change S.trace ((u*L)*(q:A)) = 0
    rw [mul_assoc]
    exact test q q.property

/-- An element in a degree strictly below the socle cannot be killed by
every degree-one form. This follows directly from the R401 generated
grades and complementary perfect trace. -/
theorem eq_zero_of_killed_by_degree_one {d s : ℕ} (S : GradedSource K A d)
    {u : A} (graded : u ∈ S.piece s) (below : s < d)
    (killed : ∀ x ∈ S.piece 1, u*x = 0) : u = 0 := by
  have complementKilled : S.piece (d-s) ≤ (LinearMap.mulLeft K u).ker := by
    let t := d-s-1
    have decomp : d-s=t+1 := by dsimp [t]; omega
    rw [← S.generated (d-s), decomp, pow_succ']
    apply Submodule.mul_le.mpr
    intro x hx y _
    apply LinearMap.mem_ker.mpr
    change u*(x*y)=0
    rw [← mul_assoc, killed x hx, zero_mul]
  apply S.perfect s below.le graded (Submodule.zero_mem _)
  rw [map_zero]
  apply LinearMap.ext
  intro q
  change S.trace (u*(q:A)) = 0
  have zero : u*(q:A)=0 := LinearMap.mem_ker.mp (complementKilled q.property)
  rw [zero, map_zero]

/-- Spanning by two subspaces of linear killers forces the product of the
two corresponding elements to vanish, as long as its grade is below d. -/
theorem mul_eq_zero_of_spanning_killers {d r s : ℕ} (S : GradedSource K A d)
    {u v : A} (hu : u ∈ S.piece r) (hv : v ∈ S.piece s) (below : r+s < d)
    (span : S.piece 1 ≤ linearKillers S u ⊔ linearKillers S v) :
    u*v = 0 := by
  apply eq_zero_of_killed_by_degree_one S (S.piece_mul r s (Submodule.mul_mem_mul hu hv)) below
  intro x hx
  obtain ⟨L, hL, M, hM, eq⟩ := Submodule.mem_sup.mp (span hx)
  have killL : u*L=0 := LinearMap.mem_ker.mp hL.2
  have killM : v*M=0 := LinearMap.mem_ker.mp hM.2
  rw [← eq, mul_add, show u*v*L=(u*L)*v by ac_rfl,
    show u*v*M=u*(v*M) by ac_rfl, killL, killM, zero_mul, mul_zero, zero_add]

/-- The spanning hypothesis can be given as the actual four form span
for two annihilator pairs, even if their images in degree one have
linear relations. -/
theorem mul_eq_zero_of_spanning_pairs {d r s : ℕ} (S : GradedSource K A d)
    {u v L M L' M' : A} (hu : u ∈ S.piece r) (hv : v ∈ S.piece s) (below : r+s < d)
    (hL : L ∈ linearKillers S u) (hM : M ∈ linearKillers S u)
    (hL' : L' ∈ linearKillers S v) (hM' : M' ∈ linearKillers S v)
    (span : S.piece 1 ≤ Submodule.span K ({L,M,L',M'} : Set A)) : u*v = 0 := by
  apply mul_eq_zero_of_spanning_killers S hu hv below
  apply span.trans
  apply Submodule.span_le.mpr
  intro x hx
  rcases (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hx :
      x=L ∨ x=M ∨ x=L' ∨ x=M') with rfl | rfl | rfl | rfl
  · exact (le_sup_left : linearKillers S u ≤ _) hL
  · exact (le_sup_left : linearKillers S u ≤ _) hM
  · exact (le_sup_right : linearKillers S v ≤ _) hL'
  · exact (le_sup_right : linearKillers S v ≤ _) hM'

/-- Pointwise zero products pass to the two spans by linearity. -/
theorem span_mul_span_eq_bot (U V : Set A) (killed : ∀ u∈U, ∀ v∈V, u*v=0) :
    Submodule.span K U * Submodule.span K V = ⊥ := by
  apply le_antisymm ?_ bot_le
  apply Submodule.mul_le.mpr
  intro u hu v hv
  have killRows (u' : A) (inU : u' ∈ U) : Submodule.span K V ≤ (LinearMap.mulLeft K u').ker :=
    Submodule.span_le.mpr fun v' inV => LinearMap.mem_ker.mpr (killed u' inU v' inV)
  have killColumn : Submodule.span K U ≤ (LinearMap.mulLeft K v).ker := by
    apply Submodule.span_le.mpr
    intro u' inU
    have raw : u'*v = 0 := LinearMap.mem_ker.mp (killRows u' inU hv)
    exact LinearMap.mem_ker.mpr (by rw [show (LinearMap.mulLeft K v) u'=u'*v by simp [mul_comm], raw])
  have final : v*u=0 := LinearMap.mem_ker.mp (killColumn hu)
  exact (Submodule.mem_bot K).mpr (by rw [mul_comm, final])

end

end KiwiLean.R402.SquareZeroSpan
