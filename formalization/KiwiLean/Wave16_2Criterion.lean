module

public import KiwiLean.Wave16_2Excluded
public import KiwiLean.Wave16_2Parity
public import KiwiLean.Wave16_2Cycle
public import KiwiLean.Wave16_2Position
public import KiwiLean.Wave16_2Diagonal
public import KiwiLean.Wave16_2Seed
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

@[expose] public section
namespace KiwiLean.Wave16_2

theorem diagonal_alternating {n m k : ℕ} (hk : 2 ≤ k) (hkm : k < m) (hm : m < n)
    (ht : m+k=n+1) (hc : Nat.Coprime (n-m) (n-k)) :
    alternatingGroup (Fin n) ≤ group n m k := by
  obtain ⟨u,w,z,g,hu,hw,hz,hg,h3,hgu,hgw,hgz,hfix⟩ := t1_seed hk hkm hm ht
  exact diagonal_alt_of_seed hk hkm hm ht hc hu hw hz hg h3 hgu hgw hgz hfix

/-- The two alternatives of the test. On the boundary the full commutator cycle
numbers the input positions; the divisor test inspects the two shorter reversals. -/
def passes {n : ℕ} [NeZero n] (m k : ℕ) : Prop :=
  Nat.Coprime (n-m) (n-k) ∧ oddGenerator n m k ∧
    ((n ≤ m+k ∧ (Odd n ∨ Odd (m+k-n))) ∨
     (m+k+1=n ∧ Odd n ∧ ∃ h : (comm n m k).IsCycleOn Set.univ, positionTest h))

theorem preprimitive_of_top {n m k : ℕ} (ht : group n m k = ⊤) :
    MulAction.IsPreprimitive (group n m k) (Fin n) := by
  rw [ht]
  let f : MulActionHom (fun p : Equiv.Perm (Fin n) => (⟨p,trivial⟩ : (⊤ : Subgroup (Equiv.Perm (Fin n))))) (Fin n) (Fin n) := ⟨id, fun _ _ => rfl⟩
  exact MulAction.IsPreprimitive.of_surjective (f:=f) Function.surjective_id

theorem passes_of_top (prior : PriorExclusions) {n m k : ℕ} [NeZero n]
    (hk : 2 ≤ k) (hkm : k < m) (hm : m < n) (hG : group n m k = ⊤) : passes (n:=n) m k := by
  have hc := prior.coprime hk hkm hm hG
  have hA : alternatingGroup (Fin n) ≤ group n m k := hG ▸ le_top
  refine ⟨hc,(top_iff_oddGenerator_of_alt hk hkm hm hA).mp hG,?_⟩
  rcases prior.triangle hk hkm hm hG with hbulk | ⟨ht,ho⟩
  · left
    refine ⟨hbulk,?_⟩
    by_contra! h
    exact even_even_excluded hk hkm hm hc h.1 h.2 hbulk hG
  · right
    let hcy := boundary_comm_isCycleOn hk hkm ht ho hc
    exact ⟨ht,ho,hcy,(positionTest_iff_preprimitive hcy (boundary_comm_reflection hk hkm ht)).mpr
      (preprimitive_of_top hG)⟩

#print axioms passes_of_top
#print axioms diagonal_alternating
#print axioms preprimitive_of_top
end KiwiLean.Wave16_2
