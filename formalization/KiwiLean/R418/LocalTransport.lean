import KiwiLean.R418.LabelledFrame

/-! Lift independently transported finite families to the actual shuffle
frames, using conjugation for the order/cut stabilizers and source types.
The permanent pads consist of the exterior and test pads; the latter, not
all the permanent pads, govern the one-marker orbit comparisons. -/
namespace KiwiLean.R418

open Finset
open scoped Pointwise
variable {α G : Type*} [Group G] [MulAction G α]

/-- Simultaneous transport of the two test frames; necessity as well as
sufficiency is essential for uniqueness of the recovered gap. -/
theorem cutChange_transport {e k : ℕ} (p : Fin e ↪ α) (m m' : Fin (k+1) ↪ α)
    (g : G) (hp : ∀ j, g • p j = p j) (hm : ∀ j, g • m j = m' j) (i : Fin k) (x : α) :
    CutChange G p m' i (g • x) ↔ CutChange G p m i x := by
  have pback (j) : g⁻¹ • p j = p j :=
    (congrArg (g⁻¹ • ·) (hp j).symm).trans (inv_smul_smul g _)
  have mback (j) : g⁻¹ • m' j = m j := (congrArg (g⁻¹ • ·) (hm j).symm).trans (inv_smul_smul g _)
  constructor
  · intro hn H
    obtain ⟨a,ha,hx,hcross⟩ := H
    apply hn; refine ⟨g*(a*g⁻¹),?_,?_,?_⟩
    · intro j; rw [mul_smul,mul_smul,pback,ha,hp]
    · rw [mul_smul,mul_smul,inv_smul_smul,hx]
    · rw [mul_smul,mul_smul,mback,hcross,hm]
  · intro hn H
    obtain ⟨a,ha,hx,hcross⟩ := H
    apply hn; refine ⟨g⁻¹*(a*g),?_,?_,?_⟩
    · intro j; rw [mul_smul,mul_smul,hp,ha,pback]
    · rw [mul_smul,mul_smul,hx,inv_smul_smul]
    · rw [mul_smul,mul_smul,hm,hcross,mback]

/-- Common hypotheses on the two banks of anchors, independently of
whether their representatives are to be counted as tuples or sets. -/
structure LocalTransports (G α : Type*) [Group G] [MulAction G α] (b k : ℕ) where
  pads : Fin b ↪ α
  D : Finset α
  exterior : ∀ x ∈ D, ∃ d, pads d = x
  e : ℕ
  test : Fin e ↪ α
  testIn : ∀ j, ∃ d, pads d = test j
  m : Fin (k+1) ↪ α
  source : Fin k → Fin (k+1) ↪ α
  disjoint : ∀ i j, pads i ≠ m j
  orderTest : ∀ (g : G), (∀ a, g • test a = test a) → ∀ i j i' j',
     g • m i = m i' → g • m j = m j' → i < j → i' < j'
  tr : Fin k → G
  fixes : ∀ i d, tr i • pads d = pads d
  sends : ∀ i j, tr i • source i j = m j

namespace LocalTransports
variable {n b k t : ℕ}

private theorem conjugate_fix (F : LocalTransports G α b k) (i : Fin k) (g : G)
    (fix : ∀ d, g • F.pads d = F.pads d) (x : α) (hx : x ∈ F.D) :
    ((F.tr i)⁻¹ * (g * F.tr i)) • x = x := by
  obtain ⟨d,rfl⟩ := F.exterior x hx
  rw [mul_smul,mul_smul,F.fixes,fix]
  exact (congrArg ((F.tr i)⁻¹ • ·) (F.fixes i d).symm).trans (inv_smul_smul _ _)

/-- Lift actual ordered representatives and individual source cut/order
information to the counted frame. All distinctness and recovery in the
target action are derived; it is not assumed the moved data stay in a patch. -/
def tupleFrame (F : LocalTransports G α b k) (rep : Fin t → Fin n ↪ α)
    (off : ∀ a j d, rep a j ≠ F.pads d) (offM : ∀ a j i d, rep a j ≠ F.source i d)
    (cut : ∀ a j i l, CutChange G F.test (F.source i) l (rep a j) ↔ l = i)
    (apart : ∀ a c (g : G), (∀ x ∈ F.D, g • x = x) → (∀ j, g • rep a j = rep c j) → a = c) :
    TupleShuffleFrame G α n b k t where
  pads := F.pads
  testArity := F.e
  testPads := F.test
  testIn := F.testIn
  marker := F.m
  disjoint := F.disjoint
  orderTest := F.orderTest
  piece i a := F.tr i • rep a
  offPads i a j d he := off a j d ((MulAction.injective (F.tr i)) (he.trans (F.fixes i d).symm))
  offMarkers i a j d he := offM a j i d ((MulAction.injective (F.tr i)) (he.trans (F.sends i d).symm))
  uniqueCut i a j l := (cutChange_transport F.test (F.source i) F.m (F.tr i) (fun u => by
    obtain ⟨d,hd⟩ := F.testIn u; rw [← hd]; exact F.fixes i d) (F.sends i) l _).trans (cut a j i l)
  distinguish i a c g fix moved := apart a c ((F.tr i)⁻¹ * (g * F.tr i)) (F.conjugate_fix i g fix) (by
    intro j
    have hj : g • (F.tr i • rep a j) = F.tr i • rep c j := moved j
    rw [mul_smul,mul_smul,hj,inv_smul_smul])

/-- The same lifts for genuine n-element sets, with distinction tested
setwise (not ordered). The proof only asks what actually follows from
source representatives in distinct pointwise-exterior orbits. -/
noncomputable def setFrame [DecidableEq α] (F : LocalTransports G α b k) (rep : Fin t → Set.powersetCard α n)
    (off : ∀ a x, x ∈ (rep a).val → ∀ d, x ≠ F.pads d)
    (offM : ∀ a x, x ∈ (rep a).val → ∀ i d, x ≠ F.source i d)
    (cut : ∀ a x, x ∈ (rep a).val → ∀ i l, CutChange G F.test (F.source i) l x ↔ l = i)
    (apart : ∀ a c (g : G), (∀ x ∈ F.D, g • x = x) → g • rep a = rep c → a = c) :
    SetShuffleFrame G α n b k t where
  pads := F.pads
  testArity := F.e
  testPads := F.test
  testIn := F.testIn
  marker := F.m
  disjoint := F.disjoint
  orderTest := F.orderTest
  piece i a := F.tr i • rep a
  offPads i a x hx d := by
    rw [Set.powersetCard.coe_smul,Finset.mem_smul_finset] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    exact fun h => off _ _ hy d ((MulAction.injective (F.tr i)) (h.trans (F.fixes i d).symm))
  offMarkers i a x hx d := by
    rw [Set.powersetCard.coe_smul,Finset.mem_smul_finset] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    exact fun h => offM _ _ hy i d ((MulAction.injective (F.tr i)) (h.trans (F.sends i d).symm))
  uniqueCut i a x hx l := by
    rw [Set.powersetCard.coe_smul,Finset.mem_smul_finset] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    exact (cutChange_transport F.test (F.source i) F.m (F.tr i) (fun u => by
      obtain ⟨d,hd⟩ := F.testIn u; rw [← hd]; exact F.fixes i d) (F.sends i) l _).trans (cut a y hy i l)
  distinguish i a c g fix moved := apart a c ((F.tr i)⁻¹ * (g * F.tr i)) (F.conjugate_fix i g fix) (by
    rw [mul_smul,mul_smul,moved,inv_smul_smul])

end LocalTransports
end KiwiLean.R418
