import KiwiLean.R418.MarkedOrbitCount
import Mathlib.Order.Preorder.Finite

/-! R418 §4: the finite unlabelled shuffle. A frame records the concrete
outcomes of the order test, the one-moving-marker cut test and independent
placement of single representatives. The orbit injection for all words
and its quantitative bound are proved rather than postulated. -/
namespace KiwiLean.R418

open Finset
open scoped Pointwise

variable {α G : Type*} [Group G] [MulAction G α] [DecidableEq α]

/-- At gap i the two adjacent markers have different pointwise-stabilizer
orbits over the ordered pads and the data point y. -/
def CutChange (G : Type*) [Group G] [MulAction G α] {b k : ℕ}
    (pads : Fin b ↪ α) (marker : Fin (k+1) ↪ α) (i : Fin k) (y : α) : Prop :=
  ¬ ∃ h : G, (∀ a, h • pads a = pads a) ∧ h • y = y ∧
             h • marker i.castSucc = marker i.succ

/-- The order on the marker set is recoverable from the ordered pads.
On a finite linearly ordered marker set the associated monotone permutation
is the identity. -/
theorem marker_fixed_of_order {b k : ℕ} (pads : Fin b ↪ α) (marker : Fin k ↪ α)
    (test : ∀ (g : G), (∀ a, g • pads a = pads a) → ∀ i j i' j',
     g • marker i = marker i' → g • marker j = marker j' → i < j → i' < j')
    (g : G) (hp : ∀ a, g • pads a = pads a)
    (hm : g • (univ.map marker) = univ.map marker) :
    ∀ i, g • marker i = marker i := by
  classical
  have move (i : Fin k) : ∃ j, g • marker i = marker j := by
    have H := (Finset.smul_mem_smul_finset (a := g)
      (Finset.mem_map_of_mem marker (mem_univ i)))
    rw [hm] at H
    obtain ⟨j,_,hj⟩ := Finset.mem_map.mp H
    exact ⟨j,hj.symm⟩
  choose p hp' using move
  have strong : StrictMono p := fun i j hij => test g hp i j _ _ (hp' i) (hp' j) hij
  simpa only [strong.eq_id,id_eq] using hp'

omit [DecidableEq α] in
/-- The cut test is invariant under every transport fixing the pads and
markers. Conjugation is essential: the element witnessing equal types
before transport need not also fix the transported data point. -/
theorem cutChange_smul {b k : ℕ} (pads : Fin b ↪ α) (marker : Fin (k+1) ↪ α)
    (i : Fin k) (g : G) (hp : ∀ a, g • pads a = pads a)
    (hm : ∀ j, g • marker j = marker j) {y : α}
    (h : CutChange G pads marker i y) : CutChange G pads marker i (g • y) := by
  rintro ⟨a,ap,ay,am⟩
  have invp (t) : g⁻¹ • pads t = pads t :=
    (congrArg (g⁻¹ • ·) (hp t).symm).trans (inv_smul_smul g _)
  have invm (j) : g⁻¹ • marker j = marker j :=
    (congrArg (g⁻¹ • ·) (hm j).symm).trans (inv_smul_smul g _)
  apply h
  refine ⟨g⁻¹ * (a*g),?_,?_,?_⟩
  · intro j; rw [mul_smul,mul_smul,hp,ap,invp]
  · rw [mul_smul,mul_smul,ay,inv_smul_smul]
  · rw [mul_smul,mul_smul,hm,am,invm]

/-- These are local one-slot hypotheses, not a simultaneous code or a
global injection. Relocating one representative at a time gives them in
the paper. No disjointness between different gaps is stipulated. -/
structure SetShuffleFrame (G α : Type*) [Group G] [MulAction G α] [DecidableEq α]
    (n b k t : ℕ) where
  pads : Fin b ↪ α
  testArity : ℕ
  /-- Only order/cut pads, excluding D. A statement about types over
  y and the order pads must not be silently strengthened to name D too. -/
  testPads : Fin testArity ↪ α
  testIn : ∀ a, ∃ d, pads d = testPads a
  marker : Fin (k+1) ↪ α
  disjoint : ∀ i j, pads i ≠ marker j
  orderTest : ∀ (g : G), (∀ a, g • testPads a = testPads a) → ∀ i j i' j',
     g • marker i = marker i' → g • marker j = marker j' → i < j → i' < j'
  piece : Fin k → Fin t → Set.powersetCard α n
  offPads : ∀ i a y, y ∈ (piece i a).val → ∀ p, y ≠ pads p
  offMarkers : ∀ i a y, y ∈ (piece i a).val → ∀ p, y ≠ marker p
  uniqueCut : ∀ i a y, y ∈ (piece i a).val →
    ∀ j, CutChange G testPads marker j y ↔ j = i
  distinguish : ∀ i a c (g : G), (∀ d, g • pads d = pads d) →
     g • piece i a = piece i c → a = c

/-- Equation (3) from one-slot realizations, without ever choosing an
order on the marker subset of the resulting N-set. -/
theorem set_shuffle_count {n b k t : ℕ} (F : SetShuffleFrame G α n b k t)
    [Finite (SetOrbits G α (b+(k+1)+k*n))] :
    t^k ≤ Nat.card (SetOrbits G α (b+(k+1)+k*n)) * (b+(k+1)+k*n)^b *
               (b+(k+1)+k*n).choose (k+1) := by
  classical
  let D := univ.map F.pads
  let M := univ.map F.marker
  let U (w : Fin k → Fin t) := univ.biUnion (fun i => (F.piece i (w i)).val)
  let R (w : Fin k → Fin t) := (D ∪ M) ∪ U w
  have dm : Disjoint D M := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    obtain ⟨j,_,hj⟩ := mem_map.mp hy
    exact F.disjoint i j hj.symm
  have anchorDis (w : Fin k → Fin t) : Disjoint (D ∪ M) (U w) := by
    apply Finset.disjoint_left.mpr
    intro x hx hh
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hh
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨j,_,hj⟩ := mem_map.mp hx
      exact F.offPads i (w i) _ hi j hj.symm
    · obtain ⟨j,_,hj⟩ := mem_map.mp hx
      exact F.offMarkers i (w i) _ hi j hj.symm
  have cardU (w : Fin k → Fin t) : (U w).card = k*n := by
    have hd : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint (fun i => (F.piece i (w i)).val) := by
      intro i _ j _ hij
      apply Finset.disjoint_left.mpr
      intro x hi hj
      exact hij ((F.uniqueCut j _ x hj i).mp ((F.uniqueCut i _ x hi i).mpr rfl))
    rw [show (U w).card = ∑ i, (F.piece i (w i)).val.card from Finset.card_biUnion hd]
    simp
  have cardR (w : Fin k → Fin t) : (R w).card = b+(k+1)+k*n := by
    change #((D ∪ M) ∪ U w) = _
    rw [Finset.card_union_of_disjoint (anchorDis w), Finset.card_union_of_disjoint dm, cardU]
    simp [D,M]
  let under (w : Fin k → Fin t) : Set.powersetCard α (b+(k+1)+k*n) := ⟨R w,cardR w⟩
  let marks : Set.powersetCard α (k+1) := ⟨M,by simp [M]⟩
  have hp (w : Fin k → Fin t) (i : Fin b) : F.pads i ∈ (under w).val :=
    mem_union_left _ (mem_union_left _ (mem_map_of_mem F.pads (mem_univ i)))
  have hm (w : Fin k → Fin t) : marks.val ⊆ (under w).val :=
    fun _ h => mem_union_left _ (mem_union_right _ h)
  have hcount := @marked_set_count α G (Fin k → Fin t) _ _ _ (b+(k+1)+k*n) b (k+1)
    _ under (fun _ i => F.pads i) (fun _ => marks) hp hm
  have separation : ∀ (x y : Fin k → Fin t) (g : G), g • under x = under y →
      (∀ a, g • F.pads a = F.pads a) → g • marks = marks → x = y := by
    intro w v g hg hpad hmarkers
    have htest (j) : g • F.testPads j = F.testPads j := by
      obtain ⟨i,hi⟩ := F.testIn j
      rw [← hi]; exact hpad i
    have hmarker : ∀ i, g • F.marker i = F.marker i :=
      marker_fixed_of_order F.testPads F.marker F.orderTest g htest
        (show g • M = M from congrArg Subtype.val hmarkers)
    funext i
    apply F.distinguish i (w i) (v i) g hpad
    apply Subtype.ext
    apply Finset.eq_of_subset_of_card_le _ (by rw [(g • F.piece i (w i)).property,(F.piece i (v i)).property])
    intro y hy
    rw [Set.powersetCard.coe_smul, Finset.mem_smul_finset] at hy
    obtain ⟨x,hx,rfl⟩ := hy
    have hxu : x ∈ (under w).val := mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,hx⟩)
    have hgu : g • x ∈ (under v).val := by
      rw [← hg,Set.powersetCard.coe_smul]
      exact Finset.smul_mem_smul_finset hxu
    have cg := cutChange_smul F.testPads F.marker i g htest hmarker ((F.uniqueCut i _ _ hx i).mpr rfl)
    rcases mem_union.mp hgu with hbase | hdata
    · rcases mem_union.mp hbase with hd | hM
      · obtain ⟨j,_,hj⟩ := mem_map.mp hd
        exact False.elim (F.offPads i _ _ hx j ((MulAction.injective g) ((hj.symm).trans (hpad j).symm)))
      · obtain ⟨j,_,hj⟩ := mem_map.mp hM
        exact False.elim (F.offMarkers i _ _ hx j ((MulAction.injective g) ((hj.symm).trans (hmarker j).symm)))
    · obtain ⟨j,_,hj⟩ := mem_biUnion.mp hdata
      have hj' := (F.uniqueCut j _ _ hj i).mp cg
      simpa only [hj'] using hj
  simpa only [Nat.card_fun,Nat.card_fin] using hcount separation

end KiwiLean.R418
