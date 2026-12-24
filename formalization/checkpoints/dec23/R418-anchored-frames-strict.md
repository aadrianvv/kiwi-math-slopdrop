# R418: strict genuine shuffle frames and intrinsic component action

The marked-set and marked-tuple counts and their full-liminf estimates are proved for actual permutation-orbit shuffles, given instantiated disjoint anchor frames. A non-totally-indiscernible dense sequence lies in its own persistent patch, based on a real forbidden adjacent transposition. The actual component action cannot have more marked tuple orbits than the original action. Bounded row obstruction thinning is independent. Construction of the actual anchored frames and the remaining component quantitative theorem are not asserted here.

UTF-8 restore paths under `formalization/`, with one trailing newline per source. Witnessed strict Lean 4.35.0 replay; sources, emitted objects, receipts are paired by digest.

```json
{
  "flags": [
    "-j1",
    "-DwarningAsError=true",
    "--error=hasSorry"
  ],
  "results": [
    {
      "module": "UnlabelledFrame",
      "source_sha256": "b54c4929d0077904f2e0ffa39e4deea60537caa09c0ce9885fe231b5e0bbef84",
      "object_sha256": "9008d503e885be110b2ffe52d638593702218f64c9b85a517952813c09006074",
      "strict_log": "START=2026-12-23T02:16:10Z\nb54c4929d0077904f2e0ffa39e4deea60537caa09c0ce9885fe231b5e0bbef84  KiwiLean/R418/UnlabelledFrame.lean\nEXIT=0\nEND=2026-12-23T02:16:14Z\nb54c4929d0077904f2e0ffa39e4deea60537caa09c0ce9885fe231b5e0bbef84  KiwiLean/R418/UnlabelledFrame.lean\n9008d503e885be110b2ffe52d638593702218f64c9b85a517952813c09006074  .lake/build/lib/lean/KiwiLean/R418/UnlabelledFrame.olean\n"
    },
    {
      "module": "LabelledFrame",
      "source_sha256": "d45c7ecbe31399c54aba16ff7ad6918f75ac4eeca06d75a0e79e252bf306f729",
      "object_sha256": "e31cdcf33f1b199dd4423d65041f25f21bab7455a0bf27ba3d7bd9a0df72c8f1",
      "strict_log": "START=2026-12-23T02:16:34Z\nd45c7ecbe31399c54aba16ff7ad6918f75ac4eeca06d75a0e79e252bf306f729  KiwiLean/R418/LabelledFrame.lean\nEXIT=0\nEND=2026-12-23T02:16:36Z\nd45c7ecbe31399c54aba16ff7ad6918f75ac4eeca06d75a0e79e252bf306f729  KiwiLean/R418/LabelledFrame.lean\ne31cdcf33f1b199dd4423d65041f25f21bab7455a0bf27ba3d7bd9a0df72c8f1  .lake/build/lib/lean/KiwiLean/R418/LabelledFrame.olean\n"
    },
    {
      "module": "FrameBounds",
      "source_sha256": "7c705d459bf04af13072ed3dc1c38cc15c19b55d91a5089b41f27290f5c4cb15",
      "object_sha256": "976c158e17a7262f6b705627ac8a5d1c9852a139b13e757ed5e728fe03b8bdb2",
      "strict_log": "START=2026-12-23T02:16:53Z\n7c705d459bf04af13072ed3dc1c38cc15c19b55d91a5089b41f27290f5c4cb15  KiwiLean/R418/FrameBounds.lean\nEXIT=0\nEND=2026-12-23T02:16:56Z\n7c705d459bf04af13072ed3dc1c38cc15c19b55d91a5089b41f27290f5c4cb15  KiwiLean/R418/FrameBounds.lean\n976c158e17a7262f6b705627ac8a5d1c9852a139b13e757ed5e728fe03b8bdb2  .lake/build/lib/lean/KiwiLean/R418/FrameBounds.olean\n"
    },
    {
      "module": "OwnPersistentPatch",
      "source_sha256": "8e2c54ea474c9057e83bfe22ce56b7d2010528c35192e9272ba3471f8db153ed",
      "object_sha256": "419bc071dc726f9694b229e2452575178c6609e4ab4a266e4130bd141fd93b64",
      "strict_log": "START=2026-12-23T02:16:39Z\n8e2c54ea474c9057e83bfe22ce56b7d2010528c35192e9272ba3471f8db153ed  KiwiLean/R418/OwnPersistentPatch.lean\n'KiwiLean.R418.sequence_in_own_persistent_patch' depends on axioms: [propext, Classical.choice, Quot.sound]\n'KiwiLean.R418.freely_reorders_component_transversal' depends on axioms: [propext, Classical.choice, Quot.sound]\nEXIT=0\nEND=2026-12-23T02:16:42Z\n8e2c54ea474c9057e83bfe22ce56b7d2010528c35192e9272ba3471f8db153ed  KiwiLean/R418/OwnPersistentPatch.lean\n419bc071dc726f9694b229e2452575178c6609e4ab4a266e4130bd141fd93b64  .lake/build/lib/lean/KiwiLean/R418/OwnPersistentPatch.olean\n"
    },
    {
      "module": "OrderWitness",
      "source_sha256": "45de1780b23b05f165be50e94401a849dd83031c7535640b4bb024ca27a3119f",
      "object_sha256": "26e1beaa2a3dd4a508d97ce52ae51a4c5ae9e9311b056a2cda89423064e06598",
      "strict_log": "START=2026-12-23T02:15:47Z\n45de1780b23b05f165be50e94401a849dd83031c7535640b4bb024ca27a3119f  KiwiLean/R418/OrderWitness.lean\nEXIT=0\nEND=2026-12-23T02:15:50Z\n45de1780b23b05f165be50e94401a849dd83031c7535640b4bb024ca27a3119f  KiwiLean/R418/OrderWitness.lean\n26e1beaa2a3dd4a508d97ce52ae51a4c5ae9e9311b056a2cda89423064e06598  .lake/build/lib/lean/KiwiLean/R418/OrderWitness.olean\n"
    },
    {
      "module": "ComponentAction",
      "source_sha256": "f960f2c2024df1c2c520fa208d619b1f7af043875b724df0b46ec0eb45a24a10",
      "object_sha256": "4fed7171fd2e7dbc98400ae31089eaa72cf9ddb1e6c309cbe947b06fd445196e",
      "strict_log": "START=2026-12-23T02:17:19Z\nf960f2c2024df1c2c520fa208d619b1f7af043875b724df0b46ec0eb45a24a10  KiwiLean/R418/ComponentAction.lean\n'KiwiLean.R418.componentAction' depends on axioms: [propext, Classical.choice, Quot.sound]\n'KiwiLean.R418.component_orbit_count_le' depends on axioms: [propext, Classical.choice, Quot.sound]\nEXIT=0\nEND=2026-12-23T02:17:21Z\nf960f2c2024df1c2c520fa208d619b1f7af043875b724df0b46ec0eb45a24a10  KiwiLean/R418/ComponentAction.lean\n4fed7171fd2e7dbc98400ae31089eaa72cf9ddb1e6c309cbe947b06fd445196e  .lake/build/lib/lean/KiwiLean/R418/ComponentAction.olean\n"
    },
    {
      "module": "ContactThinning",
      "source_sha256": "1b928c12da777c45f2e53c4c0c04700bde86ad34f9efbdf4c6f3d2104eed75b7",
      "object_sha256": "f088a6ef80ea5a2c4f37a37a2d92967adcdcff1e0e74b9a18d2d3f6767bdda6a",
      "strict_log": "START=2026-12-23T02:18:45Z\n1b928c12da777c45f2e53c4c0c04700bde86ad34f9efbdf4c6f3d2104eed75b7  KiwiLean/R418/ContactThinning.lean\nEXIT=0\nEND=2026-12-23T02:18:47Z\n1b928c12da777c45f2e53c4c0c04700bde86ad34f9efbdf4c6f3d2104eed75b7  KiwiLean/R418/ContactThinning.lean\nf088a6ef80ea5a2c4f37a37a2d92967adcdcff1e0e74b9a18d2d3f6767bdda6a  .lake/build/lib/lean/KiwiLean/R418/ContactThinning.olean\n"
    }
  ]
}
```

## `KiwiLean/R418/UnlabelledFrame.lean`

```lean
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
```

## `KiwiLean/R418/LabelledFrame.lean`

```lean
import KiwiLean.R418.UnlabelledFrame
import KiwiLean.R418.ShufflePositions
import Mathlib.Data.Fintype.Sum

/-! R418 §4, equation (2) for the actual finite tuple orbit space. Build
its large ordered tuples from single-gap placements; no simultaneous
realization, orbit-count inequality or globally compatible lifts are assumed. -/
namespace KiwiLean.R418

open Finset
open scoped Pointwise

variable {α G : Type*} [Group G] [MulAction G α]

/-- The order and cut tests on a chosen anchored list plus independently
relocated, individually distinguished tuple representatives in each gap. -/
structure TupleShuffleFrame (G α : Type*) [Group G] [MulAction G α] (n b k t : ℕ) where
  pads : Fin b ↪ α
  testArity : ℕ
  testPads : Fin testArity ↪ α
  testIn : ∀ a, ∃ d, pads d = testPads a
  marker : Fin (k+1) ↪ α
  disjoint : ∀ p j, pads p ≠ marker j
  orderTest : ∀ (g : G), (∀ a, g • testPads a = testPads a) → ∀ i j i' j',
     g • marker i = marker i' → g • marker j = marker j' → i < j → i' < j'
  piece : Fin k → Fin t → Fin n ↪ α
  offPads : ∀ i a j p, piece i a j ≠ pads p
  offMarkers : ∀ i a j p, piece i a j ≠ marker p
  uniqueCut : ∀ i a j l, CutChange G testPads marker l (piece i a j) ↔ l = i
  distinguish : ∀ i a c (g : G), (∀ d, g • pads d = pads d) →
     (∀ j, g • piece i a j = piece i c j) → a = c

private abbrev Positions (b k n : ℕ) := Fin b ⊕ Fin (k+1) ⊕ (Fin k × Fin n)
private abbrev ShuffleCode (k n t : ℕ) := Equiv.Perm (Fin (k+1)) × BlockShape k n × (Fin k → Fin t)

/-- The finite labelled count with factorial costs cleared. Marker positions
are freely permuted; the `(n!)^k` on the right charges exactly for forgetting
the internal position-order in each of the `k` data blocks. -/
theorem tuple_shuffle_count {n b k t : ℕ} (F : TupleShuffleFrame G α n b k t)
    [Finite (TupleOrbits G α (b+(k+1)+k*n))] :
    (k+1).factorial * (k*n).factorial * t^k ≤
      Nat.card (TupleOrbits G α (b+(k+1)+k*n)) * n.factorial^k := by
  classical
  let N := b+(k+1)+k*n
  let ν : Fin N ≃ Positions b k n := Fintype.equivOfCardEq (by simp [Positions,N]; omega)
  let data (w : Fin k → Fin t) (z : Fin k × Fin n) := F.piece z.1 (w z.1) z.2
  have dataInj (w) : Function.Injective (data w) := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ H
    have cut := (F.uniqueCut i (w i) j i).mpr rfl
    change CutChange G F.testPads F.marker i (data w (i,j)) at cut
    rw [H] at cut
    have hi := (F.uniqueCut i' (w i') j' i).mp cut
    subst i'; exact Prod.ext rfl ((F.piece i (w i)).injective H)
  let value (c : ShuffleCode k n t) : Positions b k n → α :=
    Sum.elim F.pads (Sum.elim (fun i => F.marker (c.1 i))
      (fun z => data c.2.2 (c.2.1.orient z)))
  have vinj (c) : Function.Injective (value c) := by
    apply F.pads.injective.sumElim
    · apply (F.marker.injective.comp c.1.injective).sumElim
      · exact (dataInj c.2.2).comp c.2.1.orient.injective
      · intro i z; exact (F.offMarkers _ _ _ _).symm
    · intro p z; cases z with
      | inl i => exact F.disjoint p (c.1 i)
      | inr j => exact (F.offPads _ _ _ p).symm
  let placed (c : ShuffleCode k n t) : Fin N ↪ α := ⟨fun z => value c (ν z),(vinj c).comp ν.injective⟩
  let orb (c : ShuffleCode k n t) : TupleOrbits G α N := Quotient.mk _ (placed c)
  have inject : Function.Injective orb := by
    rintro ⟨r,p,w⟩ ⟨s,q,v⟩ he
    -- `orbitRel` relates x,y by a witness sending y to x.
    obtain ⟨g,hg⟩ := Quotient.exact he
    have move (z : Positions b k n) : g • value (s,q,v) z = value (r,p,w) z := by
      have H := DFunLike.congr_fun hg (ν.symm z)
      change g • value (s,q,v) (ν (ν.symm z)) = value (r,p,w) (ν (ν.symm z)) at H
      simpa only [Equiv.apply_symm_apply] using H
    have hp (i) : g • F.pads i = F.pads i := move (Sum.inl i)
    have ht (i) : g • F.testPads i = F.testPads i := by
      obtain ⟨j,hj⟩ := F.testIn i; rw [← hj]; exact hp j
    have hm (i) : g • F.marker (s i) = F.marker (r i) := move (Sum.inr (Sum.inl i))
    let π : Equiv.Perm (Fin (k+1)) := s.symm.trans r
    have hπ (i) : g • F.marker i = F.marker (π i) := by
      simpa only [Equiv.apply_symm_apply,π,Equiv.trans_apply] using hm (s.symm i)
    have hprec : StrictMono π := fun i j hij => F.orderTest g ht i j _ _ (hπ i) (hπ j) hij
    have hmark (i) : g • F.marker i = F.marker i := by simpa only [hprec.eq_id,id_eq] using hπ i
    have hrs : r = s := Equiv.ext (fun i => F.marker.injective ((hm i).symm.trans (hmark (s i))))
    subst s
    have hdata (z : Fin k × Fin n) : g • data v (q.orient z) = data w (p.orient z) :=
      move (Sum.inr (Sum.inr z))
    have hq : q = p := by
      apply Subtype.ext; funext z
      let a := q.orient z
      let a' := p.orient z
      have h := cutChange_smul F.testPads F.marker a.1 g ht hmark
        ((F.uniqueCut a.1 (v a.1) a.2 a.1).mpr rfl)
      change CutChange G F.testPads F.marker a.1 (g • data v (q.orient z)) at h
      rw [hdata] at h
      exact (q.orient_fst z).symm.trans (((F.uniqueCut a'.1 (w a'.1) a'.2 a.1).mp h).trans (p.orient_fst z))
    subst q
    have hv : v = w := by
      funext i; apply F.distinguish i _ _ g hp; intro j
      have H := hdata (p.orient.symm (i,j))
      simpa only [Equiv.apply_symm_apply] using H
    rw [hv]
  have HC := Nat.card_le_card_of_injective orb inject
  have shapeCount : Nat.card (ShuffleCode k n t) =
      (k+1).factorial * (Nat.card (BlockShape k n) * t^k) := by
    simp only [ShuffleCode,Nat.card_prod,Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card (α := Equiv.Perm (Fin (k+1))),Fintype.card_perm,Fintype.card_fin]
  rw [shapeCount] at HC
  calc (k+1).factorial * (k*n).factorial * t^k =
        ((k+1).factorial * (Nat.card (BlockShape k n) * t^k)) * n.factorial^k := by
         rw [← BlockShape.card_mul_factorials k n]; ring
       _ ≤ _ := Nat.mul_le_mul_right _ HC

end KiwiLean.R418
```

## `KiwiLean/R418/FrameBounds.lean`

```lean
import KiwiLean.R418.NormalizedOrbitBounds
import KiwiLean.R418.LabelledFrame

/-! The quantitative endpoints of the finite anchor-frame construction.
The width `b` is fixed in the number of copies. No finite global code,
interpolation, entropy, or orbit-count inequality is taken as an input. -/
namespace KiwiLean.R418

open Filter
open scoped NNReal ENNReal

variable {α G : Type*} [Group G] [MulAction G α] [Infinite α]

private lemma shuffle_size_eq (n b k : ℕ) : shuffleSize n b k = b+(k+1)+k*n := by
  unfold shuffleSize; ring

/-- The unlabelled half of the patch bound from actual, independently
populated frames with a uniformly bounded number of permanent pads. -/
theorem set_patch_bound_of_frames [DecidableEq α] (oligo : ∀ m : ℕ, Finite (SetOrbits G α m))
    {n : ℕ} (hn : 0 < n) (b t : ℕ)
    (frames : ∀ k : ℕ, 0 < k → Nonempty (SetShuffleFrame G α n b k t))
    (hfin : liminf (rootRate (setOrbitSeq G α)) atTop ≠ ⊤) :
    (t:ℝ) ≤ markerEntropy n * ((liminf (rootRate (setOrbitSeq G α)) atTop).toNNReal : ℝ)^(n+1) := by
  apply set_patch_bound_of_shuffle oligo _ hn b _ hfin
  intro k hk
  let : Finite (SetOrbits G α (b+(k+1)+k*n)) := oligo _
  rw [shuffle_size_eq]
  change (t:ℝ)^k ≤ (Nat.card (SetOrbits G α (b+(k+1)+k*n)) : ℝ) * ((b+(k+1)+k*n : ℕ):ℝ)^b *
    ((b+(k+1)+k*n).choose (k+1):ℝ)
  exact_mod_cast set_shuffle_count (frames k hk).some

/-- The labelled half, with precisely the factorial normalization of the
original orbit space. The permanent padding width may depend on `n` and
on the finite collection of representatives, but not on `k`. -/
theorem tuple_patch_bound_of_frames (oligo : ∀ m : ℕ, Finite (TupleOrbits G α m))
    {n : ℕ} (hn : 0 < n) (b t : ℕ)
    (frames : ∀ k : ℕ, 0 < k → Nonempty (TupleShuffleFrame G α n b k t))
    (hfin : liminf (rootRate (tupleOrbitSeq G α)) atTop ≠ ⊤) :
    (t:ℝ)/(n.factorial:ℝ) ≤ markerEntropy n *
      ((liminf (rootRate (tupleOrbitSeq G α)) atTop).toNNReal : ℝ)^(n+1) := by
  apply tuple_patch_bound_of_shuffle oligo (by positivity) hn b _ hfin
  intro k hk
  let : Finite (TupleOrbits G α (b+(k+1)+k*n)) := oligo _
  have hpos : (0:ℝ) < (n.factorial:ℝ)^k := pow_pos (by exact_mod_cast Nat.factorial_pos n) k
  rw [shuffle_size_eq,div_pow,← mul_div_assoc,div_le_iff₀ hpos]
  exact_mod_cast tuple_shuffle_count (frames k hk).some

end KiwiLean.R418
```

## `KiwiLean/R418/OwnPersistentPatch.lean`

```lean
import KiwiLean.R418.OrderWitness
import KiwiLean.R418.PersistentComponent
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Order.Fin.Basic

/-! An actual non-totally-indiscernible sequence belongs to its own
persistent patch, including after deleting the named index. In the
quotient, a transversal indiscernible sequence therefore must be freely
reorderable. No BL singleton-cut theorem is needed for either fact. -/
namespace KiwiLean.R418
open Finset
variable {ι α : Type*} [LinearOrder ι] {G : Subgroup (Equiv.Perm α)}

private def pinnedWord {w : ℕ} (a b : Fin w ↪o ι) (t : ι) (lo : ∀ j, a j<t) (hi : ∀ j, t<b j)
    (u : Fin w) : Fin w ↪o ι := by
  let f (z : Fin w) := if z<u then a z else if z=u then t else b z
  have strict : StrictMono f := by
    intro i j hij
    by_cases h : i<u
    · by_cases s : j<u
      · simpa only [f,ite_eq_left h,ite_eq_left s] using a.strictMono hij
      · by_cases s' : j=u
        · simpa only [f,ite_eq_left h,ite_eq_right s,ite_eq_left s'] using lo i
        · simpa only [f,ite_eq_left h,ite_eq_right s,ite_eq_right s'] using (lo i).trans (hi j)
    · have h' : ¬ j<u := by omega
      have j' : j≠u := by omega
      by_cases i' : i=u
      · simpa only [f,ite_eq_right h,ite_eq_left i',ite_eq_right h',ite_eq_right j'] using hi j
      · simpa only [f,ite_eq_right h,ite_eq_right i',ite_eq_right h',ite_eq_right j'] using b.strictMono hij
  exact OrderEmbedding.ofStrictMono f strict

private theorem swap_skip {n : ℕ} (u j : Fin n) :
    Equiv.swap u.castSucc u.succ (u.succ.succAbove j) = u.castSucc.succAbove j := by
  rcases lt_trichotomy j u with h|h|h
  · rw [Fin.succAbove_succ_of_le _ _ h.le,Fin.succAbove_castSucc_of_lt _ _ h]
    apply Equiv.swap_apply_of_ne_of_ne <;> intro e <;>
      have t := congrArg Fin.val e <;> simp only [Fin.val_castSucc,Fin.val_succ] at t <;> omega
  · subst j; simp
  · rw [Fin.succAbove_succ_of_lt _ _ h,Fin.succAbove_castSucc_of_le _ _ h.le]
    apply Equiv.swap_apply_of_ne_of_ne <;> intro e <;>
      have t := congrArg Fin.val e <;> simp only [Fin.val_castSucc,Fin.val_succ] at t <;> omega

/-- The non-totality witness is taken on one finite subtuple of any
arity; no binary order relation is assumed. -/
def NotAnIndiscernibleSet (G : Subgroup (Equiv.Perm α)) (I : ι → α) : Prop :=
  ∃ (n : ℕ) (w : Fin n ↪o ι), ∃ σ : Equiv.Perm (Fin n), ¬MatchOrbit G ∅ (I∘w) ((I∘w)∘σ)

theorem sequence_in_own_persistent_patch [NoMinOrder ι] [NoMaxOrder ι] (I : ι → α)
    (ind : OrbitIndiscernibleOn G I Set.univ ∅) (nonTotal : NotAnIndiscernibleSet G I) (t : ι) :
    I t ∈ PersistentPatch G I := by
  classical
  obtain ⟨N,w,s,hs⟩ := nonTotal
  obtain ⟨n,u,test⟩ := robust_order_witness I Set.univ ∅ ind ⟨N,w,fun _ => Set.mem_univ _,s,hs⟩
  intro E good
  have hilo := (Set.Iio_infinite t).sdiff E.finite_toSet
  have hihi := (Set.Ioi_infinite t).sdiff E.finite_toSet
  obtain ⟨A,hA,hca⟩ := hilo.exists_subset_card_eq (n+1)
  obtain ⟨B,hB,hcb⟩ := hihi.exists_subset_card_eq (n+1)
  let a := A.orderEmbOfFin hca
  let b := B.orderEmbOfFin hcb
  have lo (j) : a j<t := (hA (A.orderEmbOfFin_mem hca j)).1
  have hi (j) : t<b j := (hB (B.orderEmbOfFin_mem hcb j)).1
  have hA' (j) : a j ∉ E := (hA (A.orderEmbOfFin_mem hca j)).2
  have hB' (j) : b j ∉ E := (hB (B.orderEmbOfFin_mem hcb j)).2
  let P := pinnedWord a b t lo hi
  have pval (v j : Fin (n+1)) : P v j = if j<v then a j else if j=v then t else b j := rfl
  have pin (v : Fin (n+1)) : P v v=t := by simp [pval]
  have afterDelete (v : Fin (n+1)) (j : Fin n) : P v (v.succAbove j) ∉ E := by
    rw [pval]
    by_cases h : v.succAbove j<v
    · simpa only [ite_eq_left h] using hA' (v.succAbove j)
    · simpa only [ite_eq_right h,ite_eq_right (v.succAbove_ne j)] using hB' (v.succAbove j)
  obtain ⟨g,hg,hfix,hmatch⟩ := good n (u.succ.succAboveOrderEmb.trans (P u.succ))
    (u.castSucc.succAboveOrderEmb.trans (P u.castSucc)) (afterDelete u.succ) (afterDelete u.castSucc)
  apply test (P u.succ) (P u.castSucc) (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _)
  refine ⟨g,hg,by simp,?_⟩
  intro j
  change g (I (P u.succ j)) = I (P u.castSucc (Equiv.swap u.castSucc u.succ j))
  by_cases same : j=u.succ
  · subst j; rw [pin,Equiv.swap_apply_right,pin]
    exact hfix _ (mem_singleton_self _)
  · obtain ⟨z,rfl⟩ := Fin.exists_succAbove_eq same
    rw [swap_skip]
    exact hmatch z

/-- The actual component partition, using all non-totally-indiscernible
sequences of the specified index order. Take ι=ℚ for the manuscript. -/
def genuineSequencePatches (G : Subgroup (Equiv.Perm α)) (ι : Type*) [LinearOrder ι] : Set (Set α) :=
  SeqPatches G {I : ι ↪ α | OrbitIndiscernibleOn G I Set.univ ∅ ∧ NotAnIndiscernibleSet G I}

theorem freely_reorders_component_transversal [Nonempty ι] [NoMinOrder ι] [NoMaxOrder ι]
    (I : ι ↪ α) (ind : OrbitIndiscernibleOn G I Set.univ ∅)
    (transversal : ∀ i j, i ≠ j → ¬Relation.ReflTransGen (CommonPatch (genuineSequencePatches G ι)) (I i) (I j))
    (n : ℕ) (w : Fin n ↪o ι) (σ : Equiv.Perm (Fin n)) : MatchOrbit G ∅ (I∘w) ((I∘w)∘σ) := by
  by_contra fail
  have nonTotal : NotAnIndiscernibleSet G I := ⟨n,w,σ,fail⟩
  have actual : PersistentPatch G (I:ι→α) ∈ genuineSequencePatches G ι := ⟨I,⟨ind,nonTotal⟩,rfl⟩
  let x := Classical.choice (inferInstance : Nonempty ι)
  obtain ⟨y,hy⟩ := exists_lt x
  apply transversal y x hy.ne
  exact Relation.ReflTransGen.single ⟨_,actual,sequence_in_own_persistent_patch I ind nonTotal y,
    sequence_in_own_persistent_patch I ind nonTotal x⟩

#print axioms sequence_in_own_persistent_patch
#print axioms freely_reorders_component_transversal
end KiwiLean.R418
```

## `KiwiLean/R418/OrderWitness.lean`

```lean
import KiwiLean.R418.ExteriorRamsey
import Mathlib.GroupTheory.Perm.Sign

/-! R418 §3, the order test in the actual permutation action. Non-total
indiscernibility gives an *adjacent* interchange forbidden on every
pair of increasing lists, with the same witness arity and positions. -/
namespace KiwiLean.R418

variable {α ι β γ : Type*} [LinearOrder ι] {G : Subgroup (Equiv.Perm α)}

lemma MatchOrbit.precomp {D : Finset α} {x y : γ → α} (h : MatchOrbit G D x y) (f : β → γ) :
    MatchOrbit G D (x ∘ f) (y ∘ f) := by
  obtain ⟨g,hg,hD,hm⟩ := h
  exact ⟨g,hg,hD,fun j => hm (f j)⟩

/-- The permutations of positions on a single tuple that one can actually
realize by an element of the indicated pointwise stabilizer. -/
def realizedPermutations (G : Subgroup (Equiv.Perm α)) (D : Finset α) (x : γ → α) :
    Submonoid (Equiv.Perm γ) where
  carrier := {σ | MatchOrbit G D x (x ∘ σ)}
  one_mem' := MatchOrbit.refl G D x
  mul_mem' {_σ τ} hσ hτ := hτ.trans (hσ.precomp (τ : γ → γ))

/-- If one finite in-sequence list cannot be freely reordered, there are
fixed adjacent ranks which *no* two increasing lists can be matched
across with those two ranks reversed, at this same arity. -/
theorem robust_order_witness (I : ι → α) (J : Set ι) (D : Finset α)
    (ind : OrbitIndiscernibleOn G I J D)
    (ntot : ∃ (n : ℕ) (w : Fin n ↪o ι), (∀ j, w j ∈ J) ∧
      ∃ σ : Equiv.Perm (Fin n), ¬ MatchOrbit G D (I ∘ w) ((I ∘ w) ∘ σ)) :
    ∃ (n : ℕ) (i : Fin n), ∀ p q : Fin (n+1) ↪o ι, (∀ j, p j ∈ J) → (∀ j, q j ∈ J) →
      ¬MatchOrbit G D (I ∘ p) ((I ∘ q) ∘ Equiv.swap i.castSucc i.succ) := by
  classical
  obtain ⟨n,w,hw,σ,hσ⟩ := ntot
  cases n with
  | zero =>
    exfalso; apply hσ
    exact ⟨1,G.one_mem,by simp,fun j => Fin.elim0 j⟩
  | succ n =>
    let P := realizedPermutations G D (I ∘ w)
    have missing : ∃ i : Fin n, Equiv.swap i.castSucc i.succ ∉ P := by
      by_contra! h
      have hs : Submonoid.closure (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) ≤ P :=
        Submonoid.closure_le.mpr (fun z hz => by obtain ⟨i,rfl⟩ := hz; exact h i)
      rw [Equiv.Perm.mclosure_swap_castSucc_succ] at hs
      exact hσ (hs (show σ ∈ (⊤ : Submonoid (Equiv.Perm (Fin (n+1)))) from trivial))
    obtain ⟨i,hi⟩ := missing
    refine ⟨n,i,?_⟩
    intro p q hp hq hbad
    exact hi ((ind _ w p hw hp).trans (hbad.trans ((ind _ q w hq hw).precomp _)))

end KiwiLean.R418
```

## `KiwiLean/R418/ComponentAction.lean`

```lean
import KiwiLean.R418.OwnPersistentPatch
import KiwiLean.R418.ActualOrbitExtension

/-! The quotient in §6 is literal: vertices are identified iff linked
by a finite chain of genuine persistent patches, and every ambient
automorphism induces an actual permutation of these components. -/
namespace KiwiLean.R418
variable {α ι : Type*} [LinearOrder ι] {G : Subgroup (Equiv.Perm α)}

/-- Finite chains, including the empty chain at an isolated vertex. -/
def patchComponentSetoid (P : Set (Set α)) : Setoid α where
  r := Relation.ReflTransGen (CommonPatch P)
  iseqv := by
    refine ⟨fun _ => .refl,?_,fun h k => h.trans k⟩
    intro x y h
    induction h with
    | refl => exact .refl
    | tail _ e ih => obtain ⟨T,ht,hx,hy⟩ := e; exact ih.head ⟨T,ht,hy,hx⟩

abbrev GenuineComponents (G : Subgroup (Equiv.Perm α)) (ι : Type*) [LinearOrder ι] :=
  Quotient (patchComponentSetoid (genuineSequencePatches G ι))

def componentOf (G : Subgroup (Equiv.Perm α)) (ι : Type*) [LinearOrder ι] (x : α) : GenuineComponents G ι := Quotient.mk _ x

theorem componentOf_eq_iff (G : Subgroup (Equiv.Perm α)) (ι : Type*) [LinearOrder ι] (x y : α) :
    componentOf G ι x=componentOf G ι y ↔ Relation.ReflTransGen (CommonPatch (genuineSequencePatches G ι)) x y := Quotient.eq

private theorem genuine_patches_image {T : Set α} (h : T∈genuineSequencePatches G ι) (g : G) :
    g.val '' T ∈ genuineSequencePatches G ι := by
  obtain ⟨I,⟨ind,nt⟩,rfl⟩ := h
  have move {n : ℕ} (v : Fin n → α) : MatchOrbit G ∅ v (g.val ∘ v) := ⟨g.val,g.property,by simp,fun _=>rfl⟩
  refine ⟨I.trans g.val.toEmbedding,⟨?_,?_⟩,(persistent_image I g.val g.property).symm⟩
  · intro n p q hp hq
    exact (move (I ∘ p)).symm.trans ((ind n p q hp hq).trans (move (I ∘ q)))
  · obtain ⟨n,w,σ,bad⟩ := nt
    exact ⟨n,w,σ,fun good => bad ((move (I ∘ w)).trans (good.trans (move ((I ∘ w) ∘ σ)).symm))⟩

private theorem genuine_reach_image (g : G) {x y : α}
    (h : Relation.ReflTransGen (CommonPatch (genuineSequencePatches G ι)) x y) :
    Relation.ReflTransGen (CommonPatch (genuineSequencePatches G ι)) (g.val x) (g.val y) := by
  induction h with
  | refl => exact .refl
  | tail _ e ih =>
    obtain ⟨T,ht,hx,hy⟩ := e
    exact ih.tail ⟨g.val '' T,genuine_patches_image ht g,⟨_,hx,rfl⟩,⟨_,hy,rfl⟩⟩

def componentPermutation (G : Subgroup (Equiv.Perm α)) (ι : Type*) [LinearOrder ι] (g : G) :
    Equiv.Perm (GenuineComponents G ι) where
  toFun := Quotient.map g.val (fun _ _ h => genuine_reach_image g h)
  invFun := Quotient.map g.val.symm (fun _ _ h => genuine_reach_image g⁻¹ h)
  left_inv := fun q => Quotient.inductionOn q (fun x => congrArg (componentOf G ι) (g.val.symm_apply_apply x))
  right_inv := fun q => Quotient.inductionOn q (fun x => congrArg (componentOf G ι) (g.val.apply_symm_apply x))

@[simp] theorem componentPermutation_mk (g : G) (x : α) :
    componentPermutation G ι g (componentOf G ι x)=componentOf G ι (g.val x) := rfl

def componentAction (G : Subgroup (Equiv.Perm α)) (ι : Type*) [LinearOrder ι] : G →* Equiv.Perm (GenuineComponents G ι) where
  toFun := componentPermutation G ι
  map_one' := Equiv.ext (fun q => Quotient.inductionOn q (fun _=>rfl))
  map_mul' := fun _ _ => Equiv.ext (fun q => Quotient.inductionOn q (fun _=>rfl))

/-- Using *any* supergroup of the image covers its permutation-group
topological closure. Section choices need not be equivariant. -/
theorem component_tuple_orbits_embed (G : Subgroup (Equiv.Perm α)) (ι : Type*) [LinearOrder ι]
    (Q : Subgroup (Equiv.Perm (GenuineComponents G ι))) (contains : (componentAction G ι).range≤Q) (n : ℕ) :
    Nonempty (TupleOrbits Q (GenuineComponents G ι) n ↪ TupleOrbits G α n) := by
  classical
  let sel : GenuineComponents G ι ↪ α := ⟨Quotient.out,fun x y h => x.out_eq.symm.trans ((congrArg (componentOf G ι) h).trans y.out_eq)⟩
  let key (o : TupleOrbits Q (GenuineComponents G ι) n) : TupleOrbits G α n := Quotient.mk _ (o.out.trans sel)
  refine ⟨⟨key,?_⟩⟩
  intro x y eq
  have same : Quotient.mk (MulAction.orbitRel G (Fin n ↪ α)) (x.out.trans sel) = Quotient.mk _ (y.out.trans sel) := eq
  obtain ⟨g,hg⟩ := Quotient.exact same
  let h : Q := ⟨componentPermutation G ι g,contains ⟨g,rfl⟩⟩
  have he : h • y.out=x.out := by
    ext j
    have H := congrArg (componentOf G ι) (DFunLike.congr_fun hg j)
    calc h.val (y.out j) = componentPermutation G ι g (componentOf G ι (y.out j).out) := congrArg h.val (y.out j).out_eq.symm
         _ = componentOf G ι (sel (x.out j)) := H
         _ = x.out j := (x.out j).out_eq
  calc x = Quotient.mk _ x.out := x.out_eq.symm
       _ = Quotient.mk _ y.out := Quotient.sound ⟨h,he⟩
       _ = y := y.out_eq

theorem component_orbit_count_le (G : Subgroup (Equiv.Perm α)) (ι : Type*) [LinearOrder ι]
    (Q : Subgroup (Equiv.Perm (GenuineComponents G ι))) (contains : (componentAction G ι).range≤Q) (n : ℕ)
    [Finite (TupleOrbits G α n)] : Nat.card (TupleOrbits Q (GenuineComponents G ι) n)≤Nat.card (TupleOrbits G α n) :=
  Nat.card_le_card_of_injective _ (component_tuple_orbits_embed G ι Q contains n).some.injective

#print axioms componentAction
#print axioms component_orbit_count_le
end KiwiLean.R418
```

## `KiwiLean/R418/ContactThinning.lean`

```lean
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Card
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Push

/-! R418 §5, combinatorial heart of Lemma 2. Uniformly many exceptions
can be designated by each row; thin to an actual *infinite* set of rows
on which no inter-row designation in either direction survives. This proof
uses a bounded-degree induction and does not invoke an infinite-Ramsey axiom. -/
namespace KiwiLean.R418

open Finset

/-- Infinite thinning when each individual row has finite incoming and
outgoing designations. Incoming counts need not be uniformly bounded. -/
private theorem locally_finite_thinning (T : Set ℕ) (hT : T.Infinite) (bad : ℕ → Finset ℕ)
    (fin : ∀ a ∈ T, {x | x ∈ T ∧ a ∈ bad x}.Finite) :
    ∃ U ⊆ T, U.Infinite ∧ ∀ x ∈ U, ∀ y ∈ U, x ≠ y → y ∉ bad x := by
  classical
  have jump (m : ℕ) : ∃ t ∈ T, m < t ∧ ∀ i ≤ m, i ∈ T → t ∉ bad i ∧ i ∉ bad t := by
    let ban (i : ℕ) := if hi : i ∈ T then bad i ∪ (fin i hi).toFinset else ∅
    let Z := range (m+1) ∪ (range (m+1)).biUnion ban
    obtain ⟨t,ht,hoff⟩ := (hT.sdiff Z.finite_toSet).nonempty
    have hz : t ∉ Z := hoff
    have high : m < t := by
      by_contra! h; exact hz (mem_union_left _ (mem_range.mpr (by omega)))
    refine ⟨t,ht,high,?_⟩
    intro i hi hin
    have away : t ∉ ban i := fun H => hz (mem_union_right _ (mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),H⟩))
    rw [show ban i = bad i ∪ (fin i hin).toFinset from dite_eq_left hin] at away
    exact ⟨fun h => away (mem_union_left _ h), fun h => away (mem_union_right _
      ((fin i hin).mem_toFinset.mpr ⟨ht,h⟩))⟩
  choose f hf hgt havoid using jump
  obtain ⟨x,hx⟩ := hT.nonempty
  let a : ℕ → ℕ := fun n => f^[n] x
  have step (i : ℕ) : a (i+1) = f (a i) := Function.iterate_succ_apply' f i x
  have mono : StrictMono a := strictMono_nat_of_lt_succ (fun i => (step i) ▸ hgt (a i))
  have inside (i : ℕ) : a i ∈ T := by cases i with
    | zero => exact hx
    | succ i => rw [step]; exact hf _
  have apart {i j : ℕ} (h : i < j) : a j ∉ bad (a i) ∧ a i ∉ bad (a j) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    rw [step]
    exact havoid (a j) (a i) (mono.monotone (by omega)) (inside i)
  refine ⟨Set.range a,fun _ ⟨i,hi⟩ => hi ▸ inside i, Set.infinite_range_of_injective mono.injective,?_⟩
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ h
  rcases Nat.lt_or_gt_of_ne (fun he : i = j => h (congrArg a he)) with H | H
  · exact (apart H).1
  · exact (apart H).2

/-- Infinite free subset for any uniform finite outdegree. If one row
receives infinitely many designations, restrict to those senders and drop
that shared exception, reducing the bound by one; otherwise greedy thinning
applies. This proves the infinite selection used between the two patches. -/
theorem bounded_designation_thinning (K : ℕ) (T : Set ℕ) (hT : T.Infinite)
    (bad : ℕ → Finset ℕ) (deg : ∀ x ∈ T, (bad x).card ≤ K) :
    ∃ U ⊆ T, U.Infinite ∧ ∀ x ∈ U, ∀ y ∈ U, x ≠ y → y ∉ bad x := by
  classical
  induction K generalizing T bad with
  | zero =>
    refine ⟨T,Set.Subset.rfl,hT,?_⟩
    intro x hx y _ _; rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero (deg x hx))]; exact notMem_empty _
  | succ k ih =>
    by_cases finiteIn : ∀ a ∈ T, {x | x ∈ T ∧ a ∈ bad x}.Finite
    · exact locally_finite_thinning T hT bad finiteIn
    push Not at finiteIn
    obtain ⟨a,_,ha⟩ := finiteIn
    let S := {x | x ∈ T ∧ a ∈ bad x} \ {a}
    have hs : S.Infinite := ha.sdiff (Set.finite_singleton a)
    have low (x : ℕ) (hx : x ∈ S) : ((bad x).erase a).card ≤ k := by
      have H := deg x hx.1.1
      rw [card_erase_of_mem hx.1.2]
      omega
    obtain ⟨U,hu,hU,hfree⟩ := ih S hs (fun x => (bad x).erase a) low
    refine ⟨U,fun x hx => (hu hx).1.1,hU,?_⟩
    intro x hx y hy hxy hbad
    exact hfree x hx y hy hxy (mem_erase.mpr ⟨(hu hy).2,hbad⟩)

end KiwiLean.R418
```
