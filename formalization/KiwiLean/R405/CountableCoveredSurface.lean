import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Bases
import Mathlib.Data.Set.Countable
import Mathlib.Tactic

/-! # Connected covers of arbitrary second-countable bases are second countable
The base need not be compact. This matters for uniformizing the universal
cover of the original forward Schwarz-germ surface. Choose a countable open
cover by evenly covered sets. One sheet meets at most countably many sheets
of any fixed color, as those intersections are disjoint open sets in a
separable space. The union of the sheets reachable from a base sheet is
clopen, hence all of the connected total space.

Compare Will (Ziang) Li, RiemannDynamics, Uniformization/CoverCountable.lean
(commit b3fa37cc0f18a23ea66b654ea3f73eb472129010), which proves a compact
genus-surface result. Here we work directly with any topological covering.
-/
namespace KiwiLean.R405
open Set Function Topology TopologicalSpace
noncomputable section

private theorem countable_connected_adjacency {E V:Type*} [TopologicalSpace E] [PreconnectedSpace E]
    (S:V→Set E) (ho:∀v,IsOpen (S v)) (cov:∀x,∃v,x∈S v)
    (cnt:∀v,({w|(S v∩S w).Nonempty}:Set V).Countable)
    (v:V) (nv:(S v).Nonempty) : ∃R:Set V,R.Countable ∧ ∀x,∃w∈R,x∈S w := by
  classical
  let stepNeigh (A:Set V):Set V:=⋃i∈A,{j|(S i∩S j).Nonempty}
  let walk : ℕ→Set V:=Nat.rec {v} (fun _ A=>stepNeigh A)
  let R:=⋃n,walk n
  have count (n:ℕ):(walk n).Countable:=by
    induction n with
    | zero=>exact countable_singleton _
    | succ n ih=>exact ih.biUnion (fun i _=>cnt i)
  have extend {i j:V} (hi:i∈R) (hit:(S i∩S j).Nonempty):j∈R:=by
    obtain ⟨n,hn⟩:=mem_iUnion.mp hi
    apply mem_iUnion.mpr
    exact ⟨n+1,mem_iUnion₂.mpr ⟨i,hn,hit⟩⟩
  let O:=⋃i∈R,S i
  have op:IsOpen O:=isOpen_iUnion fun i=>isOpen_iUnion fun _=>ho i
  have ec:Oᶜ=⋃j∈Rᶜ,S j:=by
    ext x; constructor
    · intro hx
      obtain ⟨j,hj⟩:=cov x
      exact mem_iUnion₂.mpr ⟨j,fun hjR=>hx (mem_iUnion₂.mpr ⟨j,hjR,hj⟩),hj⟩
    · intro hx hxO
      obtain ⟨j,hj,hxj⟩:=mem_iUnion₂.mp hx
      obtain ⟨i,hi,hxi⟩:=mem_iUnion₂.mp hxO
      exact hj (extend hi ⟨x,hxi,hxj⟩)
  have cl:IsClosed O:=by
    apply isOpen_compl_iff.mp
    rw [ec]
    exact isOpen_iUnion fun j=>isOpen_iUnion fun _=>ho j
  have ov:O=univ:=IsClopen.eq_univ ⟨cl,op⟩ (nv.mono (by
    intro x hx
    exact mem_iUnion₂.mpr ⟨v,mem_iUnion.mpr ⟨0,mem_singleton _⟩,hx⟩))
  refine ⟨R,countable_iUnion count,?_⟩
  intro x
  have hx:x∈O:=by rw [ov];exact mem_univ x
  obtain ⟨w,hw,hxw⟩:=mem_iUnion₂.mp hx
  exact ⟨w,hw,hxw⟩

theorem countable_colored_sheet_cover {E J:Type*} [TopologicalSpace E] [ConnectedSpace E] [Countable J]
    (I:J→Type*) (S:∀j,I j→Set E) (op:∀j i,IsOpen (S j i))
    (sc:∀j i,SecondCountableTopology (S j i)) (cov:∀x,∃j i,x∈S j i)
    (dis:∀j i k,i≠k → Disjoint (S j i) (S j k)) : SecondCountableTopology E := by
  classical
  let V:=Sigma I
  let A (v:V):Set E:=S v.1 v.2
  have neigh (v:V):({w|(A v∩A w).Nonempty}:Set V).Countable:=by
    let : SecondCountableTopology (A v):=sc v.1 v.2
    let C (j:J):Set (I j):={i | (A v∩S j i).Nonempty}
    have hc (j:J):(C j).Countable:=by
      let F (i:I j):Set (A v):=Subtype.val ⁻¹' S j i
      have hd:(C j).PairwiseDisjoint F := by
        intro i _ k _ h
        exact Set.disjoint_left.mpr fun x hi hk=>Set.disjoint_left.mp (dis j i k h) hi hk
      apply hd.countable_of_isOpen (fun i _=>(op j i).preimage continuous_subtype_val)
      intro i hi
      obtain ⟨x,xt,xi⟩:=hi
      exact ⟨⟨x,xt⟩,xi⟩
    apply (countable_iUnion (fun j=>(hc j).image (Sigma.mk j))).mono
    rintro ⟨j,i⟩ h
    exact mem_iUnion.mpr ⟨j,i,h,rfl⟩
  have covered (x:E):∃v:V,x∈A v:=by
    obtain ⟨j,i,hi⟩:=cov x
    exact ⟨⟨j,i⟩,hi⟩
  let x:E:=Classical.arbitrary E
  obtain ⟨v,hv⟩:=covered x
  obtain ⟨T,ct,all⟩:=countable_connected_adjacency A (fun w=>op w.1 w.2) covered neigh v ⟨x,hv⟩
  let : Countable T:=ct.to_subtype
  let (i:T):SecondCountableTopology (A i.1):=sc i.1.1 i.1.2
  apply secondCountableTopology_of_countable_cover (U:=fun i:T=>A i.1) (fun i=>op i.1.1 i.1.2)
  exact eq_univ_of_forall (fun z=>by
    obtain ⟨w,hw,hz⟩:=all z
    exact mem_iUnion.mpr ⟨⟨w,hw⟩,hz⟩)

/-- An actual (possibly infinitely-sheeted) covering of a second-countable
space, with connected total space. No manifold, metric, group countability
hypothesis, compact source, or compact base is needed. -/
theorem connected_cover_second_countable {E X:Type*} [TopologicalSpace E] [ConnectedSpace E]
    [TopologicalSpace X] [SecondCountableTopology X] (p:E→X) (hp:IsCoveringMap p) :
    SecondCountableTopology E := by
  classical
  let I (x:X):=p ⁻¹' {x}
  let (x:X) : DiscreteTopology (I x):=(hp x).1
  choose U xu op pre H proj using fun x=>(hp x).2
  obtain ⟨J,cJ,all⟩:=TopologicalSpace.countable_cover_nhds (fun x=>(op x).mem_nhds (xu x))
  let : Countable J:=cJ.to_subtype
  let e (x:X) (i:I x) (u:U x):E := ((H x).symm (u,i)).1
  have emb (x:X) (i:I x):Topology.IsOpenEmbedding (e x i):=by
    have pair : Topology.IsOpenEmbedding (fun u:U x=>(u,i)) := by
      refine ⟨isEmbedding_prodMkLeft i,?_⟩
      have r : range (fun u:U x=>(u,i))=univ ×ˢ {i}:=by ext v; simp [Prod.ext_iff, eq_comm]
      rw [r];exact isOpen_univ.prod (isOpen_discrete _)
    exact (pre x).isOpenEmbedding_subtypeVal.comp ((H x).symm.isOpenEmbedding.comp pair)
  apply countable_colored_sheet_cover (fun j:J=>I j.1) (fun j i=>range (e j.1 i))
    (fun j i=>(emb j.1 i).isOpen_range)
    (fun j i=>(emb j.1 i).isEmbedding.toHomeomorph.symm.secondCountableTopology)
  · intro y
    have mem:p y∈⋃ x∈J,U x:=by rw [all];exact mem_univ _
    obtain ⟨x,hx,hy⟩:=mem_iUnion₂.mp mem
    let u:p ⁻¹' U x:=⟨y,hy⟩
    exact ⟨⟨x,hx⟩,((H x) u).2,((H x) u).1,congrArg Subtype.val ((H x).symm_apply_apply u)⟩
  · intro j i k ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨u,rfl⟩ ⟨v,he⟩
    have Q:(H j.1).symm (v,k)=(H j.1).symm (u,i):=Subtype.ext he
    exact ne (congrArg Prod.snd ((H j.1).symm.injective Q)).symm

#print axioms countable_colored_sheet_cover
#print axioms connected_cover_second_countable
end
end KiwiLean.R405
