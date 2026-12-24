import KiwiLean.R404.Dec23GPSQuadParameters
import KiwiLean.R404.Dec23GPSContinuumStrip
import KiwiLean.R404.Dec23GPSHereditaryMetric

/-! A genuinely open sufficient crossing order on arbitrary planar chart
quads; its robust passage theorem uses compact continua, not simple paths.
An easier quad has its marked sides strictly between the two target ends
in its own chart, with extra lateral room on the whole target rectangle. -/
noncomputable section
open Real Set TopologicalSpace Filter
open scoped Topology
namespace KiwiLean.R404.GPSQuad
variable {X : Type*} [TopologicalSpace X]

theorem open_all_moving {Z : Type*} [TopologicalSpace Z] {k : Z → Compacts X} (hk : Continuous k)
    {G : Set (Z×X)} (hg : IsOpen G) : IsOpen {z | ∀ x ∈ k z, (z,x) ∈ G} := by
  rw [isOpen_iff_forall_mem_open]
  intro z hz
  obtain ⟨U,V,ou,ov,zu,vk,sub⟩ := generalized_tube_lemma (isCompact_singleton (x:=z))
    (k z).isCompact hg (show ({z}:Set Z) ×ˢ (k z : Set X) ⊆ G by
      rintro ⟨y,x⟩ ⟨rfl : y=z,hx⟩; exact hz x hx)
  refine ⟨U ∩ k ⁻¹' {L | (L : Set X) ⊆ V},
    fun y hy x hx => sub ⟨hy.1,hy.2 hx⟩,
    ou.inter ((Compacts.isOpen_subsets_of_isOpen ov).preimage hk),
    zu (mem_singleton z),vk⟩

def Robust (q Q : Quad X) : Prop :=
  (∀ x ∈ side Q false, (q.chart x).1 < q.left) ∧
  (∀ x ∈ side Q true, q.right < (q.chart x).1) ∧
  (∀ x ∈ rectangle Q, |(q.chart x).2| < q.halfWidth)

theorem open_robust [LocallyCompactSpace X] : IsOpen {z : Quad X × Quad X | Robust z.1 z.2} := by
  have C : Continuous (fun p : (Quad X × Quad X) × X => p.1.1.chart p.2) :=
    continuous_chart.comp (continuous_fst.fst.prodMk continuous_snd)
  have L := open_all_moving (continuous_sideK false |>.comp (continuous_snd : Continuous (@Prod.snd (Quad X) (Quad X))))
    (isOpen_lt C.fst (continuous_left.comp continuous_fst.fst))
  have R := open_all_moving (continuous_sideK true |>.comp (continuous_snd : Continuous (@Prod.snd (Quad X) (Quad X))))
    (isOpen_lt (continuous_right.comp continuous_fst.fst) C.fst)
  have W := open_all_moving (continuous_rectK.comp (continuous_snd : Continuous (@Prod.snd (Quad X) (Quad X))))
    (isOpen_lt C.snd.abs (continuous_width.comp continuous_fst.fst))
  simpa only [Robust, Function.comp_apply,← SetLike.mem_coe,coe_sideK,coe_rectK,Set.mem_ofPred_eq,Set.ofPred_and] using L.inter (R.inter W)

def crossed (V : Set X) (q : Quad X) : Prop :=
  ∃ K : Set X, IsCompact K ∧ IsPreconnected K ∧ K ⊆ rectangle q ∩ V ∧
    (K ∩ side q false).Nonempty ∧ (K ∩ side q true).Nonempty

theorem Robust.pull_crossing [T2Space X] {q Q : Quad X} (order : Robust q Q) {V : Set X}
    (c : crossed V Q) : crossed V q := by
  obtain ⟨K,compact,conn,sub,⟨a,ha,haQ⟩,b,hb,hbQ⟩ := c
  let : CompactSpace K := isCompact_iff_compactSpace.mp compact
  let : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.mp conn
  let height (x : K) := (q.chart x.val).1
  have cont : Continuous height := (q.chart.continuous.comp continuous_subtype_val).fst
  obtain ⟨H,hk,hcon,hband,⟨l,hl,eql⟩,u,hu,equ⟩ := GPSContinuum.strip_component cont q.left_lt_right
    ⟨⟨a,ha⟩,(order.1 a haQ).le⟩ ⟨⟨b,hb⟩,(order.2.1 b hbQ).le⟩
  have wide (x : K) : |(q.chart x.val).2| ≤ q.halfWidth := (order.2.2 _ (sub x.prop).1).le
  refine ⟨Subtype.val '' H,hk.image continuous_subtype_val,hcon.isPreconnected.image _ continuous_subtype_val.continuousOn,
    ?_,⟨l,mem_image_of_mem _ hl,?_,wide l⟩,u,mem_image_of_mem _ hu,?_,wide u⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨⟨(hband hx).1,(hband hx).2,wide x⟩,(sub x.prop).2⟩
  · exact eql
  · exact equ

#print axioms open_robust
#print axioms Robust.pull_crossing
end KiwiLean.R404.GPSQuad
