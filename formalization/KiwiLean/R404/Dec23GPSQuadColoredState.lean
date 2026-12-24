import KiwiLean.R404.Dec23GPSQuadPredecessors
import KiwiLean.R404.Dec23GPSClosedCrossings
import Mathlib.Topology.Compactification.OnePoint.Basic

/-! Compactification retains every literal plane crossing. The added
infinity can never enter a witness because the projected rectangle is
compact and misses infinity. Thus every closed colored region gives an
actual point of the compact metrizable hereditary state, not just
countably many selected crossing bits. -/
noncomputable section
open Real Set TopologicalSpace Topology
namespace KiwiLean.R404.GPSQuad
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

def mappedTest {g : X → Y} (hg : Continuous g) (q : Quad X) : GPSClosedCrossing.Test Y :=
  ((rectK q).map g hg,(sideK q false).map g hg,(sideK q true).map g hg)

theorem mappedTest_continuous {g : X → Y} (hg : Continuous g) : Continuous (mappedTest hg) :=
  (hg.compacts_map.comp continuous_rectK).prodMk ((hg.compacts_map.comp (continuous_sideK false)).prodMk
    (hg.compacts_map.comp (continuous_sideK true)))

theorem crossed_map_iff [T2Space Y] [CompactSpace Y] {g : X → Y} (hg : IsEmbedding g)
    (V : Set Y) (q : Quad X) :
    GPSClosedCrossing.crossed V (mappedTest hg.continuous q) ↔ crossed (g ⁻¹' V) q := by
  unfold GPSClosedCrossing.crossed mappedTest crossed
  simp only [Compacts.coe_map,coe_rectK,coe_sideK]
  constructor
  · rintro ⟨K,kc,kv,kr,⟨a,ak,ax,afx,rfl⟩,b,bk,bx,blx,rfl⟩
    have inran : (K:Set Y) ⊆ range g := kr.trans (Set.image_subset_range _ _)
    have E : g '' (g ⁻¹' (K:Set Y)) = K := image_preimage_eq_of_subset inran
    refine ⟨g ⁻¹' (K:Set Y),hg.isInducing.isCompact_preimage' K.isCompact inran,
      hg.isInducing.isPreconnected_image.mp (by simpa only [E] using kc),?_,⟨ax,ak,afx⟩,bx,bk,blx⟩
    intro x hx
    refine ⟨?_,kv hx⟩
    obtain ⟨y,hy,e⟩ := kr hx
    exact hg.injective e ▸ hy
  · rintro ⟨K,hk,hc,sub,⟨a,ak,as⟩,b,bk,bs⟩
    exact ⟨⟨g '' K,hk.image hg.continuous⟩,hc.image _ hg.continuous.continuousOn,
      (fun _ ⟨x,hx,e⟩ => e ▸ (sub hx).2),
      Set.image_mono (fun x hx => (sub hx).1),
      ⟨g a,mem_image_of_mem _ ak,mem_image_of_mem _ as⟩,
      g b,mem_image_of_mem _ bk,mem_image_of_mem _ bs⟩

theorem closed_crossed_quads [T2Space X] [LocallyCompactSpace X] {V : Set X} (v : IsClosed V) :
    IsClosed {q : Quad X | crossed V q} := by
  let g : X → OnePoint X := (↑)
  have eg : IsEmbedding g := OnePoint.isOpenEmbedding_coe.isEmbedding
  let W := closure (g '' V)
  have eq : g ⁻¹' W = V := (eg.closure_eq_preimage_closure_image V).symm.trans v.closure_eq
  have E : {q : Quad X | crossed V q} = mappedTest eg.continuous ⁻¹' {p | GPSClosedCrossing.crossed W p} := by
    ext q
    exact eq ▸ (crossed_map_iff eg W q).symm
  rw [E]
  exact (GPSClosedCrossing.closed_crossed isClosed_closure).preimage (mappedTest_continuous _)

def coloredState [T2Space X] [LocallyCompactSpace X] {V : Set X} (v : IsClosed V) : CanonicalState X where
  crossed := {q | crossed V q}
  closed := closed_crossed_quads v
  lower := fun h c => Robust.pull_crossing h c

theorem coloredState_exact [T2Space X] [LocallyCompactSpace X] {V : Set X} (v : IsClosed V) (q : Quad X) :
    q ∈ (coloredState v).crossed ↔ crossed V q := Iff.rfl

#print axioms closed_crossed_quads
#print axioms coloredState_exact
end KiwiLean.R404.GPSQuad
