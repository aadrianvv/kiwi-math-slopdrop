import KiwiLean.R404.Dec24FullEmbeddedColoredState
import KiwiLean.R404.Dec24ActualEmbeddedRestrictions
import KiwiLean.R404.Dec23GPSQuadTiling
/-! Full arbitrary embedded-quad and native global-chart records are
continuous, simultaneous measurements of exactly the same microscopic
tiling. A configuration need not be sampled independently of another
configuration considered at a different near-critical parameter. -/
noncomputable section
namespace KiwiLean.R404.GPSQuad
open Set TopologicalSpace Topology
variable {X ι : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
abbrev FullState (X : Type*) [TopologicalSpace X] := GPSHereditary.State (@strictEmbeddedOrder X _)
def fullTileState {T : ι → Set X} (h : LocalTiles T) (w : ι → Bool) : FullState X :=
  fullColoredState (h.closed_tiles w)

omit [T2Space X] [LocallyCompactSpace X] in
theorem embedded_tile_reads {T : ι → Set X} (F : EmbeddedTest X) {u v : ι → Bool}
    (eq : EqOn u v {i | (range F.val ∩ T i).Nonempty}) :
    embeddedCrossed (tiles T u) F ↔ embeddedCrossed (tiles T v) F := by
  have H (a b : ι → Bool) (agree : EqOn a b {i | (range F.val ∩ T i).Nonempty})
      (c : embeddedCrossed (tiles T a) F) : embeddedCrossed (tiles T b) F := by
    obtain ⟨K,hK,con,sub,first,last⟩ := c
    refine ⟨K,hK,con,?_,first,last⟩
    intro x hx
    obtain ⟨rect,col⟩ := sub hx
    obtain ⟨i,openI,xt⟩ := mem_iUnion₂.mp col
    exact ⟨rect,mem_iUnion₂.mpr ⟨i,(agree ⟨x,rect,xt⟩).symm.trans openI,xt⟩⟩
  exact ⟨H u v eq,H v u eq.symm⟩

private theorem finite_observation_open {S : Set ι} (hS : S.Finite) {E : Set (ι → Bool)}
    (read : ∀ a b, EqOn a b S → (a ∈ E ↔ b ∈ E)) : IsOpen E := by
  let : Finite S := hS.to_subtype
  rw [isOpen_iff_forall_mem_open]
  intro a ha
  let N := ⋂ z : S, (fun b : ι → Bool => b z.val) ⁻¹' ({a z.val} : Set Bool)
  have openN : IsOpen N := isOpen_iInter_of_finite fun z => (isOpen_discrete _).preimage (continuous_apply z.val)
  refine ⟨N,?_,openN,mem_iInter.mpr (fun _ => rfl)⟩
  intro b hb
  exact (read b a (fun z hz => mem_iInter.mp hb (⟨z,hz⟩ : S))).mpr ha

theorem continuous_fullTileState {T : ι → Set X} (h : LocalTiles T) : Continuous (fullTileState h) := by
  apply continuous_generateFrom_iff.mpr
  rintro U (⟨F,rfl⟩|⟨O,_,rfl⟩)
  · apply finite_observation_open (h.finite (range F.val) (isCompact_range F.val.continuous))
    exact fun a b eq => not_congr (embedded_tile_reads F eq)
  · rw [isOpen_iff_forall_mem_open]
    rintro a ⟨F,hF,c⟩
    have H : IsOpen {b : ι → Bool | embeddedCrossed (tiles T b) F} :=
      finite_observation_open (h.finite (range F.val) (isCompact_range F.val.continuous))
        (fun _ _ => embedded_tile_reads F)
    exact ⟨_,fun b hb => ⟨F,hF,hb⟩,H,c⟩

theorem full_native_synchronized {T : ι → Set X} (h : LocalTiles T) (w : ι → Bool) :
    (fullTileState h w,tileState h w) ∈ embeddedPhysicalRecords (@strictEmbeddedOrder X _) :=
  ⟨tiles T w,fun _=>Iff.rfl,fun _=>Iff.rfl⟩
#print axioms continuous_fullTileState
#print axioms full_native_synchronized
end KiwiLean.R404.GPSQuad
