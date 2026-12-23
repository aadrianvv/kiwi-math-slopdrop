import KiwiLean.R404.Dec23GPSQuadColoredState
import Mathlib.Topology.LocallyFinite

/-! Any actual locally finite closed tiling yields a continuous encoding
of infinite microscopic Boolean site configurations. Every compact-quad
event depends on finitely many exact tiles. The two open/closed state
observations are precisely those used by R404's weak-state interface. -/
noncomputable section
open Real Set TopologicalSpace Topology
open scoped Topology
namespace KiwiLean.R404.GPSQuad
variable {X ι : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]

def tiles (T : ι → Set X) (w : ι → Bool) : Set X := ⋃ i ∈ {x | w x = true}, T i

structure LocalTiles (T : ι → Set X) : Prop where
  closed : ∀ i, IsClosed (T i)
  finite : ∀ K : Set X, IsCompact K → {i | (K ∩ T i).Nonempty}.Finite

omit [T2Space X] in
theorem LocalTiles.locallyFinite {T : ι → Set X} (h : LocalTiles T) : LocallyFinite T := by
  intro x
  obtain ⟨K,hK,nK⟩ := exists_compact_mem_nhds x
  exact ⟨K,nK,by simpa only [inter_comm] using h.finite K hK⟩

omit [T2Space X] in
theorem LocalTiles.closed_tiles {T : ι → Set X} (h : LocalTiles T) (w : ι → Bool) : IsClosed (tiles T w) := by
  have un : tiles T w = ⋃ i : {i // w i = true}, T i.val := by ext x; simp [tiles]
  rw [un]
  exact (h.locallyFinite.comp_injective (g:=fun i : {i // w i = true} => i.val) Subtype.val_injective).isClosed_iUnion (fun i => h.closed i.val)

def tileState {T : ι → Set X} (h : LocalTiles T) (w : ι → Bool) : CanonicalState X :=
  coloredState (h.closed_tiles w)

omit [T2Space X] [LocallyCompactSpace X] in
theorem tile_reads {T : ι → Set X} (q : Quad X) {u v : ι → Bool}
    (eq : EqOn u v {i | (rectangle q ∩ T i).Nonempty}) :
    crossed (tiles T u) q ↔ crossed (tiles T v) q := by
  have H (a b : ι → Bool) (agree : EqOn a b {i | (rectangle q ∩ T i).Nonempty})
      (c : crossed (tiles T a) q) : crossed (tiles T b) q := by
    obtain ⟨K,hK,con,sub,first,last⟩ := c
    refine ⟨K,hK,con,?_,first,last⟩
    intro x hx
    obtain ⟨rect,col⟩ := sub hx
    obtain ⟨i,openI,xt⟩ := mem_iUnion₂.mp col
    exact ⟨rect,mem_iUnion₂.mpr ⟨i,(agree ⟨x,rect,xt⟩).symm.trans openI,xt⟩⟩
  exact ⟨H u v eq,H v u eq.symm⟩

private theorem finite_read_open {S : Set ι} (hS : S.Finite) {E : Set (ι → Bool)}
    (read : ∀ a b, EqOn a b S → (a ∈ E ↔ b ∈ E)) : IsOpen E := by
  let : Finite S := hS.to_subtype
  rw [isOpen_iff_forall_mem_open]
  intro a ha
  let N := ⋂ z : S, (fun b : ι → Bool => b z.val) ⁻¹' ({a z.val} : Set Bool)
  have openN : IsOpen N := isOpen_iInter_of_finite fun z => (isOpen_discrete _).preimage (continuous_apply z.val)
  refine ⟨N,?_,openN,mem_iInter.mpr (fun _ => rfl)⟩
  intro b hb
  exact (read b a (fun z hz => mem_iInter.mp hb (⟨z,hz⟩ : S))).mpr ha

theorem continuous_tileState {T : ι → Set X} (h : LocalTiles T) : Continuous (tileState h) := by
  apply continuous_generateFrom_iff.mpr
  rintro U (⟨q,rfl⟩|⟨O,_,rfl⟩)
  · apply finite_read_open (h.finite (rectangle q) (coe_rectK q ▸ (rectK q).isCompact))
    exact fun a b eq => not_congr (tile_reads q eq)
  · rw [isOpen_iff_forall_mem_open]
    rintro a ⟨q,hq,c⟩
    have H : IsOpen {b : ι → Bool | crossed (tiles T b) q} :=
      finite_read_open (h.finite (rectangle q) (coe_rectK q ▸ (rectK q).isCompact)) (fun _ _ => tile_reads q)
    exact ⟨_,fun b hb => ⟨q,hq,hb⟩,H,c⟩

omit [T2Space X] [LocallyCompactSpace X] in
theorem fixed_crossing_closed (q : Quad X) : IsClosed {k : CanonicalState X | q ∈ k.crossed} := by
  simpa only [GPSHereditary.miss,Set.compl_ofPred,not_not] using (GPSHereditary.isOpen_miss (r:=Robust) q).isClosed_compl

omit [T2Space X] [LocallyCompactSpace X] in
theorem open_end_hits {A B : Set X} (hA : IsOpen A) (hB : IsOpen B) :
    IsOpen {k : CanonicalState X | ∃ q ∈ k.crossed, side q false ⊆ A ∧ side q true ⊆ B} := by
  let O := {q : Quad X | side q false ⊆ A ∧ side q true ⊆ B}
  have o : IsOpen O := by
    have H := ((Compacts.isOpen_subsets_of_isOpen hA).preimage (continuous_sideK false)).inter
      ((Compacts.isOpen_subsets_of_isOpen hB).preimage (continuous_sideK true))
    change IsOpen ({q : Quad X | side q false ⊆ A} ∩ {q | side q true ⊆ B})
    simpa only [Set.preimage_ofPred_eq,coe_sideK] using H
  convert GPSHereditary.isOpen_hit (r:=Robust) o using 1
  ext k
  exact exists_congr fun q => and_comm

#print axioms continuous_tileState
#print axioms fixed_crossing_closed
#print axioms open_end_hits
end KiwiLean.R404.GPSQuad
