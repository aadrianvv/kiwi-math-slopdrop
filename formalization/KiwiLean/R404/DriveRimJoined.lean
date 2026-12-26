import KiwiLean.R404.DriveRimResult

/-! A finite family of probes whose union stays connected as progressively
smaller western arcs are included. Replacing the probe at a given
level by all its predecessors preserves the union of contact events. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open Metric QuadLimit Boundary
namespace Rhombus
open Square

namespace ArcRead

open GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Seam
open GPSPlane.Cutoff.Moment.Banks GPSPlane.Cutoff.Moment.Banks.Exact RimRead

variable {k n : ℕ} {a b : ℤ} {P : Rect}

open KiwiLean.R404.GPSRoom.Signals
open KiwiLean.R398 (flipColors measurable_flipColors criticalLaw_map_flip)
namespace Joined

variable {ι : Type} [Fintype ι] {L : ι → ℤ} {T : ι → Rect}

abbrev Prior (L : ι → ℤ) (i : ι) := {j // L j ≤ L i}

def Connected (L : ι → ℤ) (T : ι → Rect) :=
  ∀ i, JoinedPorts (fun j : Prior L i => T j.val)

theorem grow {a d : ℤ} (k n : ℕ) (b : ℤ) (P : Rect) (le : a ≤ d) :
    event (board k) P (side k d b) true n ⊆ event (board k) P (side k a b) true n := by
  intro ω h
  obtain ⟨u,hu,v,hv,w⟩ := h
  exact ⟨u,hu,v,⟨hv.1,hv.2.1,(mul_le_mul_of_nonneg_right le
    (Int.natCast_nonneg n)).trans hv.2.2.1,hv.2.2.2⟩,w⟩

omit [Fintype ι] in
theorem reindex {α : Type} (P : ι → Rect) (e : α ≃ ι) (joined : JoinedPorts P) :
    JoinedPorts (fun i => P (e i)) := by
  intro i j
  have move : Relation.ReflTransGen
      (fun r s => ((P (e r)).sites ∩ (P (e s)).sites).Nonempty)
      (e.symm (e i)) (e.symm (e j)) :=
    Relation.ReflTransGen.lift e.symm (fun u v h => by simpa only [Function.onFun,e.apply_symm_apply] using h)
      _ _ (joined (e i) (e j))
  simpa only [e.symm_apply_apply] using move

theorem grouped [Nonempty ι] (span : ∀ i, Wide 2 k (L i) b)
    (pin : ∀ i, InteriorPort k (T i)) (conn : Connected L T) :
    ∃ (x : Site) (R : ι → Request k b x), ∀ n,
      (⋃ i, (R i).check n) = ⋃ i, event (board k) (T i) (side k (L i) b) true n := by
  obtain ⟨i,_,low⟩ := Finset.exists_min_image Finset.univ L Finset.univ_nonempty
  let x : Site := ((T i).xlo,(T i).ylo)
  have m : x ∈ (T i).sites := ⟨le_rfl,(pin i).active.1,le_rfl,(pin i).active.2⟩
  let e (j) := (Fintype.equivFin (Prior L j)).symm
  let R (j) : Request k b x := ⟨L j,false,Fintype.card (Prior L j),
    fun u => T (e j u).val,span j,fun _ => pin _,
    reindex _ (e j) (conn j),by
      refine ⟨(e j).symm ⟨i,low j (Finset.mem_univ _)⟩,?_⟩
      rw [(e j).apply_symm_apply]
      exact m⟩
  refine ⟨x,R,fun n => Subset.antisymm ?_ ?_⟩
  · intro ω hw
    obtain ⟨j,h⟩ := mem_iUnion.mp hw
    change ω ∈ contacts k (L j) b (fun u => T (e j u).val) n at h
    obtain ⟨u,v⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨_,grow k n b _ (e j u).property v⟩
  intro ω hw
  obtain ⟨j,h⟩ := mem_iUnion.mp hw
  refine mem_iUnion.mpr ⟨j,?_⟩
  change ω ∈ contacts k (L j) b (fun u => T (e j u).val) n
  refine mem_iUnion.mpr ⟨(e j).symm ⟨j,le_rfl⟩,?_⟩
  simpa only [(e j).apply_symm_apply] using h

#print axioms grouped

end Joined

end ArcRead

end Rhombus

end
end KiwiLean.R404.Triangular.Drive
