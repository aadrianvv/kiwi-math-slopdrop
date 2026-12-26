import KiwiLean.R404.DriveRimJoined

/-! The common start in the angular exploration and the common point
in the enlarged probes are auxiliary. The negative price law only
requires connected unions at every arc threshold. -/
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

theorem price [Nonempty ι] (span : ∀ i, Wide 2 k (L i) b)
    (pin : ∀ i, InteriorPort k (T i)) (conn : Connected L T) :
    ∃ v, Tendsto (fun n => Exact.mass {ω | ∀ i, ω ∈ event (board k) (T i)
      (side k (L i) b) false n}) atTop (𝓝 v) := by
  obtain ⟨x,R,eq⟩ := grouped span pin conn
  let F := Finset.univ.image (fun i => reverseEvent (R i).check)
  have mem : ∀ E ∈ F, reverseEvent E ∈ readings k b x := by
    intro E m
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
    exact ⟨R i,by funext n;simp [reverseEvent]⟩
  obtain ⟨v,hv⟩ := complemented (simultaneous k b x) (fun _ m => reading_measurable m) F mem
  have law : MeasurePreserving flipColors (siteLaw critical) (siteLaw critical) :=
    ⟨measurable_flipColors,criticalLaw_map_flip⟩
  refine ⟨v,hv.congr ?_⟩
  intro n
  have all : common F n = (⋃ i, (R i).check n)ᶜ := by
    ext ω
    simp only [common,F,mem_ofPred_eq,Finset.forall_mem_image,Finset.mem_univ,true_implies,
      reverseEvent,mem_compl_iff,mem_iUnion,not_exists]
  have me : MeasurableSet (common F n) := by
    rw [all]
    exact (MeasurableSet.iUnion fun i => (R i).measured n).compl
  have same : {ω | ∀ i, ω ∈ event (board k) (T i) (side k (L i) b) false n} =
      flipColors ⁻¹' common F n := by
    rw [all,eq]
    ext ω
    simp [event,signed,openPath,flipColors]
  rw [same,Exact.mass,law.measureReal_preimage me.nullMeasurableSet]

omit [Fintype ι] in
theorem Connected.shift (conn : Connected L T) {K : ℕ} (big : 2 < K) (D : Rect) :
    Connected (fun i => L i*K) (fun i => Exact.move D (T i) K 1) := by
  intro i
  have kp : 0 < (K:ℤ) := by omega
  let e : Prior (fun r => L r*K) i ≃ Prior L i :=
    ⟨fun z => ⟨z.val,(mul_le_mul_iff_left₀ kp).mp z.property⟩,
      fun z => ⟨z.val,mul_le_mul_of_nonneg_right z.property kp.le⟩,
      fun _ => rfl,fun _ => rfl⟩
  suffices h : JoinedPorts (fun r : Prior L i => Exact.move D (T r.val) K 1) from
    reindex _ e h
  intro j u
  exact Relation.ReflTransGen.lift id (fun _ _ h => by
    obtain ⟨x,hx,hy⟩ := h
    exact ⟨_,Margin.move_keep hx big D,Margin.move_keep hy big D⟩)
    _ _ (conn i j u)

#print axioms price
#print axioms Connected.shift

end Joined

end ArcRead

end Rhombus

end
end KiwiLean.R404.Triangular.Drive
