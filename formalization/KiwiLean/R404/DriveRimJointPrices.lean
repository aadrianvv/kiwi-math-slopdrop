import KiwiLean.R404.DriveRimJointLaw

/-! Negative segment prices with no interior or common-observer
restriction. At every threshold the probes assigned at least that
much of the west side form a connected network. -/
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

variable (span : ∀ i, Wide 2 k (L i) b)
    (geo : ∀ i, Geometry (board k) (T i) (side k (L i) b)) (conn : Connected L T)

def tests (geo : ∀ i, Geometry (board k) (T i) (side k (L i) b)) (i : ι) : Query :=
  ⟨_,_,_,false,geo i⟩

include span conn

theorem refined [Nonempty ι] {K : ℕ} (big : 2 < K) :
    ∃ v, Tendsto (fun n => Exact.mass (Query.panel
      (fun i => Margin.inset (tests geo i) big) n)) atTop (𝓝 v) := by
  let V := fun i => Exact.move (board k) (T i) K 1
  have inside (i) : InteriorPort (k*K) (V i) := by
    have pin := move_inside (geo i).src (geo i).first (geo i).size (j:=1) big one_pos
    rw [Margin.board_scale] at pin
    exact ⟨(move_segment (geo i).src _ big).active,pin.1,pin.2.1,pin.2.2.1,pin.2.2.2⟩
  have marks (i) := Margin.span_scale (span i) (K:=K) (by omega)
  simpa only [Query.panel,Query.vote,tests,Margin.inset,Margin.board_scale,Margin.side_scale,V]
    using price marks inside (conn.shift big (board k))

theorem prices [Nonempty ι] : ∃ v, Tendsto (fun n => Exact.mass (Query.panel
    (tests geo) n)) atTop (𝓝 v) := by
  have one (i) : Steady (tests geo i).vote := by
    let x := ((T i).xlo,(T i).ylo)
    exact (Margin.support k b x false).steady _ ⟨L i,span i,rfl,rfl,rfl,
      le_rfl,(geo i).src.active.1,le_rfl,(geo i).src.active.2⟩
  apply (Query.panel_steady _ one).slow.sparse
  intro ε ep
  let δ := ε / (Fintype.card ι+1:ℝ)
  have dp : 0 < δ := by unfold δ;positivity
  have sm : Fintype.card ι * δ ≤ ε := by
    refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dp.le).trans_eq ?_
    exact mul_div_cancel₀ _ (by positivity)
  obtain ⟨K,big,ok⟩ := ((eventually_gt_atTop (2:ℕ)).and (eventually_all.mpr
    fun i => Margin.shift_price (geo i) false dp)).exists
  obtain ⟨v,hv⟩ := refined span geo conn big
  refine ⟨K,_,v,by omega,hv,?_⟩
  filter_upwards [eventually_all.mpr ok] with n cheap
  exact (Query.sum_cost (tests geo) (fun i => Margin.inset (tests geo i) big) _ _ cheap).trans sm

theorem average [Nonempty ι] :
    let F := Finset.univ.image (fun i => (tests geo i).vote)
    (∀ E ∈ F, E ∈ segments) ∧ ∃ v, Tendsto (fun n : ℕ =>
      (∑ j ∈ Finset.range n, (siteLaw critical).real (common F j)) / n)
        atTop (𝓝 v) := by
  intro F
  have eq : common F = Query.panel (tests geo) := by
    ext n ω
    simp only [F,common,Query.panel,mem_ofPred_eq,Finset.forall_mem_image,Finset.mem_univ,true_implies]
  obtain ⟨v,hv⟩ := prices span geo conn
  refine ⟨?_,v,hv.cesaro.congr ?_⟩
  · intro E m
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
    exact (tests geo i).member
  intro n
  rw [eq,div_eq_inv_mul]
  rfl

#print axioms prices
#print axioms average

end Joined

end ArcRead

end Rhombus

end
end KiwiLean.R404.Triangular.Drive
