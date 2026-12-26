import KiwiLean.R404.DriveKernel
import KiwiLean.R404.DriveRadius

/-! A uniform interior margin passes to the limit. Every compact subset
of the limiting image is then captured by a finite collection of these
protected neighborhoods. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric

theorem finite_capture {D : Set ℂ} {A : ℕ → Set ℂ}
    (loc : ∀ x ∈ D, ∃ d : ℝ, 0 < d ∧ ∀ᶠ n in atTop, ball x d ⊆ A n) :
    Exhausts A D := by
  intro C comp sub
  choose d dp safe using fun x : C => loc x (sub x.property)
  let B := fun x : C => ball x.val (d x)
  have covers : C ⊆ ⋃ x : C, B x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (dp _)⟩
  obtain ⟨F,cover⟩ := comp.elim_finite_subcover B (fun _ => isOpen_ball) covers
  filter_upwards [Filter.eventually_all.mpr fun x : F => safe x.val] with n every
  intro x hx
  obtain ⟨y,hy,inB⟩ := mem_iUnion₂.mp (cover hx)
  exact every ⟨y,hy⟩ inB

theorem inner_ball {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {z : ℂ} {r : ℝ}
    (lim : TendstoUniformlyOn F f atTop (closedBall 0 r))
    (cont : ∀ n, ContinuousOn (F n) (ball 0 1)) (rs : r < 1)
    (hin : ∀ᶠ n in atTop, z ∈ F n '' ball 0 r) : z ∈ f '' ball 0 1 := by
  have sub : closedBall (0:ℂ) r ⊆ ball 0 1 := closedBall_subset_ball rs
  have cf := lim.continuousOn (Eventually.of_forall (fun n => (cont n).mono sub)).frequently
  have compact := (isCompact_closedBall _ _).image_of_continuousOn cf
  apply image_mono sub
  rw [← compact.isClosed.closure_eq,Metric.mem_closure_iff]
  intro e ep
  obtain ⟨n,⟨w,hw,eq⟩,close⟩ := (hin.and (Metric.tendstoUniformlyOn_iff.mp lim e ep)).exists
  have m := ball_subset_closedBall hw
  refine ⟨f w,⟨_,m,rfl⟩,?_⟩
  rw [dist_comm]
  simpa only [eq] using close _ m

theorem margin_persists {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {m : ℝ}
    (diff : ∀ n, DifferentiableOn ℂ (F n) (ball 0 1))
    (inj : ∀ n, InjOn (F n) (ball 0 1))
    (lim : ∀ r : ℝ, r < 1 → TendstoUniformlyOn F f atTop (closedBall 0 r))
    (mp : 0 < m) (lower : ∀ᶠ n in atTop, m ≤ ‖deriv (F n) 0‖)
    {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) :
    ∃ r d : ℝ, r < 1 ∧ 0 < d ∧ ∀ᶠ n in atTop, ball (f z) d ⊆ F n '' ball 0 r := by
  obtain ⟨r,rp,rs⟩ := exists_between (mem_ball_zero_iff.mp hz)
  have sp := (norm_nonneg _).trans_lt rp
  have p := margin_pos mp sp rp
  refine ⟨r,_,rs,half_pos p,?_⟩
  filter_upwards [lower,Metric.tendstoUniformlyOn_iff.mp (lim r rs) _ (half_pos p)] with n lo near
  have c := near z (mem_closedBall_zero_iff.mpr rp.le)
  intro x hx
  apply interior_margin (diff n) (inj n) lo sp rp rs.le le_rfl
  rw [mem_ball]
  exact (dist_triangle x (f z) (F n z)).trans_lt (by linarith only [c,mem_ball.mp hx])

#print axioms margin_persists

end
end KiwiLean.R404.Triangular.Drive
