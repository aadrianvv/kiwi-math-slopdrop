import KiwiLean.R404.DriveRootNormalized
import KiwiLean.R404.DriveArcLaw

/-! Convergence of the continuous vote against the normalized rooted
region. Translation preserves the critical product law, so the final
integral is on the original critical field. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open Metric QuadLimit
namespace Rhombus
open Square Recenter

namespace Observer

variable {k n : ℕ} {x : Site}
open TileDomain.Mapping

namespace Target
variable {K : Set ℂ} {W : ℕ → Set Site} {u : ℂ}
  {D : ∀ n, Pointed (sites n)} {F : ∀ n, Pointed (shifted k x n)}
  {width : ℕ → ℝ} {w : ℝ} (h : Target k x K)
  (eq : ∀ n, (D n).toDiskMap = charts n)
  (dir : Tendsto (fun n => (D n).d) atTop (𝓝 u))
  (matchF : ∀ n, Aligned (D (k*n)) (F n))

local notation "crit" => siteLaw critical
include h eq dir matchF

theorem moving :
    VariableTest (fun n => clearance (seen (F n) '' K)) (clearance (view k x u '' K)) := by
  have ct := h.limit_cont (direction_unit dir)
  have zero : 0 ∈ view k x u '' K :=
    ⟨_,h.mark,by rw [view,switch,mob_self,mul_zero]⟩
  apply clearance_moving (h.comp.image_of_continuousOn ct) (h.conn.image _ ct) zero
  intro e ep
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (h.seen_limit eq dir matchF) e ep] with n near
  constructor
  · rintro _ ⟨z,hz,rfl⟩
    exact mem_thickening_iff.mpr ⟨_,mem_image_of_mem _ hz,by rw [dist_comm];exact near z hz⟩
  rintro _ ⟨z,hz,rfl⟩
  exact mem_thickening_iff.mpr ⟨_,mem_image_of_mem _ hz,near z hz⟩

omit eq dir matchF in
theorem gap_measurable (W : ℕ → Set Site) (n : ℕ) (F : Pointed (shifted k x n)) :
    Measurable (gap F W K) := by
  apply finite_local_measurable (h.toInside.dom n).1
  intro ω ν he
  simp only [gap,Shadow.region_local (W:=shift (W (k*n)) (location x n)) ω ν he]

theorem vote_limit (lim : Tendsto width atTop (𝓝 w))
    (paint : ∀ᶠ n in atTop, Painting (D n) (W n) (width n))
    {δ : ℝ} (p : 0 < δ) :
    ∃ L, Tendsto (fun n => ∫ ω, vote δ (gap (F n) W K (shiftConfig (location x n) ω))
      ∂crit) atTop (𝓝 L) := by
  have vary := h.moving eq dir matchF
  have c : Continuous (vote δ) := by unfold vote;fun_prop
  let G := fun n => vote δ ∘ clearance (seen (F n) '' K)
  have read : VariableTest G (vote δ ∘ clearance (view k x u '' K)) :=
    ⟨fun n A => vote_unit p (vary.unit n A).1,
      fun i hi A B ker => (c.tendsto _).comp (vary.kernel i hi A B ker)⟩
  obtain ⟨s,t,limS,paintS⟩ := h.widths eq dir matchF lim paint
  obtain ⟨b,ok⟩ := eventually_atTop.mp paintS
  let j := fun n : ℕ => n+b
  have large : Tendsto j atTop atTop := tendsto_atTop_mono
    (fun n => Nat.le_add_right n b) tendsto_id
  let M := fun n => (⟨shift (W (k*j n)) (location x (j n)),s (j n),
    ok _ (Nat.le_add_left b n)⟩ : Shadow.Mark (F (j n)))
  have read' : VariableTest (G ∘ j) (vote δ ∘ clearance (view k x u '' K)) :=
    ⟨fun _ => read.unit _,fun _ hi => read.kernel _ (large.comp hi)⟩
  obtain ⟨L,hL⟩ := Shadow.law (U:=fun n => shifted k x (j n)) (D:=fun n => F (j n))
    (fun _ => h.toInside.dom _) (h.toInside.large.comp large) M (w:=t) (limS.comp large) read'
  refine ⟨L,?_⟩
  apply (tendsto_add_atTop_iff_nat b).mp
  apply hL.congr
  intro n
  let mp := measurePreserving_shiftConfig critical (location x (j n))
  have move := integral_map (f:=vote δ ∘ gap (F (j n)) W K) mp.measurable.aemeasurable
    (by rw [mp.map_eq];exact (c.measurable.comp (h.gap_measurable W _ _)).aestronglyMeasurable)
  rw [mp.map_eq] at move
  exact move

#print axioms vote_limit
end Target

end Observer
end Rhombus

end
end KiwiLean.R404.Triangular.Drive
