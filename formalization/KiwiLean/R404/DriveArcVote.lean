import KiwiLean.R404.DriveArcRotate
import KiwiLean.R404.DriveArcProbe

/-! Pass the continuous clearance tests from the prescribed
physical chart back to the unrotated square coordinates. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open Metric QuadLimit Boundary
namespace Rhombus
open Square

namespace ArcRead

local notation "crit" => siteLaw critical

variable {W : ℕ → Set Site} {K : Set ℂ} {D : ∀ n, Pointed (sites n)}
    {x : ℕ → ℝ} {u : ℂ} {w : ℝ} (h : Probe K)
    (eq : ∀ n, (D n).toDiskMap = charts n)
    (dir : Tendsto (fun n => (D n).d) atTop (𝓝 u))
    (lim : Tendsto x atTop (𝓝 w)) (paint : ∀ᶠ n in atTop, Painting (D n) (W n) (x n))
include h eq dir lim paint

theorem vote_limit {δ : ℝ} (p : 0 < δ) :
    ∃ L, Tendsto (fun n => ∫ ω, vote δ (gap W K n ω) ∂crit) atTop (𝓝 L) := by
  obtain ⟨cont,_⟩ := radial_interior h.comp h.conn h.zero h.sub
  let f := fun z => u⁻¹*radial z
  let F := fun n z => (D n).d⁻¹*scaled n z
  have cf : ContinuousOn f K := continuousOn_const.mul cont
  have cz : f 0 = 0 := by simp [f,radial_zero]
  have near : TendstoUniformlyOn F f atTop K := rotated_limit h (fun n => (D n).unit) dir
  obtain ⟨_,vary⟩ := clearance_images h.comp h.conn h.zero cf cz near
  have c : Continuous (vote δ) := by unfold vote;fun_prop
  let G := fun n => vote δ ∘ clearance (F n '' K)
  have read : VariableTest G (vote δ ∘ clearance (f '' K)) :=
    ⟨fun n A => vote_unit p (vary.unit n A).1,
      fun i hi A B ker => (c.tendsto _).comp (vary.kernel i hi A B ker)⟩
  obtain ⟨k,ok⟩ := eventually_atTop.mp paint
  let j := fun n : ℕ => n+k
  have large : Tendsto j atTop atTop := tendsto_atTop_mono
    (fun n => Nat.le_add_right n k) tendsto_id
  let M := fun n => (⟨W (j n),x (j n),ok _ (Nat.le_add_left k n)⟩ : Shadow.Mark (D (j n)))
  have read' : VariableTest (G ∘ j) (vote δ ∘ clearance (f '' K)) :=
    ⟨fun _ => read.unit _,fun _ hi => read.kernel _ (large.comp hi)⟩
  obtain ⟨L,hL⟩ := Shadow.law (U:=fun n => sites (j n)) (D:=fun n => D (j n))
    (fun _ => domain _) (radius_big.comp large) M (w:=w) (lim.comp large) read'
  refine ⟨L,?_⟩
  apply (tendsto_add_atTop_iff_nat k).mp
  apply hL.congr
  intro n
  apply integral_congr_ae
  apply Eventually.of_forall
  intro ω
  apply congrArg (vote δ)
  let m := j n
  let v := (D m).d⁻¹
  have unit : ‖v‖ = 1 := by unfold v;rw [norm_inv,(D m).unit,inv_one]
  have relative : (D m).relative = fun z => v*(charts m).project z := by
    funext z
    unfold Pointed.relative
    rw [eq m]
  change clearance (F m '' K)
    ((D m).relative '' tileRegion (Shadow.region (sites m) (W m) ω)) = gap W K m ω
  rw [relative,gap,show F m = (fun z => v*z) ∘ scaled m by rfl,Set.image_comp]
  simpa only [Set.image_image] using rotated unit (scaled m '' K)
    ((charts m).project '' tileRegion (Shadow.region (sites m) (W m) ω))

#print axioms vote_limit

end ArcRead

end Rhombus

end
end KiwiLean.R404.Triangular.Drive
