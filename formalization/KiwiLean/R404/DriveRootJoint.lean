import KiwiLean.R404.DriveArcEvent
import KiwiLean.R404.DriveRootSignal

/-! Joint convergence of physical contacts against a family of boundary
arcs sharing one starting corner. The probes all contain the same
interior observer but may otherwise have different shapes. -/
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

local notation "crit" => siteLaw critical

variable {ι : Type} [Fintype ι] [Nonempty ι]
  {K : ι → Set ℂ} {W : ι → ℕ → Set Site} {u : ℂ}
  {D : ∀ n, Pointed (sites n)}

theorem joint_price (h : ∀ i, Target k x (K i))
    (eq : ∀ n, (D n).toDiskMap = charts n)
    (dir : Tendsto (fun n => (D n).d) atTop (𝓝 u))
    (paint : ∀ i, ∃ (s : ℕ → ℝ) (t : ℝ), Tendsto s atTop (𝓝 t) ∧
      ∀ᶠ n in atTop, Painting (D n) (W i n) (s n))
    (robust : ∀ i, ArcRead.Robust (W i) (K i) (fun n => k*n)) :
    ∃ L, Tendsto (fun n => (crit).real (⋂ i, ArcRead.hit (W i) (K i) (k*n))) atTop (𝓝 L) := by
  have inside := (h (Classical.arbitrary ι)).toInside
  choose F same using fun n => aligned (D (k*n)) (Square.domain _) (inside.mem n)
  choose s t lim init using paint
  choose a b sizes painted using fun i => (h i).widths eq dir same (lim i) (init i)
  obtain ⟨r,ok⟩ := eventually_atTop.mp (eventually_all.mpr painted)
  let j := fun n : ℕ => n+r
  have large : Tendsto j atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n r) tendsto_id
  let M := fun n i => (⟨shift (W i (k*j n)) (location x (j n)),a i (j n),
    ok _ (Nat.le_add_left r n) i⟩ : Shadow.Mark (F (j n)))
  let E := fun n i => observed k x (W i) (K i) (j n)
  have read (i : ι) : Shadow.Detects (U:=fun n => shifted k x (j n))
      (D:=fun n => F (j n)) (fun n => M n i) (fun n => E n i) := by
    refine ⟨fun _ => measured _ _ _ _ _,?_⟩
    intro ε ep
    obtain ⟨δ,p,good⟩ := (h i).signal eq dir same
      ((init i).mono fun _ m => m.separate) (robust i) ep
    have vary := (h i).moving eq dir same
    have c : Continuous (vote δ) := by unfold vote;fun_prop
    refine ⟨vote δ ∘ clearance (Target.view k x u '' K i),
      fun n => vote δ ∘ clearance (seen (F (j n)) '' K i),?_,large.eventually good⟩
    exact ⟨fun n A => vote_unit p (vary.unit (j n) A).1,
      fun l high A B ker => (c.tendsto _).comp (vary.kernel _ (large.comp high) A B ker)⟩
  obtain ⟨L,hL⟩ := Shadow.events (U:=fun n => shifted k x (j n))
    (D:=fun n => F (j n)) (fun _ => inside.dom _) (inside.large.comp large)
    M (w:=b) (fun i => (sizes i).comp large) (E:=E) read
  refine ⟨L,?_⟩
  apply (tendsto_add_atTop_iff_nat r).mp
  apply hL.congr
  intro n
  let A := fun i => ArcRead.hit (W i) (K i) (k*j n)
  have me : MeasurableSet (⋂ i, A i) := MeasurableSet.iInter fun _ => ArcRead.observable _ _ _
  have move := (preserves x (j n)).measureReal_preimage me.nullMeasurableSet
  rw [preimage_iInter] at move
  exact move

#print axioms joint_price

end Observer
end Rhombus

end
end KiwiLean.R404.Triangular.Drive
