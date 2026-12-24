import KiwiLean.R404.PivotalScan

/-! # Coupling the pivotal scan to the two Cardy tests

The conditions are pathwise. All first and second moments follow
from the two auxiliary quadrilaterals in the same exploration. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Real MeasureTheory Set Filter KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel

structure Calibration (A : ℝ) where
  r : ℝ
  s : ℝ
  J : ℝ
  H : ℝ
  large : 3072 ≤ A
  reg : Uniform Cardy.regular A r J
  sk : Uniform skew A s H

namespace Calibration
variable {A : ℝ}

theorem exists_calibration (large : 3072 ≤ A) : Nonempty (Calibration A) := by
  obtain ⟨r,J,reg⟩ := exists_uniform regular_mem (by linarith : 0 ≤ A)
  obtain ⟨s,H,sk⟩ := exists_uniform skew_mem (by linarith : 0 ≤ A)
  exact ⟨r,s,J,H,large,reg,sk⟩

def coeff (C : Calibration A) := measuredK A C.J C.H

theorem coeff_ge (C : Calibration A) : A ≤ C.coeff :=
  measured_ge (by linarith only [C.large]) C.reg.error C.sk.error

theorem driving (C : Calibration A) {Q : Block} {ε K : ℝ} {w : Config → ℝ}
    (test : Q.Testable) (ep : 0 < ε) (small : mesh ε ≤ min C.r C.s)
    (h : Lift Q ε K A w)
    (a : Scanned Q Cardy.regular (mesh ε) A w) (b : Scanned Q skew (mesh ε) A w) :
    Driving Q ε K C.coeff w := by
  obtain ⟨S,reg⟩ := a.observed
  obtain ⟨T,sk⟩ := b.observed
  have ap : 0 ≤ A := by linarith only [C.large]
  have up := mesh_pos ep
  have mp := Q.mass_nonneg
  have rp := rowBound_pos regular_mem ap C.reg.error
  obtain ⟨c,x⟩ := reg.row h test regular_mem up (small.trans (min_le_left _ _)) C.reg
  obtain ⟨d,y⟩ := sk.row h test skew_mem up (small.trans (min_le_right _ _)) C.sk
  obtain ⟨f,g⟩ := solve ap rp.le (by positivity) c d x y
  refine ⟨h.gap,h.jump,h.integrable,h.second_int,h.tip,h.stop,h.left,?_,?_,?_⟩
  · intro far ω mem
    exact (h.shift far ω mem).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right C.coeff_ge up.le) (h.jump ω mem).elapsed)
  · rw [mul_assoc]; exact f
  · rw [mul_assoc]; exact g

end Calibration

structure Parallel {Q : Quad} (S : Scan Q) (ε C : ℝ) where
  index : Type
  view : index → Frame
  start : index
  tests : Segment view start ε C
  sites : (view start).sites = Q.sites
  finish : ∀ ω, (view (tests.tree.result ω).1).sites = (S.final ω).sites
  time : ∀ ω, dt (view start).state (view (tests.tree.result ω).1).state =
    log (radius Q.sites) - log (radius (S.final ω).sites)
  moves : ∀ ω i, Transport (mesh ε) (Q.offsets i)
    ((S.final ω).offsets i + (tests.tree.result ω).2)
    (dt (view start).state (view (tests.tree.result ω).1).state)

namespace Parallel
variable {Q : Quad} {S : Scan Q} {ε C : ℝ} (P : Parallel S ε C)

def block : Block where
  start := (P.view P.start).state
  cell := univ
  next ω := (P.view (P.tests.tree.result ω).1).state

def drive (ω : Config) := (P.tests.tree.result ω).2

theorem fin : (P.view P.start).sites.Finite := P.sites.symm ▸ Q.domain.1

include P in
theorem smaller (ω : Config) : (S.final ω).sites ⊂ Q.sites := by
  rw [← P.finish,← P.sites]
  exact P.tests.tree.smaller P.tests.step ω

theorem next_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (f : State → E) : IntegrableOn (fun ω => f (P.block.next ω)) P.block.cell (siteLaw critical) := by
  have m : Measurable (fun ω => f (P.block.next ω)) := by
    apply finite_local_measurable P.fin
    intro ω ν he
    simp only [block,P.tests.tree.untouched ω ν fun x hx _ => he x hx]
  obtain ⟨B,b⟩ := (P.tests.tree.finite.image (fun z => ‖f (P.view z.1).state‖)).bddAbove
  exact (Integrable.mono' (integrable_const B) m.aestronglyMeasurable
    (Eventually.of_forall (fun ω => b ⟨P.tests.tree.result ω,⟨ω,rfl⟩,rfl⟩))).integrableOn

theorem test : P.block.Testable :=
  ⟨MeasurableSet.univ,fun f => P.next_integrable f,fun f => P.next_integrable f⟩

theorem fresh (U : Set Site) : Fresh P.block.cell U := fun _ _ _ => iff_of_true trivial trivial

theorem angles_integrable (g : ℝ → Triple → ℝ) :
    IntegrableOn (fun ω => g (dt P.block.start (P.block.next ω)) (S.final ω).offsets)
    P.block.cell (siteLaw critical) := by
  have hi := (S.survey (P.fresh Q.sites)).integrable
    (fun V => g (log (radius Q.sites) - log (radius V.sites)) V.offsets)
  simp only [Scan.survey_final] at hi
  simp only [show ∀ ω, dt P.block.start (P.block.next ω) =
    log (radius Q.sites)-log (radius (S.final ω).sites) from P.time]
  exact hi

theorem observations {A K L : ℝ} (D : Calibration A) (layer : Layer ε K A)
    (le : C ≤ A) (thin : C*mesh ε^3 ≤ 1/2) (small : mesh ε ≤ min D.r D.s)
    (lp : 1 ≤ L) (tiny : 10000*(L*mesh ε) ≤ 1) (wide : Wide L Q.offsets) :
    Observations P.block Q.offsets (fun ω => (S.final ω).offsets) P.drive L ε K D.coeff := by
  let R := P.tests.round layer D.large le thin
  have h : Lift P.block ε K A P.drive :=
    ⟨R.gap,fun ω _ => (R.kinetic ω).jump,(P.tests.tree.integrable P.fin id).integrableOn,
      (P.tests.tree.integrable P.fin (fun x => x^2)).integrableOn,
      fun ω _ => (R.kinetic ω).tip,fun ω _ => (R.kinetic ω).stop,
      fun near ω _ => (R.kinetic ω).left near,fun far ω _ => (R.kinetic ω).shift far⟩
  have dr := D.driving P.test layer.positive small h
    (R.reg.scanned (P.fresh R.Q.sites) (fun _ _ => rfl))
    (R.sk.scanned (P.fresh R.R.sites) (fun _ _ => rfl))
  refine ⟨P.test,dr,by linarith only [D.large,D.coeff_ge],tiny,lp,layer.positive,wide,?_,
    P.angles_integrable⟩
  intro ω _
  exact ⟨lp,mesh_pos layer.positive,by linarith only [tiny],wide,P.tests.exit ω,P.moves ω⟩

end Parallel
#print axioms Parallel.observations
end KiwiLean.R404.Triangular.PivotalAngle
