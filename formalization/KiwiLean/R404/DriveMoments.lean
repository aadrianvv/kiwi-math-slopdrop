import KiwiLean.R404.DriveLocal

/-! Apply the two Cardy equations with the actual signed
tip increment of a round. This retains its joint law with
the next position when integrating a continuation. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

local notation "μ" => siteLaw critical
variable {ι : Type} {X : ι → Frame} {i : ι} {ε K A : ℝ} (r : Round X i ε K A)

def step := dt (X i).state ∘ fun ω => (X (r.dest ω)).state
def block : Block := ⟨(X i).state,univ,fun ω => (X (r.dest ω)).state⟩

theorem test : (block r).Testable := by
  refine ⟨MeasurableSet.univ,fun f => ?_,fun f => ?_⟩
  all_goals
    apply Integrable.integrableOn
    apply Reads.integrable _ (fe r)
    intro ω ν he
    simp only [block,Round.dest,read_round r ω ν he]

theorem lift : Lift (block r) ε K A r.tip := by
  refine ⟨r.gap,fun ω _ => (r.kinetic ω).jump,(r.tree.integrable (fe r) id).integrableOn,
    (r.tree.integrable (fe r) fun w => w^2).integrableOn,fun ω _ => (r.kinetic ω).tip,
    fun ω _ => (r.kinetic ω).stop,fun a ω _ => (r.kinetic ω).left a,
    fun a ω _ => (r.kinetic ω).shift a⟩

theorem solve_tip {s t J H : ℝ} (ep : 0 < ε) (ap : 0 ≤ A)
    (R : Uniform Cardy.regular A s J) (P : Uniform skew A t H)
    (small : mesh ε ≤ min s t) :
    Driving (block r) ε K (measuredK A J H) r.tip := by
  have fresh (V) : Fresh (block r).cell V := fun _ _ _ => Iff.rfl
  have a : Scanned (block r) Cardy.regular (mesh ε) A r.tip :=
    r.reg.scanned (fresh _) (fun _ _ => rfl)
  have b : Scanned (block r) skew (mesh ε) A r.tip :=
    r.sk.scanned (fresh _) (fun _ _ => rfl)
  obtain ⟨S,reg⟩ := a.observed
  obtain ⟨V,sk⟩ := b.observed
  have h := lift r
  have up := mesh_pos ep
  have mp := (block r).mass_nonneg
  have rp := rowBound_pos regular_mem ap R.error
  obtain ⟨c,x⟩ := reg.row h (test r) regular_mem up (small.trans (min_le_left _ _)) R
  obtain ⟨d,y⟩ := sk.row h (test r) skew_mem up (small.trans (min_le_right _ _)) P
  obtain ⟨p,q⟩ := solve ap rp.le (by positivity) c d x y
  refine ⟨h.gap,h.jump,h.integrable,h.second_int,h.tip,h.stop,h.left,?_,?_,?_⟩
  · intro far ω mem
    exact (h.shift far ω mem).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (measured_ge ap R.error P.error) up.le)
      (h.jump ω mem).elapsed)
  · rw [mul_assoc];exact p
  · rw [mul_assoc];exact q

#print axioms solve_tip

end
end KiwiLean.R404.Triangular.Drive
