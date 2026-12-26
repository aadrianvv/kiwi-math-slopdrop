import KiwiLean.R398.PeelPlanPower

/-! Finite local functionals of the configuration are
integrable. A round leaves all colors in the surviving domain
untouched, even conditional on the tip increment. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

variable {ι : Type} {X : ι → Frame} {i : ι} {ε K A : ℝ} {U : Set Site}

def Reads {α : Type*} (U : Set Site) (f : Config → α) :=
  ∀ ω ν : Config, (∀ s ∈ U, ω s = ν s) → f ω = f ν

theorem Reads.integrable {α : Type*} [NormedAddCommGroup α] [MeasurableSpace α] [BorelSpace α] [SecondCountableTopology α]
    {f : Config → α} (h : Reads U f) (fin : U.Finite) :
    Integrable f (siteLaw critical) := by
  let _ : Finite U := fin.to_subtype
  let cut : (U → Bool) → Config := fun g s => if hs : s ∈ U then g ⟨s,hs⟩ else false
  let proj : Config → (U → Bool) := fun ω s => ω s
  have eq (ω) : f ω = f (cut (proj ω)) := h _ _ (by intro s hs;simp [cut,proj,hs])
  obtain ⟨C,b⟩ := (finite_range (fun g => ‖f (cut g)‖)).bddAbove
  refine Integrable.mono' (integrable_const C) (finite_local_measurable fin h).aestronglyMeasurable ?_
  exact Eventually.of_forall fun ω => by rw [eq ω];exact b ⟨proj ω,rfl⟩

variable (r : Round X i ε K A)

theorem read_round : Reads (X i).sites r.tree.result :=
  fun ω ν same => r.tree.untouched ω ν fun x hx _ => same x hx

include r in
theorem fe : (X i).sites.Finite := r.sameQ ▸ r.Q.domain.1

theorem branch_fresh (z : ι × ℝ) :
    Fresh {ω | r.tree.result ω = z} (X z.1).sites := by
  have go (ω ν) (same : ∀ x ∉ (X z.1).sites, ω x = ν x)
      (e : r.tree.result ω = z) : r.tree.result ν = z :=
    (r.tree.untouched ω ν fun x _ hx => same x (by rwa [← e])).symm.trans e
  intro ω ν err
  exact ⟨go ω ν err,go ν ω (fun _ hx => (err _ hx).symm)⟩

theorem branch_measurable (z : ι × ℝ) :
    MeasurableSet {ω | r.tree.result ω = z} := by
  let f := fun ω => decide (r.tree.result ω = z)
  have m : Measurable f := finite_local_measurable (fe r) fun ω ν e => by
    simp only [f,read_round r ω ν e]
  rw [show {ω | r.tree.result ω = z} = f ⁻¹' {true} by ext;simp [f]]
  exact (measurableSet_singleton true).preimage m

#print axioms branch_fresh

end
end KiwiLean.R404.Triangular.Drive
