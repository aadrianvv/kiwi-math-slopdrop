import KiwiLean.R404.RingRoughFreeEquivalent

/-! Observation signals whose intersections preserve
convergence form a Boolean algebra. Use this for any finite
array of composite tests on the same field. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical


namespace Banks.Exact.Bar

def Paid (S : Set Signal) (B : Signal) :=
  ∀ F : Finset Signal, (∀ E ∈ F, E ∈ S) →
    ∃ v, Tendsto (fun n => mass (B n ∩ common F n)) atTop (𝓝 v)

structure Derived (S : Set Signal) (A : Signal) : Prop where
  ms : ∀ n, MeasurableSet (A n)
  add : ∀ B, Paid S B → Paid S (fun n => B n ∩ A n)

namespace Derived
variable {S : Set Signal} {A C : Signal}

theorem atom (a : A ∈ S) (me : ∀ n, MeasurableSet (A n)) : Derived S A := by
  refine ⟨me,?_⟩
  intro B h F sub
  have eq (n) : (B n ∩ A n) ∩ common F n = B n ∩ common (insert A F) n := by
    ext;simp [common,and_assoc]
  simp only [eq]
  exact h _ (by simpa using And.intro a sub)

theorem one : Derived S (fun _ => univ) :=
  ⟨fun _ => MeasurableSet.univ,fun _ h => by simpa using h⟩

theorem both (a : Derived S A) (c : Derived S C) :
    Derived S (fun n => A n ∩ C n) :=
  ⟨fun _ => (a.ms _).inter (c.ms _),fun B h => by
    simpa only [inter_assoc] using c.add _ (a.add B h)⟩

theorem neg (a : Derived S A) : Derived S (fun n => (A n)ᶜ) := by
  refine ⟨fun _ => (a.ms _).compl,?_⟩
  intro B h F sub
  obtain ⟨_,u⟩ := h F sub
  obtain ⟨_,v⟩ := a.add B h F sub
  refine ⟨_,(u.sub v).congr ?_⟩
  intro n
  have eq : B n ∩ A n ∩ common F n = B n ∩ common F n ∩ A n := by tauto_set
  have off : B n ∩ (A n)ᶜ ∩ common F n = (B n ∩ common F n) \ A n := by tauto_set
  rw [eq,off]
  exact (sub_eq_of_eq_add (measureReal_sdiff_add_inter (μ:=siteLaw critical)
    (s:=B n ∩ common F n) (a.ms n)).symm)

theorem priced (a : Derived S A) (pay : PositivePrices S) :
    ∃ v, Tendsto (fun n => mass (A n)) atTop (𝓝 v) := by
  have e : Paid S (fun _ => univ) := by
    intro F sub
    simp only [univ_inter]
    exact pay F sub
  have eq (n) : common ∅ n = univ := by ext;simp [common]
  simpa only [eq,univ_inter,inter_univ] using a.add _ e ∅ (by simp)

#print axioms priced
end Derived

end Banks.Exact.Bar
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
