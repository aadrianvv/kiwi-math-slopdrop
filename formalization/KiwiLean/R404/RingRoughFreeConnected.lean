import KiwiLean.R404.RingRoughFreeSplit

/-! Connected families suffice. Use the one-observation
means to control mesh variations, then factor the probability on
disconnected families before applying Cesàro summation. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks.Exact

namespace Query
variable {ι : Type} [Fintype ι] {F : ι → Query}

def Linked {ι : Type} (F : ι → Query) : Prop :=
  ∀ A : Set ι, A.Nonempty → Aᶜ.Nonempty →
    ∃ i ∈ A, ∃ j ∈ Aᶜ, ¬Disjoint (F i).D.sites (F j).D.sites

def ConnectedAverages := ∀ {ι : Type} [Fintype ι] (F : ι → Query), Distinct F → Linked F →
    ∃ v, Mean (fun n => mass (panel F n)) v

omit [Fintype ι] in
theorem ConnectedAverages.good (pay : ConnectedAverages) (free : Free F) (i : ι) :
    Steady (F i).vote := by
  let f : Unit → ι := fun _ => i
  have inj : Function.Injective f := fun _ _ _ => Subsingleton.elim _ _
  have ok : Distinct (F ∘ f) :=
    ⟨free.restrict inj,fun _ _ h => (h (Subsingleton.elim _ _)).elim⟩
  have lk : Linked (F ∘ f) := by
    rintro A ⟨⟨⟩,a⟩ ⟨⟨⟩,b⟩
    exact (b a).elim
  apply voting
  have eq : panel (F ∘ f) = (F i).vote := by ext; simp [panel,f]
  simpa only [eq] using pay _ ok lk

theorem ConnectedAverages.limit (pay : ConnectedAverages) (d : Distinct F) :
    ∃ v, Tendsto (fun n => mass (panel F n)) atTop (𝓝 v) := by
  induction card : Nat.card ι using Nat.strong_induction_on generalizing ι with
  | h k ih =>
    by_cases lk : Linked F
    · obtain ⟨v,h⟩ := pay F d lk
      exact ⟨v,(panel_steady F (pay.good d.toFree)).slow.limit h⟩
    unfold Linked at lk
    push Not at lk
    obtain ⟨A,⟨i,hi⟩,⟨j,hj⟩,off⟩ := lk
    have low (B : Set ι) {x : ι} (miss : x ∉ B) :
        ∃ v, Tendsto (fun n => mass (panel (fun i : B => F i) n)) atTop (𝓝 v) := by
      have drop : Nat.card B < k := by
        rw [← card]
        simpa only [Nat.card_eq_fintype_card] using Fintype.card_subtype_lt miss
      exact ih _ drop (d.restrict (Subtype.val_injective (p:=fun x => x ∈ B))) rfl
    obtain ⟨x,hx⟩ := low A hj
    obtain ⟨y,hy⟩ := low Aᶜ (not_not.mpr hi)
    exact ⟨_,(hx.mul hy).congr' ((eventually_gt_atTop 0).mono fun _ np =>
      (panel_split F off np).symm)⟩

#print axioms ConnectedAverages.limit
end Query

end Banks.Exact
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
