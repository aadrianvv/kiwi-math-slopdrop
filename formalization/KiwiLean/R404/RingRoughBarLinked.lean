import KiwiLean.R404.RingRoughBarTransport

/-! Only connected panels in general position remain.
The areas may overlap, but the terminals are all disjoint
and every supporting level is distinct across terminals. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical


namespace Banks.Exact.Bar

open Query

def LinkedAverages (R : ℕ) :=
  ∀ {ι : Type} [Fintype ι] (F : ι → Query) {h : ℕ}, (∀ i, Aligned R h (F i)) →
    Distinct F → Linked F → ∃ v, Mean (fun n => mass (panel F n)) v

variable {ι : Type} {F : ι → Query} {R h : ℕ}

theorem LinkedAverages.one (pay : LinkedAverages R) (a : ∀ i, Aligned R h (F i))
    (free : Free F) (i : ι) : Steady (F i).vote := by
  let f : Unit → ι := fun _ => i
  have inj : Function.Injective f := fun _ _ _ => Subsingleton.elim _ _
  have ok : Distinct (F ∘ f) :=
    ⟨free.restrict inj,fun _ _ h => (h (Subsingleton.elim _ _)).elim⟩
  have lk : Linked (F ∘ f) := by
    rintro A ⟨⟨⟩,x⟩ ⟨⟨⟩,y⟩
    exact (y x).elim
  apply voting
  have eq : panel (F ∘ f) = (F i).vote := by ext; simp [panel,f]
  simpa only [eq] using pay (F ∘ f) (fun _ => a i) ok lk

theorem LinkedAverages.split (pay : LinkedAverages R) [Fintype ι]
    (a : ∀ i, Aligned R h (F i)) (d : Distinct F) :
    ∃ v, Tendsto (fun n => mass (panel F n)) atTop (𝓝 v) := by
  induction card : Nat.card ι using Nat.strong_induction_on generalizing ι with
  | h k ih =>
    by_cases lk : Linked F
    · obtain ⟨v,t⟩ := pay F a d lk
      exact ⟨v,(panel_steady F (pay.one a d.toFree)).slow.limit t⟩
    unfold Linked at lk
    push Not at lk
    obtain ⟨A,⟨i,hi⟩,⟨j,hj⟩,off⟩ := lk
    have low (B : Set ι) {x : ι} (miss : x ∉ B) :
        ∃ v, Tendsto (fun n => mass (panel (fun i : B => F i) n)) atTop (𝓝 v) := by
      have drop : Nat.card B < k := by
        rw [← card]
        simpa only [Nat.card_eq_fintype_card] using Fintype.card_subtype_lt miss
      exact ih _ drop (fun i : B => a i)
        (d.restrict (Subtype.val_injective (p:=fun x => x ∈ B))) rfl
    obtain ⟨x,hx⟩ := low A hj
    obtain ⟨y,hy⟩ := low Aᶜ (not_not.mpr hi)
    exact ⟨_,(hx.mul hy).congr' ((eventually_gt_atTop 0).mono fun _ np =>
      (panel_split F off np).symm)⟩

#print axioms LinkedAverages.split

end Banks.Exact.Bar
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
