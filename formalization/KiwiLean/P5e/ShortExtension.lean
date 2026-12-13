import KiwiLean.P5e.DyadicTile

/-! A short graph over an arbitrary set extends to the whole line.
The horizontal projection need not be injective. -/
namespace KiwiLean.P5e.Spatial
noncomputable section

theorem short_extension {T : Type*} {E : Set T} {X Y : T → ℝ}
    (h : ∀ t ∈ E, ∀ u ∈ E, |Y t-Y u| ≤ |X t-X u|) :
    ∃ f : ℝ → ℝ, Short f ∧ ∀ t ∈ E, Y t = f (X t) := by
  by_cases he : E.Nonempty
  · obtain ⟨r,hr⟩ := he
    let V := fun x : ℝ ↦ (fun t ↦ Y t + |x-X t|) '' E
    let f := fun x ↦ sInf (V x)
    have hne (x : ℝ) : (V x).Nonempty := ⟨_,r,hr,rfl⟩
    have hb (x : ℝ) : BddBelow (V x) := by
      refine ⟨Y r - |X r-x|,?_⟩
      rintro _ ⟨t,ht,rfl⟩
      linarith only [(abs_le.mp (h r hr t ht)).2,abs_sub_le (X r) x (X t)]
    have hu (x : ℝ) (t : T) (ht : t ∈ E) : f x ≤ Y t + |x-X t| :=
      csInf_le (hb x) ⟨t,ht,rfl⟩
    have hd (x y : ℝ) : f x - f y ≤ |x-y| := by
      have hh : f x - |x-y| ≤ f y := by
        refine le_csInf (hne y) ?_
        rintro _ ⟨t,ht,rfl⟩
        linarith only [hu x t ht,abs_sub_le x y (X t)]
      linarith only [hh]
    refine ⟨f,fun x y ↦ abs_le.mpr ⟨?_,hd x y⟩,?_⟩
    · rw [abs_sub_comm]
      linarith only [hd y x]
    intro t ht
    apply le_antisymm
    · refine le_csInf (hne _) ?_
      rintro _ ⟨u,hu',rfl⟩
      linarith only [(abs_le.mp (h t ht u hu')).2]
    · simpa only [sub_self,abs_zero,add_zero] using hu (X t) t ht
  · exact ⟨fun _ ↦ 0,fun x y ↦ by simpa only [sub_self,abs_zero] using abs_nonneg (x-y),fun t ht ↦ (he ⟨t,ht⟩).elim⟩

#print axioms short_extension
end
end KiwiLean.P5e.Spatial