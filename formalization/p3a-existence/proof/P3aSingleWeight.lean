import KiwiLean.P3aConstructive

namespace KiwiLean.P3a

theorem single_weight_iff {ι : Type*} [Fintype ι] [Unique ι] (w : ι → ℕ)
    (hw : ∀ i, 0 < w i) : (∃ c > 0, Achieves w c) ↔ w default = 1 := by
  classical
  constructor
  · rintro ⟨c,hc,A,_,_,N,hcount⟩
    by_contra h
    let a := w default
    have hg : 1 < a := by
      change w default ≠ 1 at h
      have := hw default
      dsimp [a]
      omega
    let n := a*N + 1
    have hn : N ≤ n := by
      have hmul := Nat.le_mul_of_pos_left N (show 0<a by omega)
      dsimp [n]
      omega
    have he : ¬ Nonempty (Rep w A n) := by
      rintro ⟨x⟩
      have hh := x.property.2
      rw [Fintype.sum_unique] at hh
      have hd : a ∣ n := ⟨x.val default, hh.symm⟩
      have hm : a ∣ a*N := ⟨N,rfl⟩
      have ho : a ∣ 1 := (Nat.dvd_add_iff_right hm).mpr hd
      exact (Nat.not_dvd_of_pos_of_lt (by decide) hg) ho
    have : IsEmpty (Rep w A n) := not_nonempty_iff.mp he
    have hz : repCount w A n = 0 := by simp [repCount]
    have eq := hcount n hn
    omega
  · intro h
    refine ⟨1,by decide,achieves_of_normalized (A := Set.univ) (N := 0)
      (by decide) ?_⟩
    intro n _
    have hex : Nonempty (Rep w Set.univ n) := ⟨⟨fun _ => n,
      fun _ => Set.mem_univ _, by simp [h]⟩⟩
    have : Subsingleton (Rep w Set.univ n) := ⟨fun x y => by
      apply Subtype.ext
      funext i
      rw [Unique.eq_default i]
      have hx := x.property.2
      have hy := y.property.2
      simp only [Fintype.sum_unique, h, one_mul] at hx hy
      exact hx.trans hy.symm⟩
    let : Unique (Rep w Set.univ n) :=
      ⟨⟨Classical.choice hex⟩, fun _ => Subsingleton.elim _ _⟩
    simp [repCount]

#print axioms single_weight_iff
end KiwiLean.P3a
