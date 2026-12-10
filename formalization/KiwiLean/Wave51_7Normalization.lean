module
public import KiwiLean.Wave51_7
public import Mathlib.GroupTheory.Perm.Basic

public section
namespace KiwiLean.Wave51_7

theorem QuarterSchurFree.relabel {color : ℕ → Fin 4} (h : QuarterSchurFree color)
    (p : Equiv.Perm (Fin 4)) : QuarterSchurFree (p ∘ color) :=
  fun a b ha hb hab h1 h2 => h a b ha hb hab (p.injective h1) (p.injective h2)

/-- Two appearances are forced to differ by the repeated-summand triple. -/
theorem normalize_four_eight {color : ℕ → Fin 4} (h : QuarterSchurFree color) :
    ∃ c : ℕ → Fin 4, QuarterSchurFree c ∧ c 4 = 0 ∧ c 8 = 1 := by
  classical
  have ne : color 4 ≠ color 8 := h 4 4 (by decide) (by decide) (by decide) rfl
  let p := Equiv.swap (color 4) 0
  have hp : p (color 4) = 0 := Equiv.swap_apply_left ..
  have h8 : p (color 8) ≠ 0 := fun he => ne (p.injective (hp.trans he.symm))
  let q := Equiv.swap (p (color 8)) 1
  have hq : q 0 = 0 := Equiv.swap_apply_of_ne_of_ne h8.symm (by decide)
  exact ⟨q ∘ p ∘ color,(h.relabel p).relabel q,
    show q (p (color 4)) = 0 from (congrArg q hp).trans hq,Equiv.swap_apply_left ..⟩

/-- After fixing the doubled pair, order the first appearances of the other two
colours along any prescribed list of vertices. Repeated vertices are harmless. -/
theorem normalize_by_first_other {color : ℕ → Fin 4} (h : QuarterSchurFree color)
    (order : ℕ → ℕ) :
    ∃ c : ℕ → Fin 4, QuarterSchurFree c ∧ c 4 = 0 ∧ c 8 = 1 ∧
      ∀ k, c (order k) = 3 → ∃ i < k, c (order i) = 2 := by
  classical
  obtain ⟨c,hc,h4,h8⟩ := normalize_four_eight h
  let P (k : ℕ) := c (order k) ≠ 0 ∧ c (order k) ≠ 1
  by_cases occ : ∃ k, P k
  · let k := Nat.find occ
    obtain ⟨h0,h1⟩ := Nat.find_spec occ
    let p := Equiv.swap (c (order k)) 2
    have hstart : p (c (order k)) = 2 := Equiv.swap_apply_left ..
    have p0 : p 0 = 0 := Equiv.swap_apply_of_ne_of_ne h0.symm (by decide)
    have p1 : p 1 = 1 := Equiv.swap_apply_of_ne_of_ne h1.symm (by decide)
    refine ⟨p ∘ c,hc.relabel p, (congrArg p h4).trans p0, (congrArg p h8).trans p1,?_⟩
    intro j hj
    change p (c (order j)) = 3 at hj
    have first : k ≤ j := Nat.find_min' occ ⟨fun e => by rw [e,p0] at hj; contradiction,
      fun e => by rw [e,p1] at hj; contradiction⟩
    refine ⟨k,lt_of_le_of_ne first ?_,hstart⟩
    rintro rfl
    rw [hstart] at hj
    contradiction
  · refine ⟨c,hc,h4,h8,?_⟩
    intro k hk
    exact (occ ⟨k,by change c (order k) ≠ 0 ∧ c (order k) ≠ 1; rw [hk]; decide⟩).elim

#print axioms normalize_by_first_other
#print axioms normalize_four_eight
end KiwiLean.Wave51_7
