import KiwiLean.S0005.CutBounds

/-! S0005. The geometric alternatives for the two sides. A negative
excursion of the right-hand real coordinate is protected by separation
of the imaginary coordinates from the earlier left-hand segment. -/
noncomputable section
namespace KiwiLean.S0005.Cut
open Set ProbabilityTheory MeasureTheory
set_option autoImplicit false

variable {Ω : Type*} {W : ℝ → Ω → ℂ}

variable {ε r : ℝ} {p : ℝ → ℂ}

structure LeftShape (p : Curve) (ε r : ℝ) : Prop where
  finish : 2 ≤ (p 1).re
  height : ∀ t ∈ Icc (0:ℝ) 1, |(p t).im| ≤ 2
  positive : ∀ t ∈ Icc (0:ℝ) 1, -ε ≤ (p t).re
  either : ∀ t ∈ Icc (0:ℝ) 1, 2.5*r ≤ (p t).re ∨ -r ≤ (p t).im

structure RightShape (p : Curve) (ε r : ℝ) : Prop where
  finish : 2 ≤ (p 1).re
  height : ∀ t ∈ Icc (0:ℝ) 1, |(p t).im| ≤ 2
  either : ∀ t ∈ Icc (0:ℝ) 1, -ε ≤ (p t).re ∨
    (-2.4*r ≤ (p t).re ∧ 8*r ≤ (p t).im)
  early : ∀ t ∈ Icc 0 (r^2), -ε ≤ (p t).re
  dip : (p (3*r^2)).re < -ε

private theorem pieces (s : Scale ε r) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    t ∈ Icc 0 (r^2) ∨ t ∈ Icc (r^2) (2*r^2) ∨ t ∈ Icc (2*r^2) (3*r^2) ∨
      t ∈ Icc (3*r^2) (4*r^2) ∨ t ∈ Icc (4*r^2) 1 := by
  have H := s.first
  have K := s.last
  simp only [mem_Icc] at *
  grind

set_option maxHeartbeats 800000 in
theorem left_shape (s : Scale ε r) (hp : Continuous p) (hz : p 0 = 0)
    (h : p ∈ left ε r) : LeftShape p ε r := by
  obtain ⟨A,B,C,D,E⟩ := h
  obtain ⟨a,fa⟩ := first_bounds s hp hz A
  obtain ⟨b,fb⟩ := tube_bounds s.rpos (a:=r^2) (b:=2*r^2) (by ring) hp B
  obtain ⟨c,fc⟩ := tube_bounds s.rpos (a:=2*r^2) (b:=3*r^2) (by ring) hp C
  obtain ⟨d,fd⟩ := tube_bounds s.rpos (a:=3*r^2) (b:=4*r^2) (by ring) hp D
  obtain ⟨e,fe⟩ := last_bounds s hp E
  have f := fa _ ⟨s.first.le,le_rfl⟩
  have g := s.rpos
  have k := s.tiny
  have l := s.pos
  norm_num at b c d fb fc fd
  have F (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      |(p t).im| ≤ 2 ∧ -ε ≤ (p t).re ∧ (2.5*r ≤ (p t).re ∨ -r ≤ (p t).im) := by
    rw [abs_le]
    rcases pieces s ht with h|h|h|h|h
    · have h' := fa t h
      exact ⟨⟨by linarith,by linarith⟩,h'.1,.inr h'.2.1⟩
    · have h' := fb t h.1 h.2
      refine ⟨⟨?_,?_⟩,?_,.inl ?_⟩ <;> linarith
    · have h' := fc t h.1 h.2
      refine ⟨⟨?_,?_⟩,?_,.inl ?_⟩ <;> linarith
    · have h' := fd t h.1 h.2
      refine ⟨⟨?_,?_⟩,?_,.inl ?_⟩ <;> linarith
    · have h' := fe t h
      refine ⟨⟨?_,?_⟩,?_,.inl ?_⟩ <;> linarith
  exact ⟨by linarith,fun t ht => (F t ht).1,fun t ht => (F t ht).2.1,
    fun t ht => (F t ht).2.2⟩

set_option maxHeartbeats 800000 in
theorem right_shape (s : Scale ε r) (hp : Continuous p) (hz : p 0 = 0)
    (h : p ∈ right ε r) : RightShape p ε r := by
  obtain ⟨A,B,C,D,E⟩ := h
  obtain ⟨a,fa⟩ := first_bounds s hp hz A
  obtain ⟨b,fb⟩ := tube_bounds s.rpos (a:=r^2) (b:=2*r^2) (by ring) hp B
  obtain ⟨c,fc⟩ := tube_bounds s.rpos (a:=2*r^2) (b:=3*r^2) (by ring) hp C
  obtain ⟨d,fd⟩ := tube_bounds s.rpos (a:=3*r^2) (b:=4*r^2) (by ring) hp D
  obtain ⟨e,fe⟩ := last_bounds s hp E
  have f := fa _ ⟨s.first.le,le_rfl⟩
  have g := s.rpos
  have k := s.tiny
  have l := s.pos
  have j := s.small
  norm_num at b c d fb fc fd
  have F (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      |(p t).im| ≤ 2 ∧ (-ε ≤ (p t).re ∨
        (-2.4*r ≤ (p t).re ∧ 8*r ≤ (p t).im)) := by
    rw [abs_le]
    rcases pieces s ht with h|h|h|h|h
    · have h' := fa t h
      exact ⟨⟨by linarith,by linarith⟩,.inl h'.1⟩
    · have h' := fb t h.1 h.2
      refine ⟨⟨?_,?_⟩,.inl ?_⟩ <;> linarith
    · have h' := fc t h.1 h.2
      refine ⟨⟨?_,?_⟩,.inr ⟨?_,?_⟩⟩ <;> linarith
    · have h' := fd t h.1 h.2
      refine ⟨⟨?_,?_⟩,.inr ⟨?_,?_⟩⟩ <;> linarith
    · have h' := fe t h
      refine ⟨⟨?_,?_⟩,.inl ?_⟩ <;> linarith
  exact ⟨by linarith,fun t ht => (F t ht).1,fun t ht => (F t ht).2,
    fun t ht => (fa _ ht).1,by linarith⟩

#print axioms left_shape
#print axioms right_shape
end KiwiLean.S0005.Cut
