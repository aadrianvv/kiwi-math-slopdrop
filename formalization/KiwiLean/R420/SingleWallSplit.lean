import KiwiLean.R420.ChamberPropagation

/-! A segment whose ordinary endpoints meet at most one circuit has
either no wall at all or one unique transverse interior wall. The two
short steps about that wall are the actual support displacements,
so local flip comparison and ordinary-segment transport can be joined. -/
noncomputable section
namespace KiwiLean.R420.Wall
open Module Set
set_option autoImplicit false
variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]

theorem seg_value (f : Dual ℝ E) (a b : E) (t : ℝ) :
    f (seg a b t)=f a+t*(f b-f a) := by
  simp only [seg,map_add,map_smul,smul_eq_mul]
  ring

theorem seg_at_displacement (a b : E) (s t : ℝ) :
    seg a b (s+t)=seg a b s+t • (b-a) := by
  simp only [seg,smul_sub]
  module

theorem crossing_unique_time (f : Dual ℝ E) (a b : E)
    (oa : f a≠0) {s t : ℝ} (hs : f (seg a b s)=0) (ht : f (seg a b t)=0) :
    s=t := by
  rw [seg_value] at hs ht
  have nz : f b-f a≠0 := by
    intro e
    rw [e,mul_zero,add_zero] at hs
    exact oa hs
  have e : (s-t)*(f b-f a)=0 := by nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right nz)

omit [Fintype I] in
theorem oneWall_split (f : I→Dual ℝ E) (a b : E)
    (oa : ordinary f a) (ob : ordinary f b) (one : oneWall f a b) :
    (∀ t∈Icc (0:ℝ) 1, ordinary f (seg a b t)) ∨
    ∃ (s : ℝ) (i : I), s∈Ioo (0:ℝ) 1 ∧ f i (seg a b s)=0 ∧
      f i (b-a)≠0 ∧
      (∀ j, j≠i → f j (seg a b s)≠0) ∧
      (∀ t∈Icc (0:ℝ) 1, t≠s → ordinary f (seg a b t)) := by
  classical
  by_cases all : ∀ t∈Icc (0:ℝ) 1, ordinary f (seg a b t)
  · exact .inl all
  push Not at all
  obtain ⟨s,hs,hn⟩ := all
  unfold ordinary at hn
  push Not at hn
  obtain ⟨i,he⟩ := hn
  have h0 : 0<s := by
    apply lt_of_le_of_ne hs.1
    intro e
    exact oa i (by simpa [e.symm,seg] using he)
  have h1 : s<1 := by
    apply lt_of_le_of_ne hs.2
    intro e
    exact ob i (by simpa [e,seg] using he)
  have nz : f i (b-a)≠0 := by
    rw [map_sub]
    intro e
    rw [seg_value,e,mul_zero,add_zero] at he
    exact oa i he
  refine .inr ⟨s,i,⟨h0,h1⟩,he,nz,?_ ,?_⟩
  · intro j ne hj
    exact ne (one j i ⟨s,⟨h0,h1⟩,hj⟩ ⟨s,⟨h0,h1⟩,he⟩)
  intro t ht diff j hj
  have t0 : 0<t := by
    apply lt_of_le_of_ne ht.1
    intro e
    exact oa j (by simpa [e.symm,seg] using hj)
  have t1 : t<1 := by
    apply lt_of_le_of_ne ht.2
    intro e
    exact ob j (by simpa [e,seg] using hj)
  have ji := one j i ⟨t,⟨t0,t1⟩,hj⟩ ⟨s,⟨h0,h1⟩,he⟩
  subst j
  exact diff (crossing_unique_time (f i) a b (oa i) hj he)

/-- The two short local supports lie strictly inside the original
segment and on opposite sides of its unique transverse wall. -/
theorem short_wall_bracket {s δ : ℝ} (hs : s∈Ioo (0:ℝ) 1) (pd : 0<δ) :
    ∃ ε : ℝ, 0<ε ∧ ε<δ ∧ 0<s-ε ∧ s-ε<s ∧ s<s+ε ∧ s+ε<1 := by
  let ε := min δ (min s (1-s))/2
  have pos : 0<ε := by
    dsimp [ε]
    exact div_pos (lt_min pd (lt_min hs.1 (sub_pos.mpr hs.2))) (by norm_num)
  have a : ε < δ := by dsimp [ε]; have := min_le_left δ (min s (1-s)); linarith
  have b : ε < s := by dsimp [ε]; have := (min_le_right δ (min s (1-s))).trans (min_le_left s (1-s)); linarith [hs.1]
  have c : ε < 1-s := by dsimp [ε]; have := (min_le_right δ (min s (1-s))).trans (min_le_right s (1-s)); linarith [hs.2]
  exact ⟨ε,pos,a,sub_pos.mpr b,by linarith,by linarith,by linarith⟩

#print axioms oneWall_split
#print axioms short_wall_bracket
end KiwiLean.R420.Wall
