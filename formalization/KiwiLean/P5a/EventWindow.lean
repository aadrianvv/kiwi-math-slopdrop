import KiwiLean.P5a.EventKernel
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.NormNum

/-! A fixed observation interval [a,b] and renewing skeleton steps of
size R. The first skeleton center is s; after a skeleton event the new
center is the site reached. The finite net includes the initial site x,
which need not belong to the skeleton lattice. -/
namespace KiwiLean.P5a.Crossing
open Finset Filter
open scoped Topology
noncomputable section

structure Window where
  a : ℝ
  b : ℝ
  x : ℝ
  s : ℝ
  R : ℝ
  pos : 0 < R
  obs : a < x ∧ x < b
  skel : s - R < x ∧ x < s + R

namespace Window
variable (W : Window) {y : ℝ}

def site (j : ℤ) := W.s + W.R * j

def cuts : Finset ℝ :=
  ((Icc ⌊(W.a-W.s)/W.R⌋ ⌈(W.b-W.s)/W.R⌉).image W.site).filter
    (fun z ↦ W.a < z ∧ z < W.b)

def states : Finset ℝ := insert W.x (insert W.a (insert W.b W.cuts))

theorem mem_cuts : y ∈ W.cuts ↔ (W.a < y ∧ y < W.b) ∧ ∃ j, W.site j = y := by
  constructor
  · intro h
    obtain ⟨hi,hy⟩ := mem_filter.mp h
    obtain ⟨j,_,hj⟩ := mem_image.mp hi
    exact ⟨hy,j,hj⟩
  · rintro ⟨hy,j,rfl⟩
    refine mem_filter.mpr ⟨mem_image.mpr ⟨j,mem_Icc.mpr ⟨?_,?_⟩,rfl⟩,hy⟩
    · have h : (W.a-W.s)/W.R ≤ (j:ℝ) := by
        rw [div_le_iff₀ W.pos]
        unfold site at hy
        linarith only [hy.1,mul_comm W.R (j:ℝ)]
      exact_mod_cast (Int.floor_le _).trans h
    · have h : (j:ℝ) ≤ (W.b-W.s)/W.R := by
        rw [le_div_iff₀ W.pos]
        unfold site at hy
        linarith only [hy.2,mul_comm W.R (j:ℝ)]
      exact_mod_cast h.trans (Int.le_ceil _)

def center (y : ℝ) : ℝ := if y = W.x then W.s else y

/-- If the initial site is itself revisited by a skeleton event, it
must have been the center, so the exceptional first step is consistent. -/
theorem center_site (j : ℤ) : W.center (W.site j) = W.site j := by
  unfold center
  split
  next h =>
    have h₁ : (-1:ℝ) < j := by
      apply lt_of_mul_lt_mul_left _ W.pos.le
      unfold site at h
      linarith only [h,W.skel.1]
    have h₂ : (j:ℝ) < 1 := by
      apply lt_of_mul_lt_mul_left _ W.pos.le
      unfold site at h
      linarith only [h,W.skel.2]
    have hl : (-1:ℤ) < j := by exact_mod_cast h₁
    have hu : j < 1 := by exact_mod_cast h₂
    have : j = 0 := by omega
    simp [site,this]
  next => rfl

theorem mem_states : y ∈ W.states ↔
    y = W.x ∨ y = W.a ∨ y = W.b ∨ y ∈ W.cuts := by
  simp only [states,mem_insert]

theorem inside (h : y ∈ W.states) : W.a ≤ y ∧ y ≤ W.b := by
  have hab := (W.obs.1.trans W.obs.2).le
  rcases W.mem_states.mp h with he | he | he | hc
  · rw [he]; exact ⟨W.obs.1.le,W.obs.2.le⟩
  · rw [he]; exact ⟨le_rfl,hab⟩
  · rw [he]; exact ⟨hab,le_rfl⟩
  · have hh := (W.mem_cuts.mp hc).1
    exact ⟨hh.1.le,hh.2.le⟩

theorem center_data (h : y ∈ W.states) (hl : W.a < y) (hu : y < W.b) :
    (W.center y-W.R < y ∧ y < W.center y+W.R) ∧ ∃ j, W.site j = W.center y := by
  rcases W.mem_states.mp h with he | he | he | hc
  · rw [he,center,ite_eq_left rfl]
    exact ⟨W.skel,0,by simp [site]⟩
  · exact (hl.ne he.symm).elim
  · exact (hu.ne he).elim
  · obtain ⟨j,rfl⟩ := (W.mem_cuts.mp hc).2
    rw [W.center_site]
    exact ⟨⟨sub_lt_self _ W.pos,lt_add_of_pos_right _ W.pos⟩,j,rfl⟩

def net : Net where
  a := W.a
  b := W.b
  lt := W.obs.1.trans W.obs.2
  G := W.states
  inside := fun _ h ↦ W.inside h
  left := fun y ↦ max W.a (W.center y-W.R)
  right := fun y ↦ min W.b (W.center y+W.R)
  move := by
    intro y hy ha hb
    obtain ⟨⟨hl,hu⟩,j,hj⟩ := W.center_data hy ha hb
    refine ⟨?_,?_,max_lt ha hl,lt_min hb hu⟩
    · rcases le_or_gt (W.center y-W.R) W.a with h | h
      · rw [max_eq_left h]
        exact W.mem_states.mpr (.inr (.inl rfl))
      rw [max_eq_right h.le]
      refine W.mem_states.mpr (.inr (.inr (.inr (W.mem_cuts.mpr
        ⟨⟨h,hl.trans hb⟩,j-1,?_⟩))))
      rw [← hj]
      simp only [site,Int.cast_sub,Int.cast_one]
      ring
    · rcases le_or_gt W.b (W.center y+W.R) with h | h
      · rw [min_eq_left h]
        exact W.mem_states.mpr (.inr (.inr (.inl rfl)))
      rw [min_eq_right h.le]
      refine W.mem_states.mpr (.inr (.inr (.inr (W.mem_cuts.mpr
        ⟨⟨ha.trans hu,h⟩,j+1,?_⟩))))
      rw [← hj]
      simp only [site,Int.cast_add,Int.cast_one]
      ring

theorem start : W.x ∈ W.net.G := W.mem_states.mpr (.inl rfl)

/-- Integrating out any number of intermediate skeleton hits gives the
same endpoint law as one gamble at the original observation barriers. -/
theorem projection (z : ℝ) :
    Tendsto (fun n ↦ (W.net.run n W.x z).toReal) atTop
      (𝓝 ((mix (sub_pos.mpr W.obs.1) (sub_pos.mpr W.obs.2)
        (PMF.pure W.a) (PMF.pure W.b) z).toReal)) := by
  rw [mix_apply,show W.x-W.a+(W.b-W.x) = W.b-W.a by ring]
  exact W.net.run_tendsto W.start z

theorem absorption :
    Tendsto (fun n ↦ (W.net.run n W.x W.a).toReal +
      (W.net.run n W.x W.b).toReal) atTop (𝓝 1) :=
  W.net.absorption W.start

end Window
#print axioms Window.center_site
#print axioms Window.projection
#print axioms Window.absorption
end
end KiwiLean.P5a.Crossing
