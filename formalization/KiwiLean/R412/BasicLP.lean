import KiwiLean.R412.SearchEncoding
import Mathlib.Data.Fintype.Powerset

/-!
# R412: improving to a basic point over the rationals

Any feasible point of a bounded finite constraint system can be
replaced by one at least as good for the chosen objective and
determined uniquely by the constraints tight there. A nonzero
null direction of the tight rows would run into another constraint
in one of the nonworsening directions. No compactness argument or
interior feasible point is needed.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Adaptive

structure System (ι : Type*) (m : ℕ) where
  row : ι → Point m
  rhs : ι → ℚ

namespace System

variable {ι : Type*} {m : ℕ} (P : System ι m)

def feasible (x : Point m) := ∀ i, dot (P.row i) x ≤ P.rhs i

def box := ∀ x, P.feasible x → ∀ i, |x i| ≤ 2

def along (x d : Point m) (t : ℚ) : Point m := fun j => x j + t*d j

theorem dot_along (a x d : Point m) (t : ℚ) : dot a (along x d t) = dot a x + t * dot a d := by
  unfold dot along
  rw [mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem dot_neg (a d : Point m) : dot a (-d) = -dot a d := by
  simp [dot,sum_neg_distrib]

variable {P} {x d : Point m}

theorem feasible.move (hx : P.feasible x) {v : Point m} (hv : P.feasible v)
    {t : ℚ} (ht : 0 ≤ t) (ht' : t ≤ 1) : P.feasible (Adaptive.move x v t) := by
  intro i
  have he : dot (P.row i) (Adaptive.move x v t) =
      (1-t)*dot (P.row i) x + t*dot (P.row i) v := by
    unfold dot Adaptive.move
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [he]
  linarith [mul_le_mul_of_nonneg_left (hx i) (sub_nonneg.mpr ht'),
    mul_le_mul_of_nonneg_left (hv i) ht]

theorem box.obstruction (hb : P.box) (hx : P.feasible x) (hd : d ≠ 0) :
    ∃ i, 0 < dot (P.row i) d := by
  by_contra! h
  obtain ⟨j,hj⟩ : ∃ j, d j ≠ 0 := by
    by_contra! hn
    exact hd (funext hn)
  let t := 5/|d j|
  have ht : 0 < t := div_pos (by decide) (abs_pos.mpr hj)
  have he : P.feasible (along x d t) := by
    intro i
    rw [dot_along]
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.le (h i))).trans (hx i)
  have hu := abs_sub (along x d t j) (x j)
  rw [show along x d t j - x j = t*d j by simp [along],abs_mul,abs_of_pos ht,
    show t*|d j| = 5 from div_mul_cancel₀ _ (abs_pos.mpr hj).ne'] at hu
  linarith [hb _ he j,hb _ hx j]

variable [Fintype ι]

def active (P : System ι m) (x : Point m) := univ.filter fun i => dot (P.row i) x = P.rhs i

def basic (P : System ι m) (x : Point m) :=
  ∀ d : Point m, (∀ i ∈ P.active x, dot (P.row i) d = 0) → d = 0

theorem active_eq {i : ι} : i ∈ P.active x ↔ dot (P.row i) x = P.rhs i := by
  simp [active]

theorem box.advance (hb : P.box) (hx : P.feasible x) (hd : d ≠ 0)
    (ht : ∀ i ∈ P.active x, dot (P.row i) d = 0) :
    ∃ t : ℚ, 0 < t ∧ P.feasible (along x d t) ∧ P.active x ⊂ P.active (along x d t) := by
  let S := univ.filter fun i => 0 < dot (P.row i) d
  let cost := fun i => (P.rhs i - dot (P.row i) x) / dot (P.row i) d
  obtain ⟨i,hi⟩ := hb.obstruction hx hd
  have hn : S.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨j,hj,hmin⟩ := S.exists_min_image cost hn
  have hj' := (mem_filter.mp hj).2
  have hna : j ∉ P.active x := fun h => hj'.ne' (ht j h)
  have hp : 0 < cost j := div_pos
    (sub_pos.mpr (lt_of_le_of_ne (hx j) (mt active_eq.mpr hna))) hj'
  refine ⟨cost j,hp,?_,?_,?_⟩
  · intro l
    rw [dot_along]
    rcases le_or_gt (dot (P.row l) d) 0 with h|h
    · exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hp.le h)).trans (hx l)
    · have hle := (le_div_iff₀ h).mp (hmin l (mem_filter.mpr ⟨mem_univ _,h⟩))
      linarith
  · intro l hl
    rw [active_eq,dot_along,ht l hl,active_eq.mp hl,mul_zero,add_zero]
  · intro h
    apply hna
    apply h
    rw [active_eq,dot_along,show cost j * dot (P.row j) d = P.rhs j - dot (P.row j) x from
      div_mul_cancel₀ _ hj'.ne']
    ring

theorem box.improve (hb : P.box) (hx : P.feasible x) (c : Point m) :
    ∃ y, P.feasible y ∧ P.basic y ∧ dot c y ≤ dot c x := by
  let T := (univ : Finset (Finset ι)).filter fun U =>
    ∃ y, P.feasible y ∧ dot c y ≤ dot c x ∧ P.active y = U
  have hn : T.Nonempty := ⟨P.active x,mem_filter.mpr ⟨mem_univ _,x,hx,le_rfl,rfl⟩⟩
  obtain ⟨U,hu,hmax⟩ := T.exists_max_image card hn
  obtain ⟨y,hy,hc,rfl⟩ := (mem_filter.mp hu).2
  have he (d : Point m) (ht : ∀ i ∈ P.active y, dot (P.row i) d = 0) (hd : dot c d ≤ 0) : d = 0 := by
    by_contra hd'
    obtain ⟨t,hp,hz,hsub⟩ := hb.advance hy hd' ht
    have hh : dot c (along y d t) ≤ dot c x := by
      rw [dot_along]
      exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hp.le hd)).trans hc
    exact (card_lt_card hsub).not_ge (hmax _ (mem_filter.mpr ⟨mem_univ _,_,hz,hh,rfl⟩))
  refine ⟨y,hy,fun d ht => ?_,hc⟩
  rcases le_total (dot c d) 0 with h|h
  · exact he d ht h
  · exact neg_eq_zero.mp (he (-d) (fun i hi => by rw [dot_neg,ht i hi,neg_zero])
      (by rw [dot_neg]; exact neg_nonpos.mpr h))

end System

end KiwiLean.R412.Adaptive
