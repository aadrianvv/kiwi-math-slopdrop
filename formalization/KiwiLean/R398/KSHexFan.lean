import KiwiLean.R398.KSStarComponents
import KiwiLean.R398.KSFanDisk

/-!
# Attaching an initial straight half-edge to a physical branch

The suffix is extended constantly to the left. Dividing by the
maximum of t and 1/2 inserts the exact initial straight segment,
with velocity twice its displacement. In particular no regularity
of the exterior walk beyond continuity is needed.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex

open Set KiwiLean.R404.Triangular Metric Real Cardy Boundary
open scoped Classical
noncomputable section
open Fan

variable {V : Set Site} {v x y u w : Vertex V} {e f : Edge V}
  {S T : Set (Vertex V)}

def limb (v : Vertex V) (x : Vertex V) (S : Set (Vertex V)) :=
  stroke v x ∪ drawing S

theorem limb_sub (j : (graph V).Joins e v x) (S : Set (Vertex V)) :
    limb v x S ⊆ closure (tileRegion V) :=
  union_subset ((stroke_drawn j (mem_univ _) (mem_univ _)).trans (drawing_sub _)) (drawing_sub _)

theorem limb_meet (j : (graph V).Joins e v x) (k : (graph V).Joins f v y)
    (hx : x ∈ S) (hy : y ∈ T) (ex : v ∉ S) (ey : v ∉ T) (off : Disjoint S T) :
    limb v x S ∩ limb v y T ⊆ {actual v} := by
  have st : Disjoint (stroke v x) (drawing T) := by
    refine (drawing_disjoint (S := insert v S) (T := T) ?_).mono_left
      (stroke_drawn j (mem_insert _ _) (mem_insert_of_mem _ hx))
    exact disjoint_insert_left.mpr ⟨ey,off⟩
  have ts : Disjoint (stroke v y) (drawing S) := by
    refine (drawing_disjoint (S := insert v T) (T := S) ?_).mono_left
      (stroke_drawn k (mem_insert _ _) (mem_insert_of_mem _ hy))
    exact disjoint_insert_left.mpr ⟨ex,off.symm⟩
  rintro z ⟨hz,hw⟩
  rcases hz with h|h <;> rcases hw with a|a
  · have ne : x ≠ y := by rintro rfl;exact Set.disjoint_left.mp off hx hy
    exact stroke_corner j k ne ⟨h,a⟩
  · exact (Set.disjoint_left.mp st h a).elim
  · exact (Set.disjoint_left.mp ts a h).elim
  exact (Set.disjoint_left.mp (drawing_disjoint off) h a).elim

def shaft (v : Vertex V) (P : JoinedIn (drawing S) (actual x) (actual u)) (t : ℝ) :=
  (P.somePath.extend (2*t-1) - actual v) / ↑(max (1/2:ℝ) t)

theorem divisor_pos (t : ℝ) : (↑(max (1/2:ℝ) t):ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_left _ _)))

variable (P : JoinedIn (drawing S) (actual x) (actual u))

theorem shaft_cont (v : Vertex V) : Continuous (shaft v P) :=
  Continuous.div (Continuous.sub (P.somePath.continuous_extend.comp (by fun_prop)) continuous_const)
    (by fun_prop) divisor_pos

theorem shaft_ne (off : v ∉ S) (t : ℝ) : shaft v P t ≠ 0 := by
  refine div_ne_zero (sub_ne_zero.mpr ?_) (divisor_pos _)
  intro eq
  have h := Banks.in_path P (2*t-1)
  rw [eq] at h
  exact off (actual_drawing.mp h)

theorem shaft_early (v : Vertex V) {t : ℝ} (ht : t ≤ 1/2) :
    shaft v P t = 2 * (actual x - actual v) := by
  rw [shaft,max_eq_left ht,P.somePath.extend_of_le_zero (by linarith only [ht])]
  push_cast
  ring

theorem shaft_late (v : Vertex V) {t : ℝ} (ht : 1/2 ≤ t) :
    Fan.curve (actual v) (shaft v P) t = P.somePath.extend (2*t-1) := by
  have nz : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith only [ht])
  rw [Fan.curve,shaft,max_eq_right ht,mul_div_cancel₀ _ nz,add_sub_cancel]

theorem shaft_finish (v : Vertex V) :
    Fan.curve (actual v) (shaft v P) 1 = actual u := by
  rw [shaft_late P v (by norm_num : (1:ℝ)/2 ≤ 1),show (2:ℝ)*1-1=1 by norm_num,
    P.somePath.extend_one]

theorem shaft_mem (v : Vertex V) (t : ℝ) (ht : t ∈ seg) :
    Fan.curve (actual v) (shaft v P) t ∈ limb v x S := by
  rcases le_total t (1/2) with h|h
  · apply Or.inl
    rw [stroke_formula]
    refine ⟨2*t,⟨by linarith only [ht.1],by linarith only [h]⟩,?_⟩
    rw [linearStep,Fan.curve,shaft_early P v h]
    push_cast
    ring
  rw [shaft_late P v h]
  exact Or.inr (Banks.in_path P _)

theorem shaft_inside (j : (graph V).Joins e v x) (t : ℝ) (ht : t ∈ seg) :
    Fan.curve (actual v) (shaft v P) t ∈ closure (tileRegion V) :=
  limb_sub j _ (shaft_mem P v t ht)

theorem shaft_apart (Q : JoinedIn (drawing T) (actual y) (actual w))
    (j : (graph V).Joins e v x) (k : (graph V).Joins f v y)
    (hx : x ∈ S) (hy : y ∈ T) (ex : v ∉ S) (ey : v ∉ T) (off : Disjoint S T) :
    Apart (actual v) (shaft v P) (shaft v Q) := by
  intro r hr t ht pos eq
  have same : Fan.curve (actual v) (shaft v P) r = actual v :=
    limb_meet j k hx hy ex ey off ⟨shaft_mem P v r hr,eq.symm ▸ shaft_mem Q v t ht⟩
  rcases pos with a|b
  · exact mul_ne_zero (Complex.ofReal_ne_zero.mpr a.ne') (shaft_ne P ex r)
      (add_left_cancel (same.trans (add_zero _).symm))
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr b.ne') (shaft_ne Q ey t)
    (add_left_cancel ((eq.symm.trans same).trans (add_zero _).symm))

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex
