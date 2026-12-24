import KiwiLean.S0005.CutCanonical

/-! # Record points with the preceding path in a wedge

The transverse coordinate of such a record is a Lipschitz function of
the record level. Closed inequalities allow compact projection over
the possible times. -/
noncomputable section
namespace KiwiLean.S0005.Ends
open Set MeasureTheory
set_option autoImplicit false

def wedge (K : ℝ) (z : ℂ) : Prop := 0 ≤ z.re ∧ |z.im| ≤ K*z.re

def record (K : ℝ) (f : PathSpace) (t : unitInterval) : Prop :=
  ∀ u, u ≤ t → wedge K (f u-f t)

def levels (K : ℝ) (f : PathSpace) : Set ℝ :=
  {x | ∃ t, record K f t ∧ (f t).re = x}

def collision (K : ℝ) (p : PathSpace × PathSpace) (z : ℂ) : Prop :=
  ∃ t u, record K p.1 t ∧ record K p.2 u ∧ p.1 t - p.2 u = z

variable {X : Type*} [TopologicalSpace X] {K : ℝ} {f : PathSpace} {t u : unitInterval}

theorem wedge_closed {g : X → ℂ} (h : Continuous g) :
    IsClosed {x | wedge K (g x)} :=
  (isClosed_le continuous_const (Complex.continuous_re.comp h)).inter
    (isClosed_le (Complex.continuous_im.comp h).abs
      (continuous_const.mul (Complex.continuous_re.comp h)))

theorem record_closed {g : X → PathSpace} {v : X → unitInterval}
    (h : Continuous g) (m : Continuous v) :
    IsClosed {x | record K (g x) (v x)} := by
  have eq : {x | record K (g x) (v x)} =
      ⋂ u : unitInterval, {x | wedge K (g x (min u (v x)) - g x (v x))} := by
    ext x
    rw [mem_iInter]
    exact ⟨fun p u => p _ (min_le_right ..),
      fun p u l => by simpa only [mem_ofPred_eq,min_eq_left l] using p u⟩
  rw [eq]
  exact isClosed_iInter fun _ => wedge_closed (by fun_prop)

theorem levels_closed (K : ℝ) :
    IsClosed {p : PathSpace × ℝ | p.2 ∈ levels K p.1} := by
  let S := {p : (PathSpace × ℝ) × unitInterval |
    record K p.1.1 p.2 ∧ (p.1.1 p.2).re = p.1.2}
  have c : IsClosed S := (record_closed (continuous_fst.fst) continuous_snd).inter
    (isClosed_eq (by fun_prop) (by fun_prop))
  convert isClosedMap_fst_of_compactSpace S c using 1
  ext p
  simp [S,levels]

theorem collision_closed (K : ℝ) :
    IsClosed {p : (PathSpace × PathSpace) × ℂ | collision K p.1 p.2} := by
  let S := {p : ((PathSpace × PathSpace) × ℂ) × (unitInterval × unitInterval) |
    record K p.1.1.1 p.2.1 ∧ record K p.1.1.2 p.2.2 ∧
      p.1.1.1 p.2.1 - p.1.1.2 p.2.2 = p.1.2}
  have c : IsClosed S := (record_closed (continuous_fst.fst.fst) continuous_snd.fst).inter
    ((record_closed (continuous_fst.fst.snd) continuous_snd.snd).inter
      (isClosed_eq (by fun_prop) (by fun_prop)))
  convert isClosedMap_fst_of_compactSpace S c using 1
  ext p
  simp [S,collision]

theorem record_slope (p : record K f t) (q : record K f u) :
    |(f t).im - (f u).im| ≤ K * |(f t).re - (f u).re| := by
  rcases le_total t u with l | l
  · have ⟨h,b⟩ := q _ l
    rw [abs_of_nonneg (show 0 ≤ (f t).re-(f u).re from h)]
    exact b
  rw [abs_sub_comm,abs_sub_comm (f t).re]
  have ⟨h,b⟩ := p _ l
  rw [abs_of_nonneg (show 0 ≤ (f u).re-(f t).re from h)]
  exact b

open scoped Classical in
def ordinate (K : ℝ) (f : PathSpace) (x : ℝ) :=
  if h : x ∈ levels K f then (f h.choose).im else 0

theorem ordinate_at (p : record K f t) :
    ordinate K f (f t).re = (f t).im := by
  have h : (f t).re ∈ levels K f := ⟨t,p,rfl⟩
  have s := record_slope h.choose_spec.1 p
  rw [h.choose_spec.2,sub_self,abs_zero,mul_zero] at s
  rw [ordinate,dite_eq_left h]
  exact sub_eq_zero.mp (abs_nonpos_iff.mp s)

theorem ordinate_diff {x y : ℝ} (px : x ∈ levels K f) (py : y ∈ levels K f) :
    |ordinate K f x - ordinate K f y| ≤ K * |x-y| := by
  obtain ⟨u,hu,rfl⟩ := px
  obtain ⟨v,hv,rfl⟩ := py
  rw [ordinate_at hu,ordinate_at hv]
  exact record_slope hu hv

#print axioms record_slope
#print axioms collision_closed
end KiwiLean.S0005.Ends
