import KiwiLean.R412.CellHeight

/-!
# R412 §§6–7: independent coefficient array (T8)

One grid slot per edge and cell. A finite star reads only slots belonging
to its own edges; the other slots have no local channel. Reversal changes
the sign of the whole perturbation, never of an individual cell alone.
-/

set_option autoImplicit false
open Finset Function
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Perturbation

structure Cells (X Ω E : Type*) where
  D : PseudoMetricSpace X
  M : ℝ
  M_one : 1 ≤ M
  channel : Ω → Option E
  cell : Ω → Finset X
  scale : Ω → ℝ
  nn : ∀ s, 0 ≤ scale s
  forbidden : E → Finset X
  initial : X → E → ℝ
  sign : E → ℝ
  unit : ∀ e, |sign e| = 1

variable {X Ω E : Type*} {m : ℕ}

def draw (i : Fin m) : ℝ := (i.val:ℝ) / m

theorem draw_nn (i : Fin m) : 0 ≤ draw i := by unfold draw; positivity

theorem draw_le (i : Fin m) : draw i ≤ 1 := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast i.pos
  exact (div_le_iff₀ hm).mpr (by rw [one_mul]; exact_mod_cast i.isLt.le)

namespace Cells

variable [Fintype X] (C : Cells X Ω E)

def multiplier (x : X) (e : E) (s : Ω) :=
  if C.channel s = some e then
    height C.D (C.cell s) (C.forbidden e) (C.scale s/(8*C.M)) x else 0

omit [Fintype X] in
theorem cap_nn (s : Ω) : 0 ≤ C.scale s/(8*C.M) :=
  div_nonneg (C.nn s) (by linarith [C.M_one])

theorem multiplier_nn (x : X) (e : E) (s : Ω) : 0 ≤ C.multiplier x e s := by
  unfold multiplier
  split
  · exact height_nn C.D (C.cap_nn s) _ _ _
  · exact le_rfl

theorem multiplier_zero {x : X} {e : E} {s : Ω} (h : x ∉ C.cell s ∨ x ∈ C.forbidden e) :
    C.multiplier x e s = 0 := by
  unfold multiplier
  split
  · exact height_zero C.D (C.cap_nn s) h
  · rfl

variable [Fintype Ω]

def noise (x : X) (σ : Ω → Fin m) (e : E) := ∑ s, draw (σ s) * C.multiplier x e s

def scores (x : X) (σ : Ω → Fin m) (e : E) :=
  C.initial x e + C.sign e * C.noise x σ e

theorem forbidden_zero {x : X} {e : E} (h : x ∈ C.forbidden e) (σ : Ω → Fin m) :
    C.scores x σ e = C.initial x e := by
  have hh : C.noise x σ e = 0 := by
    refine sum_eq_zero ?_
    intro s _
    rw [C.multiplier_zero (Or.inr h),mul_zero]
  rw [scores,hh,mul_zero,add_zero]

/-- At most one cell per partition contributes at a point. -/
def overlap (L : ℝ) : Prop :=
  ∀ x e, ((univ.filter fun s => C.channel s = some e ∧ x ∈ C.cell s).card : ℝ) ≤ L

theorem noise_bound {L : ℝ} (h : C.overlap L) (x y : X) (σ : Ω → Fin m) (e : E) :
    C.noise x σ e - C.noise y σ e ≤ L * pdist C.D x y := by
  unfold noise
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ s, if C.channel s = some e ∧ x ∈ C.cell s then pdist C.D x y else 0 := by
      refine sum_le_sum ?_
      intro s _
      split
      · next hs =>
        rw [← mul_sub]
        have hh : C.multiplier x e s - C.multiplier y e s ≤ pdist C.D x y := by
          simp only [multiplier,hs.1,ite_true]
          exact height_change _ _ _ _ _ _
        exact le_trans (mul_le_mul_of_nonneg_left hh (draw_nn _))
          (mul_le_of_le_one_left (pdist_nn _ _ _) (draw_le _))
      · next hs =>
        have hz : C.multiplier x e s = 0 := by
          by_cases hc : C.channel s = some e
          · exact C.multiplier_zero (Or.inl (fun hx => hs ⟨hc,hx⟩))
          · simp [multiplier,hc]
        rw [hz,mul_zero,zero_sub]
        exact neg_nonpos.mpr (mul_nonneg (draw_nn _) (C.multiplier_nn _ _ _))
    _ ≤ _ := by
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (h x e) (pdist_nn _ _ _)

theorem score_lipschitz {L : ℝ} (h : C.overlap L) (x y : X) (σ : Ω → Fin m) (e : E) :
    |(C.scores x σ e - C.initial x e) - (C.scores y σ e - C.initial y e)| ≤
      L * pdist C.D x y := by
  rw [scores,scores,add_sub_cancel_left,add_sub_cancel_left,← mul_sub,abs_mul,C.unit,one_mul]
  exact abs_sub_le_iff.mpr ⟨C.noise_bound h _ _ _ _,
    by rw [pdist_sym C.D]; exact C.noise_bound h _ _ _ _⟩

variable [DecidableEq Ω]

theorem score_update (x : X) (σ : Ω → Fin m) (e : E) (s : Ω) (i j : Fin m) :
    C.scores x (update σ s j) e - C.scores x (update σ s i) e =
      C.sign e * ((draw j - draw i) * C.multiplier x e s) := by
  unfold scores noise
  rw [add_sub_add_left_eq_sub,← mul_sub,← sum_sub_distrib,sum_eq_single s]
  · rw [update_self,update_self,sub_mul]
  · intro f _ hf
    rw [update_of_ne hf,update_of_ne hf,sub_self]
  · simp

theorem outside_update {x : X} {s : Ω} (hx : x ∉ C.cell s) (σ : Ω → Fin m) (j : Fin m) :
    C.scores x (update σ s j) = C.scores x σ := by
  funext e
  have hh := C.score_update x σ e s (σ s) j
  rw [update_eq_self,C.multiplier_zero (Or.inl hx),mul_zero,mul_zero] at hh
  exact sub_eq_zero.mp hh

end Cells
end KiwiLean.R412.Perturbation
