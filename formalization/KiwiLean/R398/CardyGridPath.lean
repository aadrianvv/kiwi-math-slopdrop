import KiwiLean.R398.CardyGridSlope

/-!
# Comparing a lattice potential with an affine function near one sample

Telescoping takes place along axial edges only. The physical distance
and the error accumulated are controlled simultaneously, keeping the
entire path in the ball on which midpoint variation is available.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.SC.Grid

open KiwiLean.R404.Triangular MeasureTheory Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section


def taxi (x a : Site) : ℕ := (x.1-a.1).natAbs + (x.2-a.2).natAbs

def axial (x y : Site) : Prop :=
  y = x+east ∨ y = x+north ∨ x = y+east ∨ x = y+north

variable {x a y : Site}

theorem axial.adj (e : axial x y) : adjacent x y := by
  rcases e with rfl|rfl|rfl|rfl
  · exact east_adj _
  · exact north_adj _
  · exact adjacent_symm (east_adj _)
  · exact adjacent_symm (north_adj _)

theorem taxi_le (x a : Site) : (taxi x a:ℝ) ≤ 4*dist (center x) (center a) := by
  have cmp : taxi x a ≤ 2*siteRadius (x-a) := by
    simp only [taxi,siteRadius,Prod.fst_sub,Prod.snd_sub]
    omega
  have cast : (taxi x a:ℝ) ≤ 2*(siteRadius (x-a):ℝ) := by exact_mod_cast cmp
  rw [center_diff]
  linarith only [cast,(Crosscut.site_norm (x-a)).1]

theorem taxi_step (ne : x ≠ a) : ∃ y, axial x y ∧ taxi x a = taxi y a+1 := by
  rcases lt_trichotomy x.1 a.1 with h|h|h
  · exact ⟨x+east,Or.inl rfl,by simp [taxi,east];omega⟩
  · rcases lt_trichotomy x.2 a.2 with l|l|l
    · exact ⟨x+north,Or.inr (Or.inl rfl),by simp [taxi,north];omega⟩
    · exact (ne (Prod.ext h l)).elim
    · exact ⟨x-north,Or.inr (Or.inr (Or.inr (sub_add_cancel _ _).symm)),
        by simp [taxi,north];omega⟩
  · exact ⟨x-east,Or.inr (Or.inr (Or.inl (sub_add_cancel _ _).symm)),
      by simp [taxi,east];omega⟩

theorem telescope {R ε : ℝ} {w : ℂ} {Q : Site → ℂ}
    (big : 100 ≤ R) (near : dist w (center a) ≤ 1)
    (step : ∀ i j, dist (center i) w ≤ 9*R → dist (center j) w ≤ 9*R →
      axial i j → ‖Q i-Q j‖ ≤ ε) (len : (taxi x a:ℝ) ≤ 8*R) :
    dist (center x) w ≤ (taxi x a:ℝ)+1 ∧ ‖Q x-Q a‖ ≤ (taxi x a:ℝ)*ε := by
  generalize eq : taxi x a = n at *
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases same : x = a
    · subst x
      simp only [taxi,sub_self,Int.natAbs_zero,add_zero] at eq
      subst n
      simp [dist_comm,near]
    obtain ⟨y,e,sub⟩ := taxi_step same
    have yl : (taxi y a:ℝ)+1 = n := by exact_mod_cast sub.symm.trans eq
    obtain ⟨close,bound⟩ := ih (taxi y a) (by omega) (x := y) rfl (by linarith only [yl,len])
    have tri := dist_triangle (center x) (center y) w
    rw [unit_distance e.adj] at tri
    have here : dist (center x) w ≤ (n:ℝ)+1 := by linarith only [tri,close,yl]
    have b := step x y (by linarith only [here,len,big])
      (by linarith only [close,len,yl,big]) e
    refine ⟨here,(norm_sub_le_norm_sub_add_norm_sub _ (Q y) _).trans ?_⟩
    rw [← yl,add_mul,one_mul,add_comm _ ε]
    exact add_le_add b bound

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.SC.Grid
