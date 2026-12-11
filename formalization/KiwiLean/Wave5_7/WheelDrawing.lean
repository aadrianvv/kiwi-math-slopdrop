import KiwiLean.Wave5_7.BoundaryCycle
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace KiwiLean.Wave5_7
open SimpleGraph

abbrev Plane := ℝ × ℝ

def wheelSpan (d : ℕ) : ℝ := (8*d : ℕ) - 2

def wheelY {d : ℕ} (i : Fin (8*d)) : ℝ := 2*(i.val : ℝ) - wheelSpan d

noncomputable def rimPoint {d : ℕ} (i : Fin (8*d)) : Plane :=
  if i.val+1 = 8*d then (-1,0) else (1,wheelY i)

def dil (t : ℝ) (p : Plane) : Plane := (t*p.1,t*p.2)

noncomputable def wheelPoint {d : ℕ} : WheelV d → Plane
  | .inl _ => (0,0)
  | .inr (i,q) => dil ((q.val+1:ℝ)/(d:ℝ)) (rimPoint i)

noncomputable def triangleLower (m : ℝ) (p : Plane) : ℝ := m*(p.1+1)/2 + p.2
noncomputable def triangleUpper (m : ℝ) (p : Plane) : ℝ := m*(p.1+1)/2 - p.2
def triangleRight (p : Plane) : ℝ := 1-p.1

def triangleClosed (m : ℝ) (p : Plane) : Prop :=
  0 ≤ triangleRight p ∧ 0 ≤ triangleLower m p ∧ 0 ≤ triangleUpper m p

def triangleOpen (m : ℝ) (p : Plane) : Prop :=
  0 < triangleRight p ∧ 0 < triangleLower m p ∧ 0 < triangleUpper m p

def triangleBorder (m : ℝ) (p : Plane) : Prop :=
  triangleClosed m p ∧ ¬ triangleOpen m p

def lerp (t : ℝ) (p q : Plane) : Plane :=
  ((1-t)*p.1+t*q.1, (1-t)*p.2+t*q.2)

def OpenSegment (p q r : Plane) : Prop := ∃ t : ℝ, 0 < t ∧ t < 1 ∧ lerp t p q = r

theorem lerp_swap (t : ℝ) (p q : Plane) : lerp (1-t) q p = lerp t p q := by
  apply Prod.ext <;> simp only [lerp] <;> ring

theorem openSegment_swap {p q r : Plane} : OpenSegment p q r ↔ OpenSegment q p r := by
  have H (a b : Plane) : OpenSegment a b r → OpenSegment b a r := by
    rintro ⟨t,ht,ht',he⟩
    exact ⟨1-t,by linarith,by linarith,(lerp_swap t a b).trans he⟩
  exact ⟨H p q,H q p⟩

theorem lerp_dil (t a b : ℝ) (p : Plane) :
    lerp t (dil a p) (dil b p) = dil ((1-t)*a+t*b) p := by
  apply Prod.ext <;> simp only [lerp,dil] <;> ring

theorem wheelSpan_pos {d : ℕ} (hd : 0 < d) : 0 < wheelSpan d := by
  unfold wheelSpan
  have h : (2 : ℝ) < ((8*d : ℕ) : ℝ) := by exact_mod_cast (show 2 < 8*d by omega)
  linarith

theorem wheelY_bounded {d : ℕ} {i : Fin (8*d)} (hi : i.val+1 < 8*d) :
    -(wheelSpan d) ≤ wheelY i ∧ wheelY i ≤ wheelSpan d := by
  have h : (i.val : ℝ) ≤ ((8*d : ℕ) : ℝ)-2 := by
    have H : ((i.val+2 : ℕ) : ℝ) ≤ ((8*d : ℕ) : ℝ) := by exact_mod_cast (show i.val+2 ≤ 8*d by omega)
    push_cast at H ⊢
    linarith
  have h0 : (0 : ℝ) ≤ i.val := by positivity
  unfold wheelY wheelSpan at *
  constructor <;> linarith

theorem rimPoint_border {d : ℕ} (i : Fin (8*d)) :
    triangleBorder (wheelSpan d) (rimPoint i) := by
  by_cases hi : i.val+1 = 8*d
  · simp [rimPoint,hi,triangleBorder,triangleClosed,triangleOpen,triangleRight,triangleLower,triangleUpper]
  · have hi' : i.val+1 < 8*d := by have := i.isLt; omega
    obtain ⟨h₁,h₂⟩ := wheelY_bounded hi'
    simp only [rimPoint,hi,ite_false,triangleBorder,triangleClosed,triangleOpen,
      triangleRight,triangleLower,triangleUpper,sub_self,le_refl,lt_self_iff_false,
      true_and,false_and,not_false_eq_true,and_true]
    constructor <;> linarith

theorem triangle_dil_interior {m : ℝ} (hm : 0 < m) {p : Plane} (hp : triangleClosed m p)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) : triangleOpen m (dil t p) := by
  obtain ⟨hR,hL,hU⟩ := hp
  have hLR : 0 ≤ t*triangleRight p := mul_nonneg ht hR
  have hLL : 0 ≤ t*triangleLower m p := mul_nonneg ht hL
  have hLU : 0 ≤ t*triangleUpper m p := mul_nonneg ht hU
  have hp0 : 0 < (1-t)*m := mul_pos (by linarith) hm
  simp only [triangleRight,triangleLower,triangleUpper] at hLR hLL hLU
  unfold triangleOpen triangleRight triangleLower triangleUpper dil
  dsimp only
  exact ⟨by linarith [hLR], by linarith [hLL], by linarith [hLU]⟩

theorem wheelRadius_injective {d : ℕ} {i j : Fin (8*d)}
    {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    (h : dil t (rimPoint i) = dil u (rimPoint j)) : i = j ∧ t = u := by
  have hX := congrArg Prod.fst h
  have hY := congrArg Prod.snd h
  by_cases hi : i.val+1 = 8*d <;> by_cases hj : j.val+1 = 8*d
  all_goals simp only [rimPoint,hi,hj,ite_true,ite_false,dil,mul_one,mul_neg,neg_inj] at hX
  · refine ⟨Fin.ext (by omega),hX⟩
  · linarith
  · linarith
  · subst u
    simp only [rimPoint,hi,hj,ite_false,dil] at hY
    have he := (mul_left_cancel₀ (ne_of_gt ht) hY)
    have hV : (i.val : ℝ) = j.val := by unfold wheelY at he; linarith
    exact ⟨Fin.ext (by exact_mod_cast hV),rfl⟩

theorem wheelPoint_injective {d : ℕ} (hd : 0 < d) :
    Function.Injective (wheelPoint (d:=d)) := by
  have hD : (0 : ℝ) < d := by exact_mod_cast hd
  have hP (q : Fin d) : 0 < (q.val+1:ℝ)/(d:ℝ) :=
    div_pos (by positivity) hD
  have hn (i : Fin (8*d)) (q : Fin d) : (0,0) ≠ dil ((q.val+1:ℝ)/(d:ℝ)) (rimPoint i) := by
    intro h
    have H := congrArg Prod.fst h
    have hp := hP q
    by_cases hi : i.val+1 = 8*d
    all_goals simp only [rimPoint,hi,ite_true,ite_false,dil,mul_one,mul_neg] at H
    all_goals linarith
  rintro (a | ⟨i,q⟩) (b | ⟨j,r⟩) h
  · cases a; cases b; rfl
  · exact (hn j r h).elim
  · exact (hn i q h.symm).elim
  · obtain ⟨hi,hq⟩ := wheelRadius_injective (hP q) (hP r) h
    have H := (div_left_inj' (ne_of_gt hD)).mp hq
    have he : (q.val : ℝ) = r.val := by linarith
    exact congrArg Sum.inr (Prod.ext hi (Fin.ext (by exact_mod_cast he)))

end KiwiLean.Wave5_7
