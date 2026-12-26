import KiwiLean.S0009.SmoothEither
import KiwiLean.S0009.DriftPeak

/-! A good past has a modest global maximum and a much smaller
maximum near the final passage. Bad events involve at most two of
the three independent crossing segments. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory
open scoped Topology

namespace Tilt

def GoodPast (V : Tilt) (x : ℝ) (h : ℕ) :=
  {w | (∀ z, V.height w z < x-2) ∧
       ∀ z : ℤ, h*V.speed-4*x ≤ z*V.speed → V.height w z < x/3}

def BadLow (V : Tilt) (x : ℝ) (a : ℕ) :=
  {w | ∃ z : ℤ, z ≤ a ∧ x-2 ≤ V.height w z}

def BadHigh (V : Tilt) (x : ℝ) (a h : ℕ) :=
  {w | ∃ z : ℤ, a < z ∧ (x-2 ≤ V.height w z ∨
    (h*V.speed-4*x ≤ z*V.speed ∧ x/3 ≤ V.height w z))}

variable (V : Tilt)

lemma past_bad {a h : ℕ} {x : ℝ} (l : a*V.speed+4*x < h*V.speed) :
    (V.GoodPast x h)ᶜ ⊆ V.BadLow x a ∪ V.BadHigh x a h := by
  intro w hw
  change ¬ ((∀ z, V.height w z < x-2) ∧
    ∀ z : ℤ, h*V.speed-4*x ≤ z*V.speed → V.height w z < x/3) at hw
  rcases not_and_or.mp hw with b|b
  · push Not at b
    obtain ⟨z,hz⟩ := b
    exact (le_or_gt z (a:ℤ)).imp (fun u => ⟨z,u,hz⟩) (fun u => ⟨z,u,Or.inl hz⟩)
  push Not at b
  obtain ⟨z,p,hz⟩ := b
  have E : (a:ℤ) < z := by
    by_contra! e
    have H := mul_le_mul_of_nonneg_right (Int.cast_le.mpr e) V.speed_pos.le
    push_cast at H
    linarith
  exact Or.inr ⟨z,E,Or.inr ⟨p,hz⟩⟩

lemma low_split {x : ℝ} {a b : ℕ} {u : Word} (h : u ∈ pass ↑(a+b:ℕ)) (v : Word)
    (w : u++v ∈ V.BadLow x a) : u ∈ V.Peak (x-2) ∨ v ∈ Descends b := by
  obtain ⟨z,p,g⟩ := w
  unfold height at g
  rw [localCount_append,h.1] at g
  rcases Nat.eq_zero_or_pos (localCount v (z-↑(a+b:ℕ))) with e|e
  · rw [e,Nat.add_zero] at g
    exact Or.inl ⟨z,g⟩
  obtain ⟨r,hr,t,rfl⟩ := tick_split (k := 1) (S := {z-(↑(a+b:ℕ):ℤ)}) (w := v) e
  have E := (tick_one.mp hr).2
  obtain ⟨s,hs,d,rfl⟩ := crosses (w := r) (z := -↑b) (Or.inr ⟨by omega,by omega⟩)
  exact Or.inr ⟨s,hs,d++t,mem_univ _,by simp⟩

lemma high_split {x : ℝ} (p : 128 ≤ x) {a b N : ℕ} (width : 4*x ≤ N*V.speed)
    {u v : Word} (h : u ∈ pass a) (k : v ∈ pass b) (w : u++v ∈ V.BadHigh x a (a+b)) :
    v ∈ V.Peak (x-2) ∪ V.Crest (x/3) (b-N) N := by
  obtain ⟨z,e,g⟩ := w
  have F : localCount u z = 0 := Nat.eq_zero_of_not_pos fun r => e.not_ge (pass_ceiling h r)
  have D : V.height (u++v) z = V.height v (z-a) := by
    simp only [height,localCount_append,h.1,F,zero_add]
  rw [D] at g
  rcases g with r|⟨l,r⟩
  · exact Or.inl ⟨z-a,r⟩
  have E : 0 < localCount v (z-a) := by
    by_contra! q
    simp only [height,Nat.eq_zero_of_le_zero q,Nat.cast_zero,mul_zero] at r
    linarith
  have P := pass_ceiling k E
  have Q : (b:ℤ)-N ≤ z-a := by
    by_contra! t
    have H := mul_lt_mul_of_pos_right (Int.cast_lt.mpr t) V.speed_pos
    push_cast at H l
    linarith
  exact Or.inr ⟨z-a,⟨Q,by omega⟩,r⟩

end Tilt
end KiwiLean.S0009
