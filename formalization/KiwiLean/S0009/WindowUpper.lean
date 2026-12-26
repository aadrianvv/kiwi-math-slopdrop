import KiwiLean.S0009.WindowEvents
import KiwiLean.S0009.StoppedSmoothing

/-! A favourite beyond the threshold, even if observed strictly
before the terminal horizon, forces a contest between the first
crossing and the final killed continuation. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory ProbabilityTheory
open scoped Topology

lemma pass_hits_once {n : ℕ} (p : 0 < n) {w : Word} (h : w ∈ pass n)
    {z : ℤ} (l : (n:ℤ) ≤ z) : localCount w z ≤ 1 := by
  rcases Nat.eq_zero_or_pos (localCount w z) with e|e
  · omega
  obtain rfl := l.antisymm (pass_ceiling h e)
  rw [pass_tick (by omega : (n:ℤ) ≠ 0)] at h
  exact le_of_eq h.1

namespace Tilt
variable (V : Tilt)

lemma peak_contest {a b n : ℕ} (p : 0 < a) {u : ℝ} (q : ∀ z : ℤ, u ≤ z → (↑(a+b:ℕ):ℤ) ≤ z)
    (w : Word) (hw : w ∈ pass a) (v : Word) (hv : v ∈ pass b) (t : Word)
    (hit : w++v++t ∈ MaxWord n u) : (w,t) ∈ V.Contest := by
  have E : w++v ∈ pass ↑(a+b:ℕ) := by
    rw [Nat.cast_add,pass_add (Or.inl ⟨Int.natCast_nonneg _,Int.natCast_nonneg _⟩)]
    exact ⟨w,hw,v,hv,rfl⟩
  have L : (w++v++t).length = n := hit.1
  obtain ⟨r,hr,d,e,path,m,i,hi,f,z,g,G⟩ := word_crossing hit (by omega : 0 < a+b) q
  have H := (pass_stop _).unique hr E e
  have W : w.length ≤ i := by rw [H,List.length_append] at f;omega
  intro y
  have Z : 0 < z := by omega
  have A : localCount w y ≤ visits path w.length y := by
    rw [m.left.left.count_eq]
    omega
  have B := (((A.trans (visits_mono path W y)).trans (G y)).trans (visits_mono path hi z))
  rw [←L,m.count_eq,ite_eq_right Z.ne',add_zero,localCount_append] at B
  have C : localCount w y ≤ localCount t (z-tip (w++v))+1 := by
    have := pass_hits_once (by omega) E g
    omega
  refine ⟨z-tip (w++v),?_⟩
  have D := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr C) V.speed_pos.le
  rw [Nat.cast_add,Nat.cast_one] at D
  change V.speed*localCount w y ≤ V.speed*localCount t _ + 1
  linarith [V.speed_lt]

theorem maximum_upper {μ : Measure Path} [IsProbabilityMeasure μ] (S : Simple μ)
    (m n : ℕ) {a b N : ℕ} {u t : ℝ} (s : V.Smooth b t)
    (p : 0 < a) (g : 4*(N+128:ℝ) ≤ a*V.speed) (q : V.speed*(N+128:ℝ) ≤ 1/8)
    (k : a*V.speed*charge N ≤ 1)
    (r : ∀ z : ℤ, u ≤ z → (↑(a+b:ℕ):ℤ) ≤ z) :
    μ.real {w | shift w m ∈ MaxHit n u} ≤
      V.fee (a+b) n * (t * (contestConstant/(a*V.speed))) :=
  (S.max_words m n u).trans (V.fair_upper s p g q k inter_subset_left
    (max_covered (by omega) r) (V.peak_contest p r))

end Tilt
end KiwiLean.S0009
