import KiwiLean.S0003.WindowLeft
import KiwiLean.S0003.WindowFinite

/-! Scale-local inputs for the moment theorem. The same right-hand net
gives both cover-time finiteness and the exponential upper tail. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.Tail
open Set Filter Real MeasureTheory

variable {Ω M : Type*} [PseudoMetricSpace M] [MeasurableSpace Ω]

def Upper (α : Type*) (P : Measure Ω) (X : Ω → ℝ → M) (d : ℕ) (A r a C : ℝ) :=
  ∃ (s : Finset α) (z : α → M) (ρ ε D K H : ℝ),
    (∀ y : M, ∃ i ∈ s, dist y (z i)+ρ < r) ∧ ε ≤ 1/2 ∧ ε * center d A r ≤ D ∧
    0 ≤ K ∧ (s.card : ℝ) ≤ H * exp (center d A r) ∧ H * K * exp D ≤ C ∧
    ∀ t > 0, ∀ i ∈ s, P.real (vacancy X ((center d A r + t)/a) ρ (z i)) ≤
      K * exp (-((center d A r + t)*(1-ε)))

def Lower (α : Type*) (P : Measure Ω) (X : Ω → ℝ → M) (d : ℕ) (A r a C t δ : ℝ) :=
  ∃ (s : Finset α) (z : α → M) (V : α → Set Ω) (near : α → α → Prop)
    (_dec : DecidableRel near) (D k : ℝ),
    (∀ i, V i = vacancy X ((center d A r - t/2) / a) r (z i)) ∧
    (∀ i, MeasurableSet (V i)) ∧ 0 ≤ δ ∧
    (∀ i ∈ s, (∑ j ∈ s with near i j, P.real (V i ∩ V j)) ≤ D * P.real (V i)) ∧
    (∀ i ∈ s, ∀ j ∈ s, ¬near i j →
      P.real (V i ∩ V j) ≤ (1+δ) * P.real (V i) * P.real (V j)) ∧
    0 ≤ D ∧ 0 < k ∧ D / k ≤ C ∧ k * exp (t/2) ≤ ∑ i ∈ s, P.real (V i)

variable {α : Type*} {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ → M}
  {a r A C t δ : ℝ} {d : ℕ}

theorem Upper.bounds (h : Upper α P X d A r a C)
    (strict : Bool) (ha : 0 < a) (hb : 0 ≤ center d A r) :
    (∀ᵐ w ∂P, (times X r strict w).Nonempty) ∧
    ∀ t > 0, P.real {w | t < fluctuation d A X r a strict w} ≤ C * exp (-(1/2*t)) := by
  obtain ⟨_,z,_,_,_,_,_,net,e,loss,k,size,c,single⟩ := h
  refine ⟨finite_of_net strict ha hb z net e loss k size single,?_⟩
  intro t ht
  rw [show 1/2*t = t/2 by ring]
  exact (right_of_net strict ha ht hb z net e loss k size (single t ht)).trans
    (mul_le_mul_of_nonneg_right c (exp_pos _).le)

theorem Lower.bound (h : Lower α P X d A r a C t δ)
    (strict : Bool) (ha : 0 < a) (ht : 0 < t)
    (finite : ∀ᵐ w ∂P, (times X r strict w).Nonempty) :
    P.real {w | fluctuation d A X r a strict w ≤ -t} ≤ C * exp (-(1/2*t)) + δ := by
  obtain ⟨_,z,_,near,dec,_,_,vac,m,hd,close,far,hD,hk,c,hm⟩ := h
  rw [show 1/2*t = t/2 by ring]
  exact (left_of_pairs strict ha ht finite z vac m near hd close far hD hk hm).trans
    (add_le_add (mul_le_mul_of_nonneg_right c (exp_pos _).le) le_rfl)

end KiwiLean.S0003.Tail
