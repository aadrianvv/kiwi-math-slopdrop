import KiwiLean.R411.CollarPairs

/-! # Alternation to the right of a junction

Each differentiation passes a run of signs to the next derivative.
One sign is lost exactly when it can instead be sampled in the Taylor
jet at the junction. The last step uses slopes, so only a Lipschitz
top jet is needed.
-/
noncomputable section
namespace KiwiLean.R411.Collar
open Set

def Signs (F : ℝ → ℝ) (b L s : ℝ) (m : ℕ) :=
  ∃ x : ℕ → ℝ, (∀ i < m, x i ∈ Icc b L) ∧ (∀ i, i+1 < m → x i < x (i+1)) ∧
    ∀ i < m, 0 < s * (-1)^i * F (x i)

def Slopes (F : ℝ → ℝ) (b L s : ℝ) (m : ℕ) :=
  ∃ x : ℕ → ℝ, (∀ i ≤ m, x i ∈ Icc b L) ∧ (∀ i < m, x i < x (i+1)) ∧
    ∀ i < m, 0 < s * (-1)^i * (F (x (i+1)) - F (x i))

def CoeffSigns (C : ℕ → ℝ) (n : ℕ) (s : ℝ) (q : ℕ) :=
  ∃ j : ℕ → ℕ, (∀ i < q, j i < n) ∧ (∀ i, i+1 < q → j i < j (i+1)) ∧
    ∀ i < q, 0 < s * (-1)^i * C (j i)

variable {F : ℝ → ℝ} {b L s : ℝ} {m q n : ℕ} {C : ℕ → ℝ}

theorem Signs.slopes (h : Signs F b L s (m+1)) : Slopes F b L (-s) m := by
  obtain ⟨x,hm,ho,hs⟩ := h
  refine ⟨x,fun i hi => hm i (by omega),fun i hi => ho i (by omega),?_⟩
  intro i hi
  have ha := hs i (by omega)
  have hb := hs (i+1) (by omega)
  rw [pow_succ] at hb
  linarith only [ha,hb]

theorem Signs.prepend (h : Signs F b L s (m+1)) (hb : s*F b ≤ 0) :
    Slopes F b L s (m+1) := by
  obtain ⟨x,hm,ho,hs⟩ := h
  let y (i : ℕ) : ℝ := Nat.casesOn i b x
  have hx := hm 0 (by omega)
  have hp := hs 0 (by omega)
  simp only [pow_zero,mul_one] at hp
  refine ⟨y,?_,?_,?_⟩
  · intro i hi
    cases i with
    | zero => exact ⟨le_rfl,hx.1.trans hx.2⟩
    | succ i => exact hm i (by omega)
  · intro i hi
    cases i with
    | zero =>
      refine lt_of_le_of_ne hx.1 ?_
      intro he
      change b = x 0 at he
      rw [←he] at hp
      exact hp.not_ge hb
    | succ i => exact ho i (by omega)
  · intro i hi
    cases i with
    | zero =>
      change 0 < s * (-1:ℝ)^0 * (F (x 0)-F b)
      rw [pow_zero,mul_one]
      linarith
    | succ i =>
      change 0 < s * (-1:ℝ)^(i+1) * (F (x (i+1))-F (x i))
      have ha := hs i (by omega)
      have hd := hs (i+1) (by omega)
      rw [pow_succ] at hd ⊢
      linarith only [ha,hd]

theorem Slopes.signs (h : Slopes F b L s m) (hf : Differentiable ℝ F) :
    Signs (deriv F) b L s m := by
  obtain ⟨x,hm,ho,hs⟩ := h
  have he (i : ℕ) : ∃ t, i < m → t ∈ Ioo (x i) (x (i+1)) ∧ 0 < s*(-1)^i*deriv F t := by
    by_cases hi : i < m
    · obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope F (ho i hi) hf.continuous.continuousOn
        hf.differentiableOn
      refine ⟨t,fun _ => ⟨ht,?_⟩⟩
      rw [he,←mul_div_assoc]
      exact div_pos (hs i hi) (sub_pos.mpr (ho i hi))
    · exact ⟨0,fun h => (hi h).elim⟩
  choose t ht using he
  refine ⟨t,?_,?_,fun i hi => (ht i hi).2⟩
  · intro i hi
    exact ⟨(hm i hi.le).1.trans (ht i hi).1.1.le,
      (ht i hi).1.2.le.trans (hm (i+1) hi).2⟩
  · intro i hi
    exact (ht i (by omega)).1.2.trans (ht (i+1) hi).1.1

theorem Slopes.last (h : Slopes F b L s (q+1+m)) :
    Slopes F b L (-(s*(-1)^(q+1))) (m+1) := by
  obtain ⟨x,hm,ho,hs⟩ := h
  refine ⟨fun i => x (q+i),fun i hi => hm _ (by omega),fun i hi => ho _ (by omega),?_⟩
  intro i hi
  have hh := hs (q+i) (by omega)
  rw [pow_add] at hh
  rw [pow_succ]
  simp only [←Nat.add_assoc]
  linarith only [hh]

theorem CoeffSigns.zero (C : ℕ → ℝ) (n : ℕ) (s : ℝ) : CoeffSigns C n s 0 :=
  ⟨id,by simp,by simp,by simp⟩

theorem CoeffSigns.skip (h : CoeffSigns (fun i => C (i+1)) n s q) :
    CoeffSigns C (n+1) s q := by
  obtain ⟨j,hj,ho,hs⟩ := h
  exact ⟨fun i => j i + 1,fun i hi => Nat.succ_lt_succ (hj i hi),
    fun i hi => Nat.succ_lt_succ (ho i hi),hs⟩

theorem CoeffSigns.cons (h : CoeffSigns (fun i => C (i+1)) n (-s) q) (hp : 0 < s*C 0) :
    CoeffSigns C (n+1) s (q+1) := by
  obtain ⟨j,hj,ho,hs⟩ := h
  refine ⟨fun i => Nat.casesOn i 0 (fun k => j k + 1),?_,?_,?_⟩
  · intro i hi
    cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ i => exact Nat.succ_lt_succ (hj i (by omega))
  · intro i hi
    cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ i => exact Nat.succ_lt_succ (ho i (by omega))
  · intro i hi
    cases i with
    | zero => simpa
    | succ i =>
      change 0 < s * (-1:ℝ)^(i+1) * C (j i+1)
      rw [pow_succ]
      linarith only [hs i (by omega)]

#print axioms Slopes.signs
#print axioms Signs.prepend
end KiwiLean.R411.Collar
