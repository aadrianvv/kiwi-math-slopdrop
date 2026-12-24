import KiwiLean.R412.StarCharts

/-!
# R412 §§1–2: separating spreads and choosing first passages

There are more geometric intervals than edges. After choosing an empty
interval, every long edge has sufficient spread for ten candidate levels.
Use one block of five levels, choosing the half farthest from the second
endpoint's graph distance. This removes any sorting of deleted levels.
-/

set_option autoImplicit false
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Markers

variable {F D J : ℝ} {N : ℕ}

theorem spread_gap {E : Type*} [Fintype E] {h : ℕ} (hE : Fintype.card E ≤ h)
    (spread : E → ℝ) (hF : 1 ≤ F) (hD : 0 ≤ D) :
    ∃ i ≤ h, ∀ e, spread e ≤ F^i*D ∨ F*(F^i*D) < spread e := by
  by_contra! hbad
  choose e he using fun i : Fin (h+1) => hbad i.val (by omega)
  have different (i j : Fin (h+1)) (hij : i < j) : e i ≠ e j := by
    intro heq
    have hu := (he i).2
    rw [heq,← mul_assoc,← pow_succ'] at hu
    have h₁ := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hF (show i.val+1 ≤ j.val from hij)) hD
    exact (he j).1.not_ge (hu.trans h₁)
  have hi : Function.Injective e := by
    intro i j hh
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim (different _ _ h hh)
    · exact h
    · exact False.elim (different _ _ h hh.symm)
  have hc := Fintype.card_le_of_injective e hi
  rw [Fintype.card_fin] at hc
  omega

theorem first_passage (f : ℕ → ℝ) {a ε : ℝ} (h₀ : f 0 < a) (hN : a ≤ f N)
    (hs : ∀ i < N, f (i+1) ≤ f i + ε) :
    ∃ i, 0 < i ∧ i ≤ N ∧ a ≤ f i ∧ f i < a+ε ∧ ∀ j < i, f j < a := by
  have he : ∃ i, a ≤ f i := ⟨N,hN⟩
  let i := Nat.find he
  have hi : i ≤ N := Nat.find_min' he hN
  have hf : a ≤ f i := Nat.find_spec he
  have hp : 0 < i := Nat.pos_of_ne_zero (fun hh => h₀.not_ge (hh ▸ hf))
  have hm (j : ℕ) (hj : j < i) : f j < a := lt_of_not_ge (Nat.find_min he hj)
  refine ⟨i,hp,hi,hf,?_,hm⟩
  have h := hs (i-1) (by omega)
  rw [Nat.sub_add_cancel hp] at h
  linarith [hm (i-1) (by omega)]

def target (J T : ℝ) (i : Fin 5) :=
  i.val * (100000*J) + if T < 550000*J then 600000*J else 100000*J

theorem target_range (hJ : 0 < J) (T : ℝ) (i : Fin 5) :
    100000*J ≤ target J T i ∧ target J T i ≤ 1000000*J ∧
      (T+50000*J ≤ target J T i ∨ target J T i+50000*J ≤ T) := by
  have hi : (i.val:ℝ) ≤ 4 := by exact_mod_cast (show i.val ≤ 4 by omega)
  have hh := mul_le_mul_of_nonneg_right hi hJ.le
  have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) i.val) hJ.le
  unfold target
  split
  · exact ⟨by linarith,by linarith,Or.inl (by linarith)⟩
  · exact ⟨by linarith,by linarith,Or.inr (by linarith)⟩

theorem target_gap (hJ : 0 < J) (T : ℝ) {i j : Fin 5} (hij : i < j) :
    target J T i + 100000*J ≤ target J T j := by
  have hh : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from hij)
  unfold target
  linarith [mul_le_mul_of_nonneg_right hh hJ.le]

/-- First passages are in traversal order even if f fluctuates. -/
theorem five_levels (f : ℕ → ℝ) (T : ℝ) (hD : 0 < D) (hJ : D ≤ J)
    (h₀ : f 0 = 0) (hN : 1000000*J ≤ f N) (hs : ∀ i < N, f (i+1) ≤ f i + 3*D) :
    ∃ k : Fin 5 → ℕ, StrictMono k ∧ (∀ i, 0 < k i ∧ k i ≤ N) ∧
      (∀ i, 1000*J < f (k i) ∧ 1000*J < |f (k i)-T|) ∧
      ∀ i j, i < j → f (k i)+1000*J < f (k j) := by
  have hj := hD.trans_le hJ
  have hr := target_range hj T
  choose k hk using fun i => first_passage f (a := target J T i)
    (by linarith [(hr i).1]) ((hr i).2.1.trans hN) hs
  have hgap (i j : Fin 5) (hij : i < j) : f (k i)+1000*J < target J T j := by
    linarith [(hk i).2.2.2.1,target_gap hj T hij]
  refine ⟨k,?_,fun i => ⟨(hk i).1,(hk i).2.1⟩,?_,?_⟩
  · intro i j hij
    by_contra! hh
    rcases hh.eq_or_lt with he|hl
    · have h := (hk j).2.2.1
      rw [he] at h
      linarith [hgap i j hij]
    · linarith [(hk i).2.2.2.2 _ hl,(hk j).2.2.1,target_gap hj T hij]
  · intro i
    have hlo := (hk i).2.2.1
    have hhi := (hk i).2.2.2.1
    refine ⟨by linarith [(hr i).1],?_⟩
    rcases (hr i).2.2 with h|h
    · exact lt_of_lt_of_le (by linarith) (le_abs_self _)
    · exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
  · exact fun i j h => (hgap i j h).trans_le (hk j).2.2.1

end KiwiLean.R412.Markers
