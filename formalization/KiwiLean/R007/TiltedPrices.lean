import KiwiLean.R007.CoordinateSpread

/-! # Exact-size prices with arbitrary nonnegative weights on other sites -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Pressure
open Filter Finset Real SideCLT
open scoped Classical

def signal (M : ℝ) (i : ℕ) (u : DurfeeCode) :=
  (weightX i (flip u) - weightX i u) / M

theorem signal_val (M : ℝ) (i : ℕ) (u : DurfeeCode) :
    signal M i u = (i+1:ℝ) * (contrastAt i u:ℝ) / M := by
  simp [signal,weightX,contrastAt,mul_sub]

theorem signal_flip (M : ℝ) (i : ℕ) (u : DurfeeCode) :
    signal M i (flip u) = -signal M i u := by
  unfold signal
  rw [show flip (flip u) = u by rfl]
  ring

def Ignores (i : ℕ) (F : DurfeeCode → ℝ) :=
  ∀ u v : DurfeeCode, u.d = v.d →
    (∀ j, j ≠ i → contrastAt j u = contrastAt j v) → F u = F v

def charge (n : ℕ) (F : DurfeeCode → ℝ) := ∑ u : atArea n, F u.val

structure Paid (M P : ℝ) (F : DurfeeCode → ℝ) : Prop where
  mp : 0 < M
  pp : 0 ≤ P
  pos : ∀ u, 0 ≤ F u
  symm : ∀ u, F (flip u) = F u
  price : ∀ n : ℕ, charge n F ≤ P * exp (n/M)

theorem initial {C : ℝ} {n : ℕ} (hc : 0 < C) (h : PriceAt n C) :
    Paid (temperature n) (C * partCount n * exp (-(n:ℝ)/temperature n)) (fun _ => 1) := by
  have hp := partCount_pos n
  refine ⟨temperature_pos n,by positivity,fun _ => zero_le_one,fun _ => rfl,?_⟩
  intro m
  rw [charge,sum_const,card_univ,nsmul_eq_mul,mul_one,area_count_eq,mul_assoc _ (exp _),← exp_add]
  exact (h m).trans_eq (by ring_nf)

theorem subcharge {n : ℕ} (F : DurfeeCode → ℝ) (p : atArea n → Prop) :
    (∑ u, F u.val * yes (p u)) = ∑ u : {u // p u}, F u.val.val := by
  rw [← Fintype.sum_subtype_add_sum_subtype p]
  have h1 (u : {u // p u}) : yes (p u.val) = 1 := yes_true u.property
  have h2 (u : {u // ¬ p u}) : yes (p u.val) = 0 := yes_false u.property
  simp [h1,h2]

theorem transfer {M P : ℝ} {F : DurfeeCode → ℝ} (h : Paid M P F) {n : ℕ}
    {α : Type} [Fintype α] (f : α → atArea n) (hf : Function.Injective f) :
    (∑ a, F (f a).val) ≤ P * exp (n/M) := by
  apply le_trans _ (h.price n)
  unfold charge
  rw [← sum_image (f:=fun a : atArea n => F a.val) hf.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => h.pos _)

private theorem ignores_chop {i : ℕ} {F : DurfeeCode → ℝ} (h : Ignores i F)
    (u : DurfeeCode) (t : ℕ) : F (chop i t u) = F u := by
  by_cases hi : i < u.d
  · rw [chop,dite_eq_left hi]
    refine h _ _ ?_ ?_
    · rfl
    intro j hj
    by_cases hj' : j < u.d
    · have hne : (⟨j,hj'⟩ : Fin u.d) ≠ ⟨i,hi⟩ := fun e => hj (congrArg Fin.val e)
      simp [contrastAt,countX,flip,hj',dec,hne]
    simp [contrastAt,countX,flip,hj']
  simp [chop,hi]

theorem weighted_tail {M P : ℝ} {F : DurfeeCode → ℝ} (h : Paid M P F)
    {i : ℕ} (hi : Ignores i F) (n j : ℕ) :
    (∑ u : atArea n, F u.val * yes ((j:ℝ)*M ≤ weightX i u.val)) ≤
      P * exp (n/M) * exp (-(j:ℝ)) := by
  rw [subcharge]
  let A := {u : atArea n // (j:ℝ)*M ≤ weightX i u.val}
  let t := ⌈(j:ℝ)*M / ((i:ℝ)+1)⌉₊
  let k := (i+1)*t
  have hp : 0 < (i:ℝ)+1 := by positivity
  have ht (u : A) : t ≤ countX i u.val.val := Nat.ceil_le.mpr
    ((div_le_iff₀ hp).mpr (by rw [mul_comm _ ((i:ℝ)+1)]; exact u.property))
  have he (u : A) : (chop i t u.val.val).area + k = n :=
    (chop_eq _ (ht u)).1.trans u.val.property
  have hm := h.mp
  have hn := h.pp
  by_cases ha : Nonempty A
  · let f : A → atArea (n-k) := fun u => ⟨chop i t u.val.val, show (chop i t u.val.val).area = n-k by
      have := he u
      omega⟩
    have inj : Function.Injective f := by
      intro u v huv
      apply Subtype.ext
      apply Subtype.ext
      rw [← (chop_eq _ (ht u)).2,← (chop_eq _ (ht v)).2]
      exact congrArg (restore i t) (congrArg Subtype.val huv)
    have hh := transfer h f inj
    simp only [f,ignores_chop hi] at hh
    apply hh.trans
    have hk : k ≤ n := by have := he ha.some; omega
    rw [mul_assoc,← exp_add]
    apply mul_le_mul_of_nonneg_left _ hn
    rw [Real.exp_le_exp,Nat.cast_sub hk,sub_div]
    have ha' : (j:ℝ)*M ≤ k := by
      unfold k t
      push_cast
      rw [mul_comm ((i:ℝ)+1)]
      exact (div_le_iff₀ hp).mp (Nat.le_ceil _)
    linarith [(le_div_iff₀ hm).mpr ha']
  have : IsEmpty A := not_nonempty_iff.mp ha
  change (∑ u : A, F u.val.val) ≤ _
  rw [sum_of_isEmpty]
  positivity

#print axioms weighted_tail
end KiwiLean.R007.Switch.Pressure
