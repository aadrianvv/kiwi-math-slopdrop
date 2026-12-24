import Mathlib

/-! A bounded discrepancy split with two designated classes. The
discrepancy is put into the donor. A transfer of ℓ units therefore raises
the squared sum by at most 2ℓ², independent of the residue. -/
namespace KiwiLean.P6b.Spread
open Finset Filter
open scoped Topology
noncomputable section

def blocks {α : Type} (s : ℕ) (Q W R J : α) : Fin (s+2+1) → α :=
  Fin.snoc (Fin.snoc (Fin.snoc (fun _ : Fin s ↦ Q) W) R) J

def parts (s q r j ℓ : ℕ) : Fin (s+2+1) → ℕ :=
  blocks s q (q+ℓ) (q+r-ℓ) j

def cash (s : ℕ) (n a b D r d : ℝ) : ℝ :=
  (a-b)*d - ((((s:ℝ)+1)*(D/Real.sqrt n)^2 + ((D+r)/Real.sqrt n)^2)
    + (d/Real.sqrt n)^2)/2

def transfer (n c : ℝ) : ℕ := ⌊Real.sqrt n * Real.sqrt c⌋₊

variable {s n q r j ℓ : ℕ}

theorem parts_sum (he : (s+2)*q+r+j = n) (hf : ℓ ≤ q+r) :
    ∑ i, parts s q r j ℓ i = n := by
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
  simp [parts,blocks,smul_eq_mul]
  rw [Nat.add_mul] at he
  omega

theorem transfer_sq {n c : ℝ} (hn : 0 ≤ n) (hc : 0 ≤ c) :
    (transfer n c:ℝ)^2 ≤ n*c := by
  have hh := Nat.floor_le (show 0 ≤ Real.sqrt n * Real.sqrt c by positivity)
  have he := pow_le_pow_left₀ (Nat.cast_nonneg _) hh 2
  rw [mul_pow,Real.sq_sqrt hn,Real.sq_sqrt hc] at he
  exact he

theorem split_identity {t n q r j : ℕ} {a b : ℝ}
    (he : t*q+r+j = n) (hm : (t:ℝ)*a+b = 1) :
    (t:ℝ)*((q:ℝ)-(n:ℝ)*a) + r + ((j:ℝ)-(n:ℝ)*b) = 0 := by
  have he' : (t:ℝ)*q+r+j = n := by exact_mod_cast he
  linear_combination he' - (n:ℝ)*hm

private theorem budget_eq {n a b D r d : ℝ} (hn : 0 < n) :
    n*cash s n a b D r d =
      n*(a-b)*d - (((s:ℝ)+1)*D^2 + (D+r)^2 + d^2)/2 := by
  unfold cash
  simp only [div_pow,Real.sq_sqrt hn.le]
  field_simp

theorem parts_collision {a b x : ℝ} (hn : 0 < n) (he : (s+2)*q+r+j = n)
    (hf : ℓ ≤ q+r) (hm : ((s+2:ℕ):ℝ)*a+b = 1) (hx : ((s+2:ℕ):ℝ)*a^2+b^2 = x)
    (hℓ : (ℓ:ℝ)^2 ≤ (n:ℝ)*cash s n a b ((q:ℝ)-(n:ℝ)*a) r ((j:ℝ)-(n:ℝ)*b)) :
    ((∑ i, (parts s q r j ℓ i)^2 : ℕ):ℝ) ≤ x*(n:ℝ)^2 := by
  have hd := split_identity he hm
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  rw [budget_eq hn'] at hℓ
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
  simp only [parts,blocks,Fin.snoc_castSucc,Fin.snoc_last,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_mul,Nat.cast_sub hf]
  rw [← hx]
  push_cast at hd ⊢
  have hpos : (0:ℝ) ≤ (r:ℝ)*ℓ := by positivity
  linear_combination 2*hℓ + 2*(n:ℝ)*a*hd + 2*hpos

theorem transfer_limit {n c : ℕ → ℝ} {a : ℝ}
    (hn : Tendsto n atTop atTop) (hc : Tendsto c atTop (𝓝 a)) :
    Tendsto (fun i ↦ (transfer (n i) (c i):ℝ)/Real.sqrt (n i))
      atTop (𝓝 (Real.sqrt a)) := by
  have hr := Real.tendsto_sqrt_atTop.comp hn
  have hs : Tendsto (fun i ↦ Real.sqrt (c i)) atTop (𝓝 (Real.sqrt a)) :=
    (Real.continuous_sqrt.tendsto a).comp hc
  have hlow := hs.sub (hr.const_div_atTop (1:ℝ))
  rw [sub_zero] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hs ?_ ?_
  · filter_upwards [hr.eventually (eventually_gt_atTop 0)] with i hi
    change 0 < Real.sqrt (n i) at hi
    simp only [Function.comp_apply,transfer]
    rw [sub_le_iff_le_add,← add_div,le_div_iff₀ hi,mul_comm]
    exact (Nat.lt_floor_add_one _).le
  · filter_upwards [hr.eventually (eventually_gt_atTop 0)] with i hi
    change 0 < Real.sqrt (n i) at hi
    rw [div_le_iff₀ hi,mul_comm]
    exact Nat.floor_le (by positivity)

#print axioms parts_collision
#print axioms transfer_limit
end
end KiwiLean.P6b.Spread
