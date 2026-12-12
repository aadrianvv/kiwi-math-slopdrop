module

public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Tactic

@[expose] public section

namespace KiwiLean.P1a
open Set Filter
open scoped BigOperators Topology

/-- Feasible soft cell allocations with exact totals. -/
def BalancedAlloc {P X : Type*} [Fintype P] [Fintype X] (k : ℕ) :
    Set (P→X→ℝ) :=
  {u | (∀ l x,u l x∈Icc 0 1) ∧ (∀ x,∑ l,u l x=1) ∧ ∀ l,∑ x,u l x=k}

theorem balancedAlloc_compact {P X : Type*} [Fintype P] [Fintype X] (k : ℕ) :
    IsCompact (BalancedAlloc (P := P) (X := X) k) := by
  let B : Set (P→X→ℝ) := {u | ∀ l x,u l x∈Icc 0 1}
  let T : Set (P→X→ℝ) := {u | (∀ x,∑ l,u l x=1) ∧ ∀ l,∑ x,u l x=k}
  have HB : IsCompact B := isCompact_pi_infinite (fun _ => isCompact_pi_infinite fun _ => isCompact_Icc)
  have HT : IsClosed T := by
    change IsClosed ({u : P→X→ℝ | ∀ x,∑ l,u l x=1} ∩ {u : P→X→ℝ | ∀ l,∑ x,u l x=k})
    apply IsClosed.inter
    · rw [show {u : P→X→ℝ | ∀ x,∑ l,u l x=1} = (⋂ x : X, {u : P→X→ℝ | ∑ l,u l x=1}) by ext u; simp]
      exact isClosed_iInter fun x => isClosed_eq
        (continuous_finsetSum _ (fun l _ => (continuous_apply x).comp (continuous_apply l))) continuous_const
    · rw [show {u : P→X→ℝ | ∀ l,∑ x,u l x=k} = (⋂ l : P, {u : P→X→ℝ | ∑ x,u l x=k}) by ext u; simp]
      exact isClosed_iInter fun l => isClosed_eq
        (continuous_finsetSum _ (fun x _ => (continuous_apply x).comp (continuous_apply l))) continuous_const
  exact HB.inter_right HT

theorem balancedAlloc_nonempty {P X : Type*} [Fintype P] [Fintype X] [Nonempty P]
    (k : ℕ) (hcard : Fintype.card X=Fintype.card P*k) :
    (BalancedAlloc (P := P) (X := X) k).Nonempty := by
  let p : ℝ := Fintype.card P
  have hp : 0<p := Nat.cast_pos.mpr Fintype.card_pos
  have h1 : 1≤p := by change (1:ℝ)≤(Fintype.card P : ℝ); exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := P))
  refine ⟨fun _ _ => p⁻¹,fun _ _ => ⟨inv_nonneg.mpr hp.le,inv_le_one_of_one_le₀ h1⟩,?_,?_⟩
  · intro x
    simp [Finset.sum_const, nsmul_eq_mul, ←show p=Fintype.card P from rfl, hp.ne']
  · intro l
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, Nat.cast_mul]
    change p * (k:ℝ) * p⁻¹=_
    field_simp

noncomputable def balancedEnergy {P X : Type*} [Fintype P] [Fintype X] (τ : ℝ)
    (score u : P→X→ℝ) : ℝ :=
  ∑ l,∑ x,(score l x*u l x-τ*(u l x)^2)

theorem balancedEnergy_continuous {P X : Type*} [Fintype P] [Fintype X] (τ : ℝ)
    (score : P→X→ℝ) : Continuous (balancedEnergy τ score) := by
  unfold balancedEnergy
  apply continuous_finsetSum
  intro l _
  apply continuous_finsetSum
  intro x _
  have h : Continuous (fun u : P→X→ℝ => u l x) :=
    (continuous_apply x).comp (continuous_apply l)
  exact (continuous_const.mul h).sub (continuous_const.mul (h.pow 2))

theorem balancedAlloc_midpoint {P X : Type*} [Fintype P] [Fintype X] {k : ℕ}
    {u v : P→X→ℝ} (hu : u∈BalancedAlloc k) (hv : v∈BalancedAlloc k) :
    (fun l x => (u l x+v l x)/2)∈BalancedAlloc k := by
  refine ⟨?_,?_,?_⟩
  · intro l x
    have H := hu.1 l x
    have K := hv.1 l x
    exact ⟨by linarith [H.1,K.1],by linarith [H.2,K.2]⟩
  · intro x
    rw [←Finset.sum_div,Finset.sum_add_distrib,hu.2.1,hv.2.1]
    norm_num
  · intro l
    rw [←Finset.sum_div,Finset.sum_add_distrib,hu.2.2,hv.2.2]
    ring

theorem balanced_energy_quadratic_gap {P X : Type*} [Fintype P] [Fintype X] {k : ℕ}
    (τ : ℝ) (score : P→X→ℝ)
    {u v : P→X→ℝ} (hu : u∈BalancedAlloc k) (hv : v∈BalancedAlloc k)
    (hmax : IsMaxOn (balancedEnergy τ score) (BalancedAlloc k) u) :
    τ/2*(∑ l,∑ x,(u l x-v l x)^2) ≤ balancedEnergy τ score u-balancedEnergy τ score v := by
  have H := hmax (balancedAlloc_midpoint hu hv)
  have he : balancedEnergy τ score (fun l x => (u l x+v l x)/2) =
      (balancedEnergy τ score u+balancedEnergy τ score v)/2+
        τ/4*(∑ l,∑ x,(u l x-v l x)^2) := by
    simp only [balancedEnergy]
    simp_rw [add_div,Finset.sum_div, Finset.mul_sum, ←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro x _
    ring
  change balancedEnergy τ score (fun l x => (u l x+v l x)/2)≤balancedEnergy τ score u at H
  rw [he] at H
  linarith

theorem balanced_energy_exists_unique {P X : Type*} [Fintype P] [Fintype X] [Nonempty P]
    (k : ℕ) (hcard : Fintype.card X=Fintype.card P*k) (τ : ℝ) (hτ : 0<τ) (score : P→X→ℝ) :
    ∃! u, u∈BalancedAlloc k ∧ IsMaxOn (balancedEnergy τ score) (BalancedAlloc k) u := by
  obtain ⟨u,hu,hm⟩ := (balancedAlloc_compact k).exists_isMaxOn (balancedAlloc_nonempty k hcard)
    (balancedEnergy_continuous τ score).continuousOn
  refine ⟨u,⟨hu,hm⟩,?_⟩
  intro v hv
  have h := balanced_energy_quadratic_gap τ score hu hv.1 hm
  have h0 : balancedEnergy τ score u≤balancedEnergy τ score v := hv.2 hu
  have hnon : 0 ≤ ∑ l,∑ x,(u l x-v l x)^2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hz : (∑ l,∑ x,(u l x-v l x)^2)=0 := by
    have hp : 0≤τ/2 := by positivity
    by_contra hne
    have hh := mul_pos (show 0<τ/2 by positivity) (lt_of_le_of_ne hnon (Ne.symm hne))
    linarith
  funext l x
  have H := (Finset.sum_eq_zero_iff_of_nonneg
    (fun l _ => Finset.sum_nonneg (fun x _ => sq_nonneg (u l x-v l x)))).mp hz l (Finset.mem_univ _)
  have H' := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg (u l x-v l x))).mp H x (Finset.mem_univ _)
  nlinarith [sq_nonneg (u l x-v l x)]

#print axioms balanced_energy_exists_unique
end KiwiLean.P1a
