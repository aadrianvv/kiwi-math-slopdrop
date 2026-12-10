import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Tactic.Ring

/-! Wave 10.3: convolution contracts the pointwise deviation from uniform
whenever the block distribution has a common lower bound at every residue. -/
namespace KiwiLean.Wave10_3Mixing

open Finset
variable {G : Type*} [Fintype G] [AddCommGroup G]

def conv (u v : G → ℝ) (x : G) : ℝ := ∑ y, u y * v (x-y)

theorem minorized_conv_contraction (u v : G → ℝ) (δ r : ℝ)
    (hu : ∑ y, u y = 1) (hv : ∑ y, v y = 1) (hδ : ∀ y, δ ≤ v y)
    (hr : ∀ y, |u y - (Fintype.card G : ℝ)⁻¹| ≤ r) (x : G) :
    |conv u v x - (Fintype.card G : ℝ)⁻¹| ≤
      (1 - (Fintype.card G : ℝ) * δ) * r := by
  let c : ℝ := Fintype.card G
  let w (y : G) := v (x-y) - δ
  have hw (y : G) : 0 ≤ w y := sub_nonneg.mpr (hδ _)
  have he : (∑ y : G, v (x-y)) = 1 := by
    simpa [sub_eq_add_neg] using (Equiv.sum_comp ((Equiv.neg G).trans (Equiv.addLeft x)) v).trans hv
  have hs : ∑ y, w y = 1-c*δ := by
    simp [w,sum_sub_distrib,he,c,nsmul_eq_mul]
  have hc : c ≠ 0 := by
    let : Nonempty G := ⟨x⟩
    change (Fintype.card G : ℝ) ≠ 0
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card G ≠ 0)
  have hconst : c⁻¹ * c = 1 := inv_mul_cancel₀ hc
  change |conv u v x - c⁻¹| ≤ (1-c*δ)*r
  have E : conv u v x - c⁻¹ = ∑ y, (u y-c⁻¹)*w y := by
    simp only [w,sub_mul,mul_sub,sum_sub_distrib,← sum_mul,← mul_sum,hu,he]
    rw [show (∑ _y : G, c⁻¹) = c*c⁻¹ by simp [c,nsmul_eq_mul]]
    rw [mul_comm c c⁻¹,hconst]
    unfold conv
    ring
  rw [E]
  calc
    _ ≤ ∑ y, |(u y-c⁻¹)*w y| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ y, r*w y := sum_le_sum (fun y _ => by
      rw [abs_mul,abs_of_nonneg (hw y)]
      exact mul_le_mul_of_nonneg_right (hr y) (hw y))
    _ = _ := by rw [← mul_sum,hs,mul_comm]

/-- A block of p-1 independent coordinates carrying the same two positive
atoms charges every residue by at least the product of those lower bounds. -/
theorem common_pair_block_minorization (p : ℕ) [Fact p.Prime]
    (a b : ZMod p) (hab : a ≠ b) (w : Fin (p-1) → ZMod p → ℝ)
    (wn : ∀ i t, 0 ≤ w i t) (δ : ℝ) (δn : 0 ≤ δ)
    (wa : ∀ i, δ ≤ w i a) (wb : ∀ i, δ ≤ w i b) (x : ZMod p) :
    δ^(p-1) ≤ ∑ t : Fin (p-1) → ZMod p,
      if (∑ i, t i) = x then ∏ i, w i (t i) else 0 := by
  classical
  have hp := (Fact.out : p.Prime).two_le
  have : NeZero p := ⟨by omega⟩
  let k := (x - (p-1 : ℕ) • a) / (b-a)
  have hk : k.val ≤ p-1 := by have := ZMod.val_lt k; omega
  let t (i : Fin (p-1)) := if i.val < k.val then b else a
  have hcard : ((univ : Finset (Fin (p-1))).filter (fun i => i.val < k.val)).card = k.val := by
    let e : Fin k.val ≃ {i : Fin (p-1) // i.val < k.val} :=
      { toFun := fun i => ⟨⟨i.val, i.isLt.trans_le hk⟩,i.isLt⟩
        invFun := fun i => ⟨i.val.val,i.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    simpa [Fintype.card_subtype] using (Fintype.card_congr e).symm
  have ht : ∑ i, t i = x := by
    have H (i : Fin (p-1)) : t i = a + if i.val < k.val then b-a else 0 := by
      by_cases h : i.val < k.val <;> simp [t,h,add_sub_cancel]
    simp only [H,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,sum_ite,
       hcard,nsmul_eq_mul,ZMod.natCast_zmod_val]
    rw [mul_zero,add_zero]
    have hn : b-a ≠ 0 := sub_ne_zero.mpr hab.symm
    dsimp [k]
    rw [div_mul_cancel₀ _ hn,nsmul_eq_mul,add_sub_cancel]
  calc
    _ = ∏ _i : Fin (p-1), δ := by simp
    _ ≤ ∏ i, w i (t i) := prod_le_prod₀ (fun _ _ => δn) (fun i _ => by
      dsimp [t]
      split
      · exact wb i
      · exact wa i)
    _ = (if (∑ i, t i) = x then ∏ i, w i (t i) else 0) := by simp [ht]
    _ ≤ _ := single_le_sum (f := fun y : Fin (p-1) → ZMod p =>
      if (∑ i, y i) = x then ∏ i, w i (y i) else 0) (fun y _ => by
      change 0 ≤ (if (∑ i, y i) = x then ∏ i, w i (y i) else 0)
      split
      · exact prod_nonneg (fun _ _ => wn _ _)
      · exact le_rfl) (mem_univ t)

open scoped Pointwise

/-- Two distinct atoms have a uniform lower bound, even for nonidentical laws. -/
theorem two_heavy_atoms (p : ℕ) [NeZero p] (hp : 2 ≤ p) (w : ZMod p → ℝ)
    (η : ℝ) (η1 : η < 1)
    (hs : ∑ i, w i = 1) (hm : ∀ i, w i ≤ η) :
    ∃ a b : ZMod p, a ≠ b ∧ (1-η)/p ≤ w a ∧ (1-η)/p ≤ w b := by
  classical
  let δ : ℝ := (1-η)/p
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hδ : 0 < δ := div_pos (by linarith) hp0
  have hpδ : (p : ℝ)*δ = 1-η := by
    dsimp [δ]
    field_simp
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image (univ : Finset (ZMod p)) w univ_nonempty
  have hA (b : ZMod p) : w b ≤ w a := ha b (mem_univ b)
  suffices H : ∃ b : ZMod p, b ≠ a ∧ δ ≤ w b by
    obtain ⟨b,hb,hb'⟩ := H
    exact ⟨a,b,hb.symm,hb'.trans (hA b),hb'⟩
  by_contra! h
  have hh : ∑ i ∈ (univ : Finset (ZMod p)).erase a, w i ≤ ∑ _i ∈ (univ : Finset (ZMod p)).erase a, δ :=
    sum_le_sum (fun i hi => (h i (mem_erase.mp hi).1).le)
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ a),card_univ,ZMod.card,
    Nat.cast_sub (show 1 ≤ p by omega),Nat.cast_one] at hh
  have hsum := sum_erase_add (univ : Finset (ZMod p)) w (mem_univ a)
  rw [hs] at hsum
  linarith [hm a]

private def reachable (p n : ℕ) [NeZero p] (S : Fin n → Finset (ZMod p)) :
    Finset (ZMod p) :=
  ((univ : Finset (Fin n → ZMod p)).filter (fun t => ∀ i, t i ∈ S i)).image (fun t => ∑ i, t i)

private theorem reachable_card (p : ℕ) [Fact p.Prime] [NeZero p] (n : ℕ)
    (S : Fin n → Finset (ZMod p)) (h : ∀ i, 2 ≤ (S i).card) :
    min p (n+1) ≤ (reachable p n S).card := by
  classical
  induction n with
  | zero =>
    have hz : (0 : ZMod p) ∈ reachable p 0 S := by
      refine mem_image.mpr ⟨fun i => Fin.elim0 i, mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp⟩
      intro i
      exact Fin.elim0 i
    exact (min_le_right _ _).trans (Finset.card_pos.mpr ⟨0,hz⟩)
  | succ n ih =>
    let T := reachable p n (fun i => S i.succ)
    have hT : min p (n+1) ≤ T.card := ih _ (fun i => h i.succ)
    have ht : T.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le
      (lt_min (Fact.out : p.Prime).pos (by omega)) hT)
    have hs : (S 0).Nonempty := Finset.card_pos.mp (by have := h 0; omega)
    have hCD := ZMod.cauchy_davenport (Fact.out : p.Prime) hs ht
    have sub : S 0 + T ⊆ reachable p (n+1) S := by
      intro z hz
      obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp hz
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hb
      refine mem_image.mpr ⟨Fin.cons a u, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using ha
        · simpa using (mem_filter.mp hu).2 j
      · rw [Fin.sum_univ_succ]
        simp
    have hc := Finset.card_le_card sub
    have hs' := h 0
    omega

/-- The two atoms may differ across coordinates. Cauchy–Davenport certifies
that one heavy tuple reaches each residue after p-1 independent terms. -/
theorem vary_pair_block_minorization (p : ℕ) [Fact p.Prime]
    (w : Fin (p-1) → ZMod p → ℝ) (wn : ∀ i t, 0 ≤ w i t)
    (δ : ℝ) (δn : 0 ≤ δ)
    (heavy : ∀ i, ∃ a b, a ≠ b ∧ δ ≤ w i a ∧ δ ≤ w i b) (x : ZMod p) :
    δ^(p-1) ≤ ∑ t : Fin (p-1) → ZMod p,
      if (∑ i, t i) = x then ∏ i, w i (t i) else 0 := by
  classical
  have hp := (Fact.out : p.Prime).two_le
  have : NeZero p := ⟨by omega⟩
  let S (i : Fin (p-1)) := univ.filter (fun y => δ ≤ w i y)
  have hs (i : Fin (p-1)) : 2 ≤ (S i).card := by
    obtain ⟨a,b,hab,ha,hb⟩ := heavy i
    calc
      2 = ({a,b} : Finset (ZMod p)).card := by simp [hab]
      _ ≤ _ := card_le_card (by intro y hy; simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl <;> simp [S, *])
  have hc := reachable_card p (p-1) S hs
  rw [show p-1+1 = p by omega,min_self] at hc
  have hf : reachable p (p-1) S = univ :=
    Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (by simpa only [ZMod.card] using hc))
  obtain ⟨t,ht,htx⟩ := mem_image.mp (show x ∈ reachable p (p-1) S by rw [hf]; simp)
  have hwt (i : Fin (p-1)) : δ ≤ w i (t i) :=
    (mem_filter.mp ((mem_filter.mp ht).2 i)).2
  calc
    _ = ∏ _i : Fin (p-1), δ := by simp
    _ ≤ ∏ i, w i (t i) := prod_le_prod₀ (fun _ _ => δn) (fun i _ => hwt i)
    _ = (if (∑ i, t i) = x then ∏ i, w i (t i) else 0) := by simp [htx]
    _ ≤ _ := single_le_sum (f := fun y : Fin (p-1) → ZMod p =>
      if (∑ i, y i) = x then ∏ i, w i (y i) else 0) (fun y _ => by
      change 0 ≤ (if (∑ i, y i) = x then ∏ i, w i (y i) else 0)
      split
      · exact prod_nonneg (fun _ _ => wn _ _)
      · exact le_rfl) (mem_univ t)

#print axioms two_heavy_atoms
#print axioms vary_pair_block_minorization
theorem sum_conv (u v : G → ℝ) :
    (∑ x, conv u v x) = (∑ x, u x) * (∑ x, v x) := by
  unfold conv
  rw [sum_comm, sum_mul]
  apply sum_congr rfl
  intro y _
  rw [← mul_sum]
  exact congrArg (u y * ·) (by
    simpa [sub_eq_add_neg,add_comm] using (Equiv.sum_comp (Equiv.addLeft (-y)) v))

/-- The order of the blocks need not be identical in law. -/
def convBlocks (u : G → ℝ) (v : ℕ → G → ℝ) : ℕ → G → ℝ
  | 0 => u
  | n+1 => conv (convBlocks u v n) (v n)

theorem iterated_block_contraction (u : G → ℝ) (v : ℕ → G → ℝ) (δ r : ℝ)
    (hu : ∑ y, u y = 1) (hv : ∀ i, ∑ y, v i y = 1) (hδ : ∀ i y, δ ≤ v i y)
    (hr : ∀ y, |u y - (Fintype.card G : ℝ)⁻¹| ≤ r) (n : ℕ) :
    (∑ y, convBlocks u v n y) = 1 ∧
    ∀ x, |convBlocks u v n x - (Fintype.card G : ℝ)⁻¹| ≤
      (1 - (Fintype.card G : ℝ) * δ)^n * r := by
  induction n with
  | zero => exact ⟨hu, by simpa [convBlocks] using hr⟩
  | succ n ih =>
    constructor
    · rw [convBlocks,sum_conv,ih.1,hv,mul_one]
    · intro x
      have H := minorized_conv_contraction _ _ δ _ (ih.1) (hv n) (hδ n) (ih.2) x
      simp only [convBlocks]
      convert H using 1
      rw [pow_succ']
      ring

#print axioms iterated_block_contraction
noncomputable def blockLaw (p : ℕ) [NeZero p] (w : Fin (p-1) → ZMod p → ℝ)
    (x : ZMod p) : ℝ :=
  ∑ t : Fin (p-1) → ZMod p, if (∑ i, t i) = x then ∏ i, w i (t i) else 0

theorem blockLaw_sum (p : ℕ) [NeZero p] (w : Fin (p-1) → ZMod p → ℝ)
    (hw : ∀ i, ∑ x, w i x = 1) : ∑ x, blockLaw p w x = 1 := by
  unfold blockLaw
  rw [sum_comm]
  simp [← Fintype.prod_sum, hw]

/-- Quantitative mixing for independent, possibly nonidentical, capped
coordinates, grouped in consecutive blocks of p-1. -/
theorem blocked_capped_mixing (p : ℕ) [Fact p.Prime] [NeZero p]
    (w : ℕ → Fin (p-1) → ZMod p → ℝ)
    (η : ℝ) (η1 : η < 1)
    (wn : ∀ j i x, 0 ≤ w j i x) (ws : ∀ j i, ∑ x, w j i x = 1)
    (wc : ∀ j i x, w j i x ≤ η) (n : ℕ) (x : ZMod p) :
    |convBlocks (fun y : ZMod p => if y = 0 then 1 else 0)
          (fun j => blockLaw p (w j)) n x - (p : ℝ)⁻¹| ≤
      (1 - (p : ℝ) * ((1-η)/p)^(p-1))^n := by
  have hp := (Fact.out : p.Prime).two_le
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans_le hp1
  let δ : ℝ := (1-η)/p
  have hδ : 0 ≤ δ := div_nonneg (by linarith) hp0.le
  have lower (j : ℕ) (z : ZMod p) : δ^(p-1) ≤ blockLaw p (w j) z :=
    vary_pair_block_minorization p (w j) (wn j) δ hδ
      (fun i => two_heavy_atoms p hp (w j i) η η1 (ws j i) (wc j i)) z
  have base (y : ZMod p) :
      |(if y = 0 then (1:ℝ) else 0) - (Fintype.card (ZMod p) : ℝ)⁻¹| ≤ 1 := by
    rw [ZMod.card,abs_le]
    have hi0 := inv_nonneg.mpr hp0.le
    have hi1 := inv_le_one_of_one_le₀ hp1
    split <;> constructor <;> linarith
  simpa only [ZMod.card,mul_one] using
    (iterated_block_contraction (fun y : ZMod p => if y = 0 then 1 else 0)
      (fun j => blockLaw p (w j)) (δ^(p-1)) 1 (by simp) (fun j => blockLaw_sum p _ (ws j))
      lower base n).2 x

#print axioms blocked_capped_mixing
open Filter
open scoped Topology

theorem blocked_capped_tendsto_uniform (p : ℕ) [Fact p.Prime] [NeZero p]
    (w : ℕ → Fin (p-1) → ZMod p → ℝ)
    (η : ℝ) (η1 : η < 1)
    (wn : ∀ j i x, 0 ≤ w j i x) (ws : ∀ j i, ∑ x, w j i x = 1)
    (wc : ∀ j i x, w j i x ≤ η) (x : ZMod p) :
    Tendsto (fun n => convBlocks (fun y : ZMod p => if y = 0 then 1 else 0)
          (fun j => blockLaw p (w j)) n x) atTop (𝓝 ((p : ℝ)⁻¹)) := by
  let δ : ℝ := (1-η)/p
  let ρ : ℝ := 1 - (p : ℝ)*δ^(p-1)
  have hp := (Fact.out : p.Prime).two_le
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hδ : 0 < δ := div_pos (by linarith) hp0
  have ρlt : ρ < 1 := sub_lt_self _ (mul_pos hp0 (pow_pos hδ _))
  have ρn : 0 ≤ ρ := by
    have H := sum_le_sum (s := (univ : Finset (ZMod p))) (fun z _ =>
      vary_pair_block_minorization p (w 0) (wn 0) δ hδ.le
        (fun i => two_heavy_atoms p hp (w 0 i) η η1 (ws 0 i) (wc 0 i)) z)
    change (∑ _ : ZMod p, δ^(p-1)) ≤ ∑ z, blockLaw p (w 0) z at H
    rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul,blockLaw_sum p _ (ws 0)] at H
    exact sub_nonneg.mpr H
  refine Metric.tendsto_atTop.mpr ?_
  intro ε ε0
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((tendsto_order.mp (tendsto_pow_atTop_nhds_zero_of_lt_one ρn ρlt)).2 ε ε0)
  refine ⟨N,fun n hn => ?_⟩
  rw [Real.dist_eq]
  exact (blocked_capped_mixing p w η η1 wn ws wc n x).trans_lt (hN n hn)

#print axioms blocked_capped_tendsto_uniform
section Push
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq G]

def pushMass (u : A → ℝ) (f : A → G) (x : G) : ℝ :=
  ∑ a, if f a = x then u a else 0

/-- Independence on a product space turns addition into convolution. -/
theorem pushMass_add (u : A → ℝ) (v : B → ℝ) (f : A → G) (g : B → G) (x : G) :
    pushMass (fun t : A × B => u t.1 * v t.2) (fun t => f t.1 + g t.2) x =
      conv (pushMass u f) (pushMass v g) x := by
  classical
  unfold pushMass conv
  rw [Fintype.sum_prod_type]
  simp_rw [sum_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro a _
  have E (y : G) : (if f a = y then u a else 0) *
        (∑ b, if g b = x-y then v b else 0) =
      if y = f a then u a * (∑ b, if g b = x-f a then v b else 0) else 0 := by
    by_cases h : y = f a
    · simp [h]
    · simp [h, Ne.symm h]
  simp_rw [E]
  simp only [sum_ite_eq',mem_univ,ite_true,mul_sum]
  apply sum_congr rfl
  intro b _
  have H : f a + g b = x ↔ g b = x - f a := by
    rw [eq_sub_iff_add_eq,add_comm]
  simp [H,mul_ite]

end Push

/-- Convolution with a probability mass never increases the worst pointwise error. -/
theorem normalized_conv_nonexpansive (u v : G → ℝ) (r : ℝ)
    (hu : ∑ y, u y = 1) (hv : ∑ y, v y = 1) (hv₀ : ∀ y, 0 ≤ v y)
    (hr : ∀ y, |u y - (Fintype.card G : ℝ)⁻¹| ≤ r) (x : G) :
    |conv u v x - (Fintype.card G : ℝ)⁻¹| ≤ r := by
  simpa using minorized_conv_contraction u v 0 r hu hv hv₀ hr x

#print axioms pushMass_add
#print axioms normalized_conv_nonexpansive
section FinProduct
variable {A : Type*} [Fintype A] [DecidableEq G]

/-- The iterated convolution is exactly the law on the full product of block
assignments, not just an independently defined approximation. -/
theorem finite_product_push (u : ℕ → A → ℝ) (f : ℕ → A → G)
    (n : ℕ) (x : G) :
    pushMass (fun t : Fin n → A => ∏ i : Fin n, u i (t i)) (fun t => ∑ i : Fin n, f i (t i)) x =
      convBlocks (fun y : G => if y = 0 then 1 else 0)
        (fun j => pushMass (u j) (f j)) n x := by
  classical
  induction n generalizing x with
  | zero =>
    simp [pushMass,convBlocks,eq_comm]
  | succ n ih =>
    let e : (Fin n → A) × A ≃ (Fin (n+1) → A) :=
      (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ => A))
    have ev (t : (Fin n → A) × A) (i : Fin n) : e t i.castSucc = t.1 i := by
      simp [e,Fin.snocEquiv]
    have last (t : (Fin n → A) × A) : e t (Fin.last n) = t.2 := by
      simp [e,Fin.snocEquiv]
    calc
      _ = pushMass (fun t : (Fin n → A) × A => (∏ i : Fin n, u i (t.1 i)) * u n t.2)
          (fun t => (∑ i : Fin n, f i (t.1 i)) + f n t.2) x := by
        unfold pushMass
        rw [← Equiv.sum_comp e]
        apply sum_congr rfl
        intro t _
        dsimp only
        simp only [Fin.sum_univ_castSucc,Fin.prod_univ_castSucc,ev,last,Fin.val_castSucc,Fin.val_last]
      _ = _ := by
        rw [pushMass_add (fun t : Fin n → A => ∏ i : Fin n, u i (t i)) (u n)
          (fun t => ∑ i : Fin n, f i (t i)) (f n), convBlocks]
        congr 1
        funext y
        exact ih y

theorem finite_block_mixing (p : ℕ) [Fact p.Prime] [NeZero p]
    (w : ℕ → Fin (p-1) → ZMod p → ℝ) (η : ℝ) (η1 : η < 1)
    (wn : ∀ j i x, 0 ≤ w j i x) (ws : ∀ j i, ∑ x, w j i x = 1)
    (wc : ∀ j i x, w j i x ≤ η) (n : ℕ) (x : ZMod p) :
    |(∑ t : Fin n → Fin (p-1) → ZMod p,
      if (∑ j, ∑ i, t j i) = x then ∏ j : Fin n, ∏ i, w j i (t j i) else 0) - (p : ℝ)⁻¹| ≤
      (1 - (p : ℝ) * ((1-η)/p)^(p-1))^n := by
  classical
  change |pushMass (fun t : Fin n → Fin (p-1) → ZMod p => ∏ j : Fin n, ∏ i, w j i (t j i))
      (fun t => ∑ j, ∑ i, t j i) x - (p : ℝ)⁻¹| ≤ _
  rw [finite_product_push (fun j (t : Fin (p-1) → ZMod p) => ∏ i, w j i (t i))
      (fun _ t => ∑ i, t i)]
  exact blocked_capped_mixing p w η η1 wn ws wc n x

#print axioms finite_product_push
#print axioms finite_block_mixing
end FinProduct
section Coordinate
variable {A I : Type*} [Fintype A] [DecidableEq G]

omit [Fintype G] [AddCommGroup G] in
/-- Joint point mass of separate independent coordinate blocks factors. -/
theorem coordinate_product_mass [Fintype I] [DecidableEq I] (u : I → A → ℝ) (f : I → A → G) (x : I → G) :
    (∑ t : I → A, if (fun i => f i (t i)) = x then ∏ i, u i (t i) else 0) =
      ∏ i, pushMass (u i) (f i) (x i) := by
  classical
  unfold pushMass
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro t _
  by_cases h : (fun i => f i (t i)) = x
  · have H (i : I) := congrFun h i
    simp [H]
  · have H : ∃ i, f i (t i) ≠ x i := by
      by_contra! h'
      exact h (funext h')
    obtain ⟨i,hi⟩ := H
    rw [ite_eq_right h]
    symm
    exact prod_eq_zero (mem_univ i) (by simp [hi])

/-- Errors in products of [0,1] factors add, with no factor exponential in
the dimension. -/
theorem product_error_le (s : Finset I) (a b : I → ℝ)
    (a0 : ∀ i, 0 ≤ a i) (a1 : ∀ i, a i ≤ 1)
    (b0 : ∀ i, 0 ≤ b i) (b1 : ∀ i, b i ≤ 1) :
    |(∏ i ∈ s, a i) - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i-b i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [prod_insert hj,prod_insert hj,sum_insert hj]
    have hb : 0 ≤ ∏ i ∈ s, b i := prod_nonneg (fun i _ => b0 i)
    have hB : ∏ i ∈ s, b i ≤ 1 :=
      (prod_le_prod₀ (fun i _ => b0 i) (fun i _ => b1 i)).trans_eq (by simp)
    rw [show a j * (∏ i ∈ s, a i) - b j * (∏ i ∈ s, b i) =
      (a j-b j)*(∏ i ∈ s, b i) + a j*((∏ i ∈ s, a i)-(∏ i ∈ s, b i)) by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hb, abs_of_nonneg (a0 j)]
    exact add_le_add
      (mul_le_of_le_one_right (abs_nonneg _) hB)
      ((mul_le_of_le_one_left (abs_nonneg _) (a1 j)).trans ih)

#print axioms coordinate_product_mass
#print axioms product_error_le
end Coordinate
/-- If each coordinate is a sum of independent capped blocks, the pointwise
joint error is at most the dimension times the scalar error. -/
theorem finite_joint_block_mixing {I : Type*} [Fintype I] [DecidableEq I]
    (p : ℕ) [Fact p.Prime] [NeZero p] (n : ℕ)
    (w : I → ℕ → Fin (p-1) → ZMod p → ℝ) (η : ℝ) (η1 : η < 1)
    (wn : ∀ i j k x, 0 ≤ w i j k x) (ws : ∀ i j k, ∑ x, w i j k x = 1)
    (wc : ∀ i j k x, w i j k x ≤ η) (x : I → ZMod p) :
    |(∑ t : I → Fin n → Fin (p-1) → ZMod p,
      if (fun a => ∑ j : Fin n, ∑ k, t a j k) = x
      then ∏ a, ∏ j : Fin n, ∏ k, w a j k (t a j k) else 0)
          - ((p : ℝ)⁻¹)^(Fintype.card I)| ≤
      (Fintype.card I : ℝ) * (1-(p:ℝ)*((1-η)/p)^(p-1))^n := by
  let U (a : I) (t : Fin n → Fin (p-1) → ZMod p) :=
    ∏ j : Fin n, ∏ k, w a j k (t j k)
  let f (t : Fin n → Fin (p-1) → ZMod p) := ∑ j : Fin n, ∑ k, t j k
  let z (a : I) := pushMass (U a) f (x a)
  have Uz (a : I) (t : Fin n → Fin (p-1) → ZMod p) : 0 ≤ U a t :=
    prod_nonneg (fun j _ => prod_nonneg (fun k _ => wn a j k _))
  have Us (a : I) : ∑ t, U a t = 1 := by
    unfold U
    rw [← Fintype.prod_sum (f := fun (j : Fin n) (t : Fin (p-1) → ZMod p) => ∏ k, w a j k (t k))]
    have h (j : Fin n) : (∑ t : Fin (p-1) → ZMod p, ∏ k, w a j k (t k)) = 1 := by
      rw [← Fintype.prod_sum (f := fun k y => w a j k y)]
      simp [ws]
    simp [h]
  have z0 (a : I) : 0 ≤ z a := by
    unfold z pushMass
    exact sum_nonneg (fun t _ => by split; exact Uz a t; exact le_rfl)
  have z1 (a : I) : z a ≤ 1 := by
    unfold z pushMass
    exact (sum_le_sum (g := U a)
      (fun t _ => by split; exact le_rfl; exact Uz a t)).trans_eq (Us a)
  have hp1 : (1:ℝ) ≤ p := by
    exact_mod_cast (show 1 ≤ p from (Fact.out : p.Prime).one_lt.le)
  change |(∑ t : I → Fin n → Fin (p-1) → ZMod p, if (fun a => f (t a)) = x then ∏ a, U a (t a) else 0)
      - ((p : ℝ)⁻¹)^(Fintype.card I)| ≤ _
  rw [coordinate_product_mass U (fun _ => f) x]
  change |(∏ a, z a) - ((p : ℝ)⁻¹)^(Fintype.card I)| ≤ _
  rw [← show (∏ _a : I, (p:ℝ)⁻¹) = ((p:ℝ)⁻¹)^(Fintype.card I) by simp]
  refine (product_error_le univ z (fun _ => (p:ℝ)⁻¹) z0 z1
      (fun _ => inv_nonneg.mpr (zero_le_one.trans hp1))
      (fun _ => inv_le_one_of_one_le₀ hp1)).trans ?_
  calc
    _ ≤ ∑ _a : I, (1-(p:ℝ)*((1-η)/p)^(p-1))^n :=
      sum_le_sum (fun a _ => finite_block_mixing p (w a) η η1 (wn a) (ws a) (wc a) n (x a))
    _ = _ := by simp [nsmul_eq_mul]

#print axioms finite_joint_block_mixing
#print axioms minorized_conv_contraction
#print axioms common_pair_block_minorization
end KiwiLean.Wave10_3Mixing
