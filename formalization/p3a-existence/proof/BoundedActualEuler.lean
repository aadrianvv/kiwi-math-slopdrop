import ValuationOrderBridge
import BoundedEulerFromRadial
import JointEulerEquation
namespace KiwiLean.P3a
open ArithmeticFunction
open scoped BigOperators

noncomputable def eulerPacket (E : Multiset (ℕ×ℤ)) (hE : ∀ a∈E,0<a.1) : ArithmeticFunction ℤ :=
  (E.attach.map (fun a => divisorDelta a.val.1 (hE a.val a.2).ne' a.val.2)).sum

theorem eulerPacket_apply (E : Multiset (ℕ×ℤ)) (hE : ∀ a∈E,0<a.1) (n : ℕ) :
    eulerPacket E hE n = (E.map (fun a => if n=a.1 then a.2 else 0)).sum := by
  classical
  let ev : ArithmeticFunction ℤ →+ ℤ :=
    { toFun := fun g => g n, map_zero' := rfl, map_add' := fun _ _ => rfl }
  change ev (eulerPacket E hE) = _
  unfold eulerPacket
  rw [map_multiset_sum, Multiset.map_map]
  have H (a : {x // x∈E}) : ev (divisorDelta a.val.1 (hE a.val a.2).ne' a.val.2) =
      (if n=a.val.1 then a.val.2 else 0) := rfl
  simp_rw [Function.comp_def,H]
  let F (a : ℕ×ℤ) := if n=a.1 then a.2 else 0
  change (E.attach.map (F ∘ Subtype.val)).sum = (E.map F).sum
  rw [←Multiset.map_map,Multiset.attach_map_val]

theorem clippedDifference_add_fun {S : Type*} [DecidableEq S]
    (T : Finset S) (f g : (S→ℕ)→ℝ) (v : S→ℕ) :
    clippedDifference T (fun x => f x+g x) v =
      clippedDifference T f v + clippedDifference T g v := by
  simp only [clippedDifference,mul_add,Finset.sum_add_distrib]

theorem clippedDifference_packet_tail {S A : Type*} [Fintype S] [DecidableEq S]
    (E : Multiset A) (u : A→S→ℕ) (c : A→ℝ) (v : S→ℕ) :
    clippedDifference Finset.univ (fun j => (E.map (fun a => if j≤u a then c a else 0)).sum) (v+1) =
      (-1:ℝ)^Fintype.card S * (E.map (fun a => if v=u a then c a else 0)).sum := by
  classical
  induction E using Multiset.induction_on with
  | empty => simp [clippedDifference]
  | cons a E ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons]
    rw [clippedDifference_add_fun,clippedDifference_indicator_mul,ih,mul_add]
    by_cases ha : v=u a <;> simp [ha]

theorem eulerPacket_lattice (S : Finset ℕ) (hS : ∀ p∈S,p.Prime)
    (E : Multiset (ℕ×ℤ)) (hE : ∀ a∈E,0<a.1) (hES : ∀ a∈E,a.1.primeFactors⊆S) (v : S→ℕ) :
    (eulerPacket E hE (valuationProduct S v):ℝ) =
      (E.map (fun a => if v=valuationVector S a.1 then (a.2:ℝ) else 0)).sum := by
  classical
  have H := congrArg (Int.castRingHom ℝ) (eulerPacket_apply E hE (valuationProduct S v))
  rw [map_multiset_sum, Multiset.map_map] at H
  refine H.trans ?_
  apply congrArg (fun T : Multiset ℝ => T.sum)
  apply Multiset.map_congr rfl
  intro a ha
  have h : valuationProduct S v = a.1 ↔ v=valuationVector S a.1 := by
    constructor
    · intro he
      rw [← he,valuationProduct_vector_self S hS v]
    · intro he
      rw [he,valuationProduct_vector S (hE a ha).ne' (hES a ha)]
  dsimp only [Function.comp_apply]
  by_cases hv : v=valuationVector S a.1
  · rw [ite_eq_left hv,ite_eq_left (h.mpr hv)]
    rfl
  · rw [ite_eq_right hv,ite_eq_right (fun he => hv (h.mp he)),_root_.map_zero]

theorem valuation_euler_bound_from_packet {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι→ℕ) (hw : ∀ i, 0<w i) (S : Finset ℕ) (hS : ∀ p∈S,p.Prime)
    (hW : ∀ i,(w i).primeFactors⊆S)
    (E : Multiset (ℕ×ℤ)) (hE : ∀ a∈E,0<a.1) (hES : ∀ a∈E,a.1.primeFactors⊆S)
    (e : ArithmeticFunction ℤ)
    (he : (∑ i, divisorDelta (w i) (hw i).ne' 1) * e = eulerPacket E hE)
    (f : ℕ→ℝ) (M : ℝ) (hf : ∀ n>0, |f n|≤M)
    (hRad : ∀ n>0, (∑ i,f (n/n.gcd (w i))) =
      ((E.map (fun a => if n∣a.1 then a.2 else 0)).sum:ℝ)) :
    ∀ v : S→ℕ, |(e (valuationProduct S v):ℝ)| ≤ (2:ℝ)^Fintype.card S*M := by
  classical
  let F (v : S→ℕ) := f (valuationProduct S v)
  let sg := (-1:ℝ)^Fintype.card S
  let g (v : S→ℕ) := clippedDifference Finset.univ F (v+1)
  have hc (v : S→ℕ) : (∑ i, if valuationVector S (w i)≤v then g (v-valuationVector S (w i)) else 0) =
      sg*(eulerPacket E hE (valuationProduct S v):ℝ) := by
    have H := congrArg (fun k => clippedDifference Finset.univ k (v+1))
      (funext (radial_order_on_valuation_lattice w hw S hS E hE f hRad))
    rw [clippedDifference_linear_sum] at H
    simp_rw [clippedDifference_shift_to_ordinary] at H
    rw [clippedDifference_packet_tail,←eulerPacket_lattice S hS E hE hES] at H
    exact H
  have ht (v : S→ℕ) : (∑ i, if valuationVector S (w i)≤v then
      (e (valuationProduct S (v-valuationVector S (w i))):ℝ) else 0) =
      (eulerPacket E hE (valuationProduct S v):ℝ) := by
    exact_mod_cast valuation_euler_recurrence w hw e _ he S hS hW v
  have hh (v : S→ℕ) : (∑ i, if valuationVector S (w i)≤v then
      g (v-valuationVector S (w i))-sg*(e (valuationProduct S (v-valuationVector S (w i))):ℝ) else 0)=0 := by
    have H (i : ι) : (if valuationVector S (w i)≤v then
      g (v-valuationVector S (w i))-sg*(e (valuationProduct S (v-valuationVector S (w i))):ℝ) else 0) =
        (if valuationVector S (w i)≤v then g (v-valuationVector S (w i)) else 0) -
        sg*(if valuationVector S (w i)≤v then (e (valuationProduct S (v-valuationVector S (w i))):ℝ) else 0) := by
      split_ifs <;> simp
    simp_rw [H,Finset.sum_sub_distrib,←Finset.mul_sum,hc,ht,sub_self]
  have H := valuation_weight_kernel_injective w hw S hS hW
    (fun v => g v-sg*(e (valuationProduct S v):ℝ)) hh
  intro v
  have hb := clippedDifference_bound (Finset.univ : Finset S) F M
    (fun v => hf _ (valuationProduct_pos S hS v)) (v+1)
  change |g v| ≤ _ at hb
  rw [sub_eq_zero.mp (H v),abs_mul,show |sg|=1 by simp [sg,abs_pow],one_mul,
    Finset.card_powerset,Finset.card_univ,Nat.cast_pow,Nat.cast_ofNat] at hb
  exact hb

#print axioms valuation_euler_bound_from_packet
end KiwiLean.P3a
