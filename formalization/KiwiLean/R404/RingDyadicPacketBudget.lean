import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
/-! An actual two-child absorption, with the mesh cutoff allowed to vary
at EVERY finite level. A uniform budget at each fixed level is the output;
no unjustified uniformity in levels or exchange of two infinite limits. -/
noncomputable section
namespace KiwiLean.R404.RingTransfer
open Finset Filter
open scoped BigOperators
theorem double_parent_sum (m:ℕ)(v:ℕ→ℝ):
    ∑i∈range (2*m),v (i/2)=2*(∑i∈range m,v i):=by
  induction m with
  | zero=>simp
  | succ m ih=>
    rw [show 2*(m+1)=(2*m+1)+1 by omega,sum_range_succ,sum_range_succ,ih,sum_range_succ,
      show 2*m/2=m by omega,show (2*m+1)/2=m by omega]
    ring
theorem dyadic_packet_budget {α:Type*}(l:Filter α)(v:ℕ→ℕ→α→ℝ)(B:ℝ)
    (base:∀ᶠx in l,v 0 0 x≤2*B)
    (step:∀k:ℕ,∀ᶠx in l,∃w:ℕ→ℝ,(∑i∈range (2*(2^k)),w i)≤B ∧
       ∀i<2*(2^k),v (k+1) i x≤w i+v k (i/2) x/4):
    ∀k:ℕ,∀ᶠx in l,(∑i∈range (2^k),v k i x)≤2*B:=by
  intro k
  induction k with
  | zero=>simpa using base
  | succ k ih=>
    filter_upwards [ih,step k] with x old next
    obtain ⟨w,ws,price⟩:=next
    have low: (∑i∈range (2*(2^k)),v (k+1) i x)≤
        (∑i∈range (2*(2^k)),w i)+(2*(∑i∈range (2^k),v k i x))/4:=by
      calc
        _ ≤ ∑i∈range (2*(2^k)),(w i+v k (i/2) x/4):=sum_le_sum (fun i hi=>price i (mem_range.mp hi))
        _ = _:=by rw [sum_add_distrib,←sum_div,double_parent_sum (2^k) (fun i=>v k i x)]
    rw [show (2:ℕ)^(k+1)=2*2^k by rw [pow_succ,Nat.mul_comm]]
    linarith only [low,ws,old]
#print axioms double_parent_sum
#print axioms dyadic_packet_budget
end KiwiLean.R404.RingTransfer
