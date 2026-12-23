import KiwiLean.S0012.SpineL2Identity
import KiwiLean.S0012.GenerationAE
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Composition of the exact limit-uniform depth averaging operators on
real measurable observables. It holds on a full-probability set, with
no abstract operator or oracle assumed. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section

theorem generationTestReal_zero (T : Tree) (f : Tree→ℝ) : generationTestReal T 0 f=f T := by
  simp [generationTestReal,level]

theorem generationTestReal_succ (T : Tree) (n : ℕ) (f : Tree→ℝ) :
    generationTestReal T (n+1) f=∑ i∈Finset.range (T []),generationTestReal (below T [i]) n f := by
  unfold generationTestReal
  rw [level_succ_root,Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_image (fun _ _ _ _ h => List.cons.inj h |>.2)]
    apply Finset.sum_congr rfl
    intro v _
    rw [below_below]; rfl
  · intro i _ j _ hne
    apply Finset.disjoint_left.mpr
    intro v hi hj
    obtain ⟨a,_,ha⟩:=Finset.mem_image.mp hi
    obtain ⟨b,_,hb⟩:=Finset.mem_image.mp hj
    exact hne (List.cons.inj (ha.trans hb.symm)).1

theorem generationTestReal_add (T : Tree) (n k : ℕ) (f : Tree→ℝ) :
    generationTestReal T (n+k) f=generationTestReal T n (fun U=>generationTestReal U k f) := by
  induction n generalizing T with
  | zero => simp [generationTestReal_zero]
  | succ n ih =>
    rw [Nat.succ_add,generationTestReal_succ,generationTestReal_succ]
    exact Finset.sum_congr rfl fun i _=>ih (below T [i])

theorem spine_real_semigroup (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (w g : Tree→ℝ) (hw : Measurable w)
    (m : ℝ) (hm : 0<m) (n k : ℕ)
    (hwp : ∀ᵐ T ∂gw ν,0<w T)
    (hSum : ∀ j,∀ᵐ T ∂gw ν,generationTestReal T j w=m^j*w T) :
    ∀ᵐ T ∂gw ν,spineAverageReal w (spineAverageReal w g k) n T=spineAverageReal w g (n+k) T := by
  let A : Set Tree := {T | 0<w T ∧ generationTestReal T k w=m^k*w T}
  have hA : MeasurableSet A := (measurableSet_lt measurable_const hw).inter
    (measurableSet_eq_fun (measurable_generationTestReal k hw) (hw.const_mul (m^k)))
  have ha : ∀ᵐ T ∂gw ν,T∈A := by
    filter_upwards [hwp,hSum k] with T ht hs
    exact ⟨ht,hs⟩
  have H := ae_every_legal_descendant ν A hA ha
  filter_upwards [H,hwp,hSum n,hSum (n+k)] with T ht hwpos hn hnk
  unfold spineAverageReal
  rw [hn,hnk,pow_add,generationTestReal_add]
  have e : generationTestReal T n (fun U=>w U*(generationTestReal U k (fun V=>w V*g V)/generationTestReal U k w)) =
      (generationTestReal T n (fun U=>generationTestReal U k (fun V=>w V*g V)))/(m^k) := by
    unfold generationTestReal
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro v hv
    have q : 0<w (below T v) ∧ generationTestReal (below T v) k w=m^k*w (below T v) := ht n v hv
    -- Fold the inner finite sums back before rewriting their denominators.
    change w (below T v)*(generationTestReal (below T v) k (fun V=>w V*g V)/generationTestReal (below T v) k w)=_
    rw [q.2]
    field_simp [hm.ne',q.1.ne']
    rfl
  rw [e]
  field_simp [hm.ne',hwpos.ne']
  <;> ring

#print axioms spine_real_semigroup
end
end KiwiLean.S0012
