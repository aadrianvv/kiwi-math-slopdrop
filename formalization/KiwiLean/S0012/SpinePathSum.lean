import KiwiLean.S0012.SpinePathProduct
import KiwiLean.S0012.Generation

/-! Literal legal finite paths give precisely the recursively computed
stationary-spine test. There is no abstract path-space probability axiom. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section

def spinePathMass (w : Tree→ℝ) (m : ℝ≥0∞) (T : Tree) : Address→ℝ≥0∞
  | [] => 1
  | i::v => (ENNReal.ofReal (w (below T [i]))/(m*ENNReal.ofReal (w T)))*
      spinePathMass w m (below T [i]) v

def innovationPathProduct (w : Tree→ℝ) (g : ℝ→ℝ≥0∞) (T : Tree) : Address→ℝ≥0∞
  | [] => 1
  | i::v => g (sideWeight w (T []) i (forest [] T))*
      innovationPathProduct w g (below T [i]) v

theorem spinePathProduct_eq_sum (w : Tree→ℝ) (m : ℝ≥0∞) (f : Tree→ℝ≥0∞)
    (g : ℝ→ℝ≥0∞) (n : ℕ) (T : Tree) :
    spinePathProduct w m f g n T=∑ v∈level T n,
      spinePathMass w m T v*innovationPathProduct w g T v*f (below T v) := by
  induction n generalizing T with
  | zero => simp [spinePathProduct,level,spinePathMass,innovationPathProduct]
  | succ n ih =>
    rw [level_succ_root,Finset.sum_biUnion]
    · unfold spinePathProduct
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_image (fun _ _ _ _ h=>List.cons.inj h |>.2)]
      change (ENNReal.ofReal (w (below T [i]))/(m*ENNReal.ofReal (w T)))*
        (spinePathProduct w m f g n (below T [i])*g (sideWeight w (T []) i (forest [] T)))=_
      rw [ih]
      simp_rw [spinePathMass,innovationPathProduct,below_below]
      rw [mul_comm (∑ _v∈level (below T [i]) n, _) _,←mul_assoc,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      ac_rfl
    · intro i _ j _ hne
      apply Finset.disjoint_left.mpr
      intro v hi hj
      obtain ⟨a,_,ha⟩:=Finset.mem_image.mp hi
      obtain ⟨b,_,hb⟩:=Finset.mem_image.mp hj
      exact hne (List.cons.inj (ha.trans hb.symm)).1

#print axioms spinePathProduct_eq_sum
end
end KiwiLean.S0012
