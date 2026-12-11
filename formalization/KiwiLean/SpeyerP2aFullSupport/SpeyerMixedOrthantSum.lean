module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedOrthants

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Filter Set
open scoped BigOperators Topology MonoidAlgebra Classical
variable {G I J : Type*} [CommGroup G] [Fintype I] [DecidableEq I]

theorem finite_witness_sum (φ : ℚ[G] →+* ℝ) (s : Finset J)
    (f : J → G → ℚ) (v : J → ℝ)
    (H : ∀ i∈s, ∃ W : EvalWitness etaLattice φ (f i), W.value=v i) :
    ∃ W : EvalWitness etaLattice φ (∑ i∈s, f i), W.value=∑ i∈s, v i := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨zeroLatticeWitness φ,by simp [zeroLatticeWitness,EvalWitness.value]⟩
  | insert x s hx ih =>
    obtain ⟨X,hX⟩ := H x (Finset.mem_insert_self _ _)
    obtain ⟨W,hW⟩ := ih (fun i hi => H i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert hx,Finset.sum_insert hx]
    exact ⟨X.add W,by rw [EvalWitness.value_add,hX,hW]⟩

theorem orthant_sum_zero_of_periodic (L : Additive G →+ ℝ)
    (s : Finset J) (c : J → AxisGroup I ≃* G) (g : J → G)
    (ha : ∀ j∈s, ∀ i, L (Additive.ofMul (c j (axisGen i))) ≠ 0)
    (p : G) (hp : L (Additive.ofMul p) ≠ 0)
    (hper : ∀ x, (∑ j∈s, orthantTerm (c j) (g j) x) =
      ∑ j∈s, orthantTerm (c j) (g j) (p⁻¹*x)) :
    (∑ j∈s, (∏ i : I, -L (Additive.ofMul (c j (axisGen i))))⁻¹) = 0 := by
  let a (j : J) (i : I) := L (Additive.ofMul (c j (axisGen i)))
  let b (j : J) := L (Additive.ofMul (g j))
  let v (t : ℝ) (j : J) := Real.exp (t*b j) / ∏ i : I, (1-Real.exp (t*a j i))
  have hz (t : ℝ) (ht : t≠0) : (∑ j∈s, v t j)=0 := by
    let φ := expLattice L t
    obtain ⟨W,hW⟩ := finite_witness_sum φ s (fun j => orthantTerm (c j) (g j)) (v t)
      (fun j hj => orthantTerm_eval L t ht (c j) (g j) (ha j hj))
    let P := periodicEval φ (∑ j∈s, orthantTerm (c j) (g j)) p
      (fun x => by simpa only [Finset.sum_apply] using hper x) (expLattice_root_ne L t ht p hp)
    rw [←hW,EvalWitness.value_unique etaLattice_injective W P]
    exact periodicEval_value φ _ p _ _
  have H := tendsto_finsetSum s (fun j hj => exponential_orthant_limit (a j) (ha j hj) (b j))
  have E : (fun t : ℝ => ∑ j∈s, t^(Fintype.card I) * Real.exp (t*b j) /
      (∏ i, (1-Real.exp (t*a j i)))) =ᶠ[𝓝[≠] 0] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    calc
      _ = t^(Fintype.card I) * ∑ j∈s, v t j := by simp [v,Finset.mul_sum,mul_div_assoc]
      _ = 0 := by rw [hz t ht,mul_zero]
  have z : Tendsto (fun _ : ℝ => (0:ℝ)) (𝓝[≠] 0) (𝓝 (0:ℝ)) := tendsto_const_nhds
  exact tendsto_nhds_unique H (z.congr' E.symm)

#print axioms orthant_sum_zero_of_periodic
end KiwiLean.Speyer.Structure
