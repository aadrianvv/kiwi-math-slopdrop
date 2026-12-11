module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedHalfOpen

@[expose] public section

namespace KiwiLean.Speyer.Structure.Cells
open Filter Set
open scoped BigOperators Topology MonoidAlgebra Classical
variable {G I J V : Type*} [CommGroup G] [Fintype I] [Fintype J] [DecidableEq J]
  [AddCommGroup V] [Module ℝ V]

theorem normal_reciprocal_sum_zero (a : I → V →ₗ[ℝ] ℝ) (b : I → ℝ)
    (pointed : ∀ d : V, (∀ i, a i d=0) → d=0)
    (ch : (x : Vertices a b) → V ≃ₗ[ℝ] (↥(active a b x.val) → ℝ))
    (hc : ∀ x d j, ch x d j = a j.val d) (T : V →ₗ[ℝ] ℝ)
    (hT : ∀ (x : Vertices a b) j, T ((ch x).symm (celUnit j))≠0)
    (hn : (cell a b).Nonempty)
    (e : (x : Vertices a b) → J ≃ ↥(active a b x.val))
    (c : Vertices a b → AxisGroup J ≃* G)
    (F : Additive G →+ (V →ₗ[ℝ] ℝ))
    (H : ∀ x (g : G) j, F (Additive.ofMul g) ((ch x).symm (celUnit (e x j))) =
      ((c x).symm g).toAdd j)
    (L : Additive G →+ ℝ) (ha : ∀ x j, L (Additive.ofMul (c x (axisGen j)))≠0)
    (p : G) (hp : L (Additive.ofMul p)≠0)
    (hP : BddBelow (F (Additive.ofMul p) '' cell a b))
    (hN : BddBelow ((-F (Additive.ofMul p)) '' cell a b)) :
    (∑ x : Vertices a b, (∏ j : J, -L (Additive.ofMul (c x (axisGen j))))⁻¹) = 0 := by
  let h (x : Vertices a b) (j : J) := T ((ch x).symm (celUnit (e x j)))
  let g (x : Vertices a b) := c x (axisOffset (h x))
  refine orthant_sum_zero_of_periodic L Finset.univ c g (fun x _ => ha x) p hp ?_
  intro w
  have E (w' : G) (x : Vertices a b) : orthantTerm (c x) (g x) w' =
      if ∀ i, lexPositive (F (Additive.ofMul w') ((ch x).symm (celUnit i)))
        (T ((ch x).symm (celUnit i))) then 1 else 0 := by
    rw [orthant_term_eq_lex_indicator (c x) (h x) (fun j => hT x (e x j))]
    congr 1
    apply propext
    constructor
    · intro K i
      obtain ⟨j,rfl⟩ := (e x).surjective i
      rw [H]
      exact K j
    · intro K j
      rw [←H x w' j]
      exact K (e x j)
  simp only [E]
  have Fw : F (Additive.ofMul (p⁻¹*w)) = F (Additive.ofMul w) + -F (Additive.ofMul p) := by
    change F (-Additive.ofMul p+Additive.ofMul w) = _
    rw [map_add,map_neg,add_comm]
  rw [Fw]
  exact lex_partition_period a b pointed ch hc (F (Additive.ofMul w)) T (-F (Additive.ofMul p)) hT hn hN
    (by simpa only [neg_neg] using hP)

#print axioms normal_reciprocal_sum_zero
end KiwiLean.Speyer.Structure.Cells
