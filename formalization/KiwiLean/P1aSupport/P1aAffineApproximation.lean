module

public import KiwiLean.P1aSupport.P1aApproximatePartitions

@[expose] public section

namespace KiwiLean.P1a
open Filter
open scoped RealInnerProductSpace Topology BigOperators

/-- If a point within distance ε has the prescribed affine maximum,
the original point lies within ε of the correct side of the normalized bisector. -/
theorem affine_bisector_approximation
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (v : V) (b ε : ℝ) (hv : v≠0) (x y : V)
    (hxy : ‖y-x‖≤ε) (hy : b≤⟪v,y⟫) :
    b/‖v‖ ≤ ⟪(‖v‖⁻¹ : ℝ) • v,x⟫+ε := by
  have hn := norm_pos_iff.mpr hv
  have h := norm_inner_le_norm (𝕜 := ℝ) v (y-x)
  rw [inner_sub_right,Real.norm_eq_abs] at h
  have hl := (abs_le.mp h).2
  have hh := mul_le_mul_of_nonneg_left hxy hn.le
  rw [real_inner_smul_left,←div_eq_inv_mul]
  apply (div_le_iff₀ hn).2
  have he : (⟪v,x⟫ / ‖v‖ + ε)*‖v‖=⟪v,x⟫+ε*‖v‖ := by field_simp
  rw [he]
  nlinarith

/-- Conversion of supported point-ball representatives in affine cells
to the approximate hyperplanes required by the limiting argument. -/
theorem approximate_bisectors_of_affine_representatives
    {V P X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (pos : X→V) (mass : ℕ→P→X→ℝ) (ε : ℕ→ℝ)
    (v : ℕ→P→V) (a : ℕ→P→ℝ) (hv : ∀ n,Function.Injective (v n))
    (hrep : ∀ n l x,0<mass n l x → ∃ y : V, ‖y-pos x‖≤ε n ∧
      ∀ m, ⟪v n m,y⟫+a n m ≤ ⟪v n l,y⟫+a n l) :
    ∀ l m : P,l≠m → ∃ (u : ℕ→V) (b : ℕ→ℝ),
      (∀ n,‖u n‖=1) ∧
      (∀ n x, 0<mass n l x → b n≤⟪u n,pos x⟫+ε n) ∧
      (∀ n x, 0<mass n m x → ⟪u n,pos x⟫≤b n+ε n) := by
  intro l m hlm
  let Vdiff (n : ℕ) := v n l-v n m
  let Bdiff (n : ℕ) := a n m-a n l
  let u (n : ℕ) := (‖Vdiff n‖⁻¹ : ℝ) • Vdiff n
  let b (n : ℕ) := Bdiff n/‖Vdiff n‖
  have hd (n : ℕ) : Vdiff n≠0 := sub_ne_zero.mpr (fun h => hlm (hv n h))
  have hn (n : ℕ) := norm_pos_iff.mpr (hd n)
  refine ⟨u,b,?_,?_,?_⟩
  · intro n
    simp [u,norm_smul,(hn n).ne']
  · intro n x hx
    obtain ⟨y,hy,hC⟩ := hrep n l x hx
    apply affine_bisector_approximation _ _ _ (hd n) _ y hy
    simp only [Vdiff,Bdiff,inner_sub_left]
    have := hC m
    linarith
  · intro n x hx
    obtain ⟨y,hy,hC⟩ := hrep n m x hx
    have H := affine_bisector_approximation (-Vdiff n) (-Bdiff n) (ε n)
      (neg_ne_zero.mpr (hd n)) (pos x) y hy (by
        simp only [Vdiff,Bdiff,inner_neg_left,inner_sub_left]
        have := hC l
        linarith)
    rw [norm_neg,neg_div,smul_neg,inner_neg_left] at H
    change ⟪u n,pos x⟫≤b n+ε n
    change -(b n)≤-⟪u n,pos x⟫+ε n at H
    linarith

/-- The non-topological end of the smoothed prime partition proof. -/
theorem partition_of_smoothed_affine_allocations
    {V P C : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype C] [DecidableEq C]
    (X : Finset V) (col : V→C) (hGP : InGeneralPosition X)
    (d k : ℕ) (hd : 0<d) (hdk : d≤k)
    (mass : ℕ → P → Point X → ℝ) (err ε : ℕ→ℝ)
    (hm : ∀ n l x,0≤mass n l x ∧ mass n l x≤1)
    (hpoint : ∀ n x,∑ l,mass n l x=1)
    (hcell : ∀ l,Tendsto (fun n => ∑ x,mass n l x) atTop (𝓝 (k:ℝ)))
    (herr : Tendsto err atTop (𝓝 0)) (hε : Tendsto ε atTop (𝓝 0))
    (hcap : ∀ n l,(d:ℝ)≤cappedMass (colorMass (fun x : Point X => col x.val) (mass n l))+err n)
    (v : ℕ→P→V) (a : ℕ→P→ℝ) (hv : ∀ n,Function.Injective (v n))
    (hrep : ∀ n l x,0<mass n l x → ∃ y : V, ‖y-x.val‖≤ε n ∧
      ∀ m, ⟪v n m,y⟫+a n m ≤ ⟪v n l,y⟫+a n l) :
    ∃ assign : Point X → P,
      (∀ l,(assignedCell assign l).card=k ∧ d≤((assignedCell assign l).image col).card) ∧
      ∀ l m : P,l≠m →
        Disjoint (convexHull ℝ (assignedCell assign l : Set V))
          (convexHull ℝ (assignedCell assign m : Set V)) :=
  partition_of_approximate_proportions X col hGP d k hd hdk mass err ε
    hm hpoint hcell herr hε hcap (approximate_bisectors_of_affine_representatives
      (fun x : Point X => x.val) mass ε v a hv hrep)

#print axioms partition_of_smoothed_affine_allocations
#print axioms approximate_bisectors_of_affine_representatives
end KiwiLean.P1a
