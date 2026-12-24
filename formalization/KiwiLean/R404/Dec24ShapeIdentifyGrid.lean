import KiwiLean.R404.Dec24ShapeLebesgueGrid
import KiwiLean.R404.Dec24ShapeLocalAverage

/-! Identify exact lattice densities by smoothing on an actual positive
volume window. No pre-existing marked density or conditional law is assumed. -/
noncomputable section
namespace KiwiLean.R404.Shape
open Set Filter MeasureTheory Finset Metric
open scoped Topology BigOperators Real

theorem common_scaled_atoms_of_tents {σ : Type*} [Nonempty σ] {v:ℝ} (vp:0<v)
    (M : σ→ℕ→ℝ) (u : σ→ℕ→ℕ→ℝ) (n:σ→ℕ→ℕ)
    (mp:∀j i,0<M j i) (large:∀j,Tendsto (M j) atTop atTop)
    (osc:∀ε>0,∃δ>0,∀j,∀ᶠ i in atTop,∀ k:ℕ, |(k:ℝ)/M j i-v|<δ →
      |u j i k-u j i (n j i)|≤ε)
    (averages : ∀ (r : ℝ), (0 < r) → (r < v/2) → ∃ q : ℝ, ∀ j, Tendsto (fun i=>
      ∑ k∈Finset.range (⌊(2*v)*M j i⌋₊+1), (u j i k/M j i)*tent v r ((k:ℝ)/M j i)) atTop (𝓝 q)) :
    ∃A:ℝ,∀j,Tendsto (fun i=>u j i (n j i)) atTop (𝓝 A) := by
  apply common_exact_limit_of_tents
  intro ε ep
  obtain ⟨δ,dp,hδ⟩:=osc ε ep
  let r:=min δ (v/4)
  have rp:0<r:=lt_min dp (by positivity)
  have small:r<v/2:=(min_le_right _ _).trans_lt (by linarith only [vp])
  obtain ⟨q,hq⟩:=averages r rp small
  let I j i:=Finset.range (⌊(2*v)*M j i⌋₊+1)
  let W j i (k : ℕ):=tent v r ((k:ℝ)/M j i)
  let P j i:=∑ k∈I j i,(M j i)⁻¹*W j i k
  let Q j i:=∑ k∈I j i,(u j i k/M j i)*W j i k
  have hp (j:σ):Tendsto (P j) atTop (𝓝 (r^2)):=
    (leb_grid_tent rp (by linarith only [small,vp]) (by linarith only [small,vp] : v+r≤2*v)).comp (large j)
  refine ⟨P,Q,r^2,q,sq_pos_of_pos rp,hp,hq,fun j=>?_⟩
  filter_upwards [hδ j,(hp j).eventually (lt_mem_nhds (sq_pos_of_pos rp))] with i regular mass
  have h:=finite_relative_tent_average (I j i) (fun _=>(M j i)⁻¹) (fun k=>u j i k/M j i) (W j i)
    (u j i (n j i)) ε (fun _ _=>le_max_left ..) mass (by
      intro k _ hne
      have near:|(k:ℝ)/M j i-v|<r:=by
        by_contra! h
        exact hne (tent_eq_zero_of_far (by simpa only [Real.dist_eq] using h))
      have bound:=regular k (near.trans_le (min_le_left _ _))
      rw [←div_eq_mul_inv,←sub_div,abs_div,abs_of_pos (mp j i),←div_eq_mul_inv]
      exact div_le_div_of_nonneg_right bound (mp j i).le)
  exact (abs_sub_comm _ _).trans_le h

#print axioms common_scaled_atoms_of_tents
end KiwiLean.R404.Shape
end
