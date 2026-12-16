import KiwiLean.R404.TriangularPatchCoverCounts
import KiwiLean.R404.TriangularGlobalPatchBudget

/-! Literal §8 global patch cover: an exterior cluster inside the
shield rectangle and k wired interior counts have the checked
first/fourth conditional moment budget, from the local estimates. -/

noncomputable section

set_option maxRecDepth 2000

open Set Filter MeasureTheory ProbabilityTheory Finset
open scoped ENNReal Classical Topology ProbabilityTheory

namespace KiwiLean.R404.Triangular

private theorem patchOriginCount_fourth_integrable_on_finite
    (μ : Measure Config) [IsFiniteMeasure μ] (z : Site) (t : ℕ) :
    Integrable (fun ω => patchOriginCount z t ω ^ 4) μ := by
  apply (integrable_const ((Fintype.card (boxAround 0 t):ℝ)^4)).mono'
    ((patchOriginCount_measurable z t).pow_const 4).aestronglyMeasurable
  apply ae_of_all
  intro ω
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (patchOriginCount_nonneg z t ω) _)]
  apply pow_le_pow_left₀ (patchOriginCount_nonneg z t ω)
  calc
    _ ≤ ∑ _x : boxAround 0 t, (1:ℝ) := Finset.sum_le_sum (fun x _ => by
      by_cases h : z+x.val ∈ originCluster ω <;> simp [h])
    _ = _ := by simp

private def subsetOptionEmbedding {α : Type*} {R S : Finset α} (h : S ⊆ R) : ↥S ↪ Option ↥R where
  toFun j := some ⟨j.val, h j.property⟩
  inj' _ _ hab := Subtype.ext (congrArg (fun j : ↥R => j.val) (Option.some.inj hab))

/-- The arithmetic of adding one anchored patch to a finite remote cover. -/
private theorem patch_budget_of_finite_covers {α Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {k m b : ℕ} (R : Finset α) (S : Fin k → Finset α) (hS : ∀ i, S i ⊆ R)
    (hCard : ∀ i, (S i).card ≤ m) (hR : R.card+1 ≤ b*k)
    {C L : ℝ} (hC : 0 ≤ C) (hL : 0 < L)
    (anchor : Ω → ℝ) (remote : α → Ω → ℝ) (W : Ω → ℝ) (X : Fin k → Ω → ℝ)
    (ha0 : ∀ ω, 0 ≤ anchor ω) (hr0 : ∀ j ∈ R, ∀ ω, 0 ≤ remote j ω)
    (hX0 : ∀ i ω, 0 ≤ X i ω)
    (hWI : Integrable W μ) (hXI : ∀ i, Integrable (fun ω => X i ω ^ 4) μ)
    (haI : Integrable (fun ω => anchor ω ^ 4) μ)
    (hrI : ∀ j ∈ R, Integrable (fun ω => remote j ω ^ 4) μ)
    (haM : (∫ ω, anchor ω ^ 4 ∂μ) ≤ C*L^4)
    (hrM : ∀ j ∈ R, (∫ ω, remote j ω ^ 4 ∂μ) ≤ C*L^4)
    (hW : ∀ᵐ ω ∂μ, W ω ≤ anchor ω + ∑ j ∈ R, remote j ω)
    (hX : ∀ i, ∀ᵐ ω ∂μ, X i ω ≤ ∑ j ∈ S i, remote j ω) :
    (∫ ω, W ω/L ∂μ) + (∑ i, ∫ ω, (X i ω/L)^4 ∂μ) ≤
      ((b:ℝ)*(1+C)+(m:ℝ)^5*C)*(k:ℝ) := by
  let J := Option ↥R
  let patch (j : J) (ω : Ω) : ℝ := j.elim (anchor ω) (fun j => remote j.val ω)
  let emb (i : Fin k) := subsetOptionEmbedding (hS i)
  let cover (i : Fin k) : Finset J := Finset.univ.map (emb i)
  have hc (i : Fin k) : (cover i).card ≤ m := by
    simpa only [cover,Finset.card_map,Finset.card_univ,Fintype.card_coe] using hCard i
  have hj : Fintype.card J ≤ b*k := by simpa only [J,Fintype.card_option,Fintype.card_coe] using hR
  have sumAll (ω : Ω) : (∑ j : J, patch j ω) = anchor ω + ∑ j ∈ R, remote j ω := by
    rw [Fintype.sum_option]
    change anchor ω + (∑ j : ↥R, remote j.val ω) = _
    exact congrArg (anchor ω + ·) (Finset.sum_coe_sort R fun j => remote j ω)
  have sumCover (i : Fin k) (ω : Ω) : (∑ j ∈ cover i, patch j ω) =
      ∑ j ∈ S i, remote j ω := by
    change (∑ j ∈ (Finset.univ : Finset ↥(S i)).map (emb i), patch j ω) = _
    rw [Finset.sum_map]
    exact Finset.sum_coe_sort (S i) fun j => remote j ω
  refine reservoir_patch_budget μ patch W X cover hc (by simp) hj hC hL ?_ hX0 hWI hXI ?_ ?_ ?_ ?_
  · intro j ω
    cases j with
    | none => exact ha0 ω
    | some j => exact hr0 j.val j.property ω
  · intro j
    cases j with
    | none => exact haI
    | some j => exact hrI j.val j.property
  · intro j
    cases j with
    | none => exact haM
    | some j => exact hrM j.val j.property
  · filter_upwards [hW] with ω hw
    exact hw.trans_eq (sumAll ω).symm
  · intro i
    filter_upwards [hX i] with ω hx
    exact hx.trans_eq (sumCover i ω).symm

set_option linter.constructorNameAsVariable false in
/-- All counting and aggregation in (17), with the actual shield
rectangle, actual local patch counts and the literal origin cluster.
A typical exterior record is obtained from this expectation bound
by the separate conditional Markov step. -/
theorem actual_reservoir_patch_budget
    (μ : Measure Config) [IsProbabilityMeasure μ] {k l : ℕ} (hk : 0 < k) (hl : 100 ≤ l)
    (W : Config → ℕ) (X : Fin k → Config → ℕ)
    (hWI : Integrable (fun ω => (W ω : ℝ)) μ)
    (hXI : ∀ i, Integrable (fun ω => (X i ω : ℝ)^4) μ)
    (hW : ∀ᵐ ω ∂μ, W ω ≤ (originCluster ω ∩ reservoirShieldRectangle k l).ncard)
    (hX : ∀ i, ∀ᵐ ω ∂μ, X i ω ≤
      (originCluster ω ∩ boxAround (positivityReservoirCenter l (i.val+1)) l).ncard)
    {C : ℝ} (hC : 0 ≤ C)
    (anchor : (∫ ω, truncatedVolume ((l/10:ℕ):ℝ) ω ^ 4 ∂μ) ≤ C*(l:ℝ)^(4*volumeExponent))
    (remote : ∀ j ∈ remoteReservoirPatchIndices k l,
      (∫ ω, patchOriginCount (patchCenter (reservoirPatchStep l) j)
        (reservoirPatchStep l) ω ^ 4 ∂μ) ≤ C*(l:ℝ)^(4*volumeExponent)) :
    (∫ ω, (W ω:ℝ)/(l:ℝ)^volumeExponent ∂μ) +
      (∑ i, ∫ ω, ((X i ω:ℝ)/(l:ℝ)^volumeExponent)^4 ∂μ) ≤
      ((20000001:ℝ)*(1+C)+((405:ℝ)^2)^5*C)*(k:ℝ) := by
  let R := remoteReservoirPatchIndices k l
  let S (i : Fin k) := reservoirBoxPatchIndices k l (positivityReservoirCenter l (i.val+1))
  let t := reservoirPatchStep l
  let L := (l:ℝ)^volumeExponent
  have hl0 : 0 < (l:ℝ) := by exact_mod_cast (show 0 < l by omega)
  have hL : 0 < L := Real.rpow_pos_of_pos hl0 _
  have hPow : L^4 = (l:ℝ)^(4*volumeExponent) := by
    dsimp [L]
    rw [← Real.rpow_natCast,← Real.rpow_mul hl0.le]
    congr 1
    norm_num
    ring
  have sub (i : Fin k) : S i ⊆ R := by
    exact Finset.filter_subset
      (fun j => latticeDist (positivityReservoirCenter l (i.val+1)) (patchCenter t j) ≤ l+t) R
  have hCard (i : Fin k) : (S i).card ≤ 405^2 :=
    reservoirBoxPatchIndices_card (k := k) hl (positivityReservoirCenter l (i.val+1))
  have hj : R.card+1 ≤ 20000001*k := by
    have H : R.card ≤ 10000000*(k+1) := remoteReservoirPatchIndices_card k l
    omega
  have hCovW : ∀ᵐ ω ∂μ, (W ω:ℝ) ≤
      truncatedVolume ((l/10:ℕ):ℝ) ω + ∑ j ∈ R, patchOriginCount (patchCenter t j) t ω := by
    filter_upwards [hW] with ω hw
    exact (by exact_mod_cast hw : (W ω:ℝ) ≤ ((originCluster ω ∩ reservoirShieldRectangle k l).ncard:ℝ)).trans
      (shield_originCount_le_anchored_and_remote_patches hl ω)
  have hCovX (i : Fin k) : ∀ᵐ ω ∂μ, (X i ω:ℝ) ≤
      ∑ j ∈ S i, patchOriginCount (patchCenter t j) t ω := by
    filter_upwards [hX i] with ω hx
    exact (by exact_mod_cast hx :
      (X i ω:ℝ) ≤ ((originCluster ω ∩ boxAround (positivityReservoirCenter l (i.val+1)) l).ncard:ℝ)).trans
        (reservoir_originCount_le_remote_patches hl (by omega) (by omega) ω)
  have hA : (∫ ω, truncatedVolume ((l/10:ℕ):ℝ) ω ^ 4 ∂μ) ≤ C*L^4 := by
    rw [hPow]
    exact anchor
  have hM : ∀ j ∈ R,
      (∫ ω, patchOriginCount (patchCenter t j) t ω ^ 4 ∂μ) ≤ C*L^4 := by
    change ∀ j ∈ remoteReservoirPatchIndices k l,
      (∫ ω, patchOriginCount (patchCenter (reservoirPatchStep l) j)
        (reservoirPatchStep l) ω ^ 4 ∂μ) ≤ C*L^4
    rw [hPow]
    exact remote
  generalize hR : R = RR at sub hj hM hCovW
  generalize hS : S = SS at sub hCard hCovX
  have H := patch_budget_of_finite_covers (α := Site) (Ω := Config) (k := k)
    (m := (405:ℕ)^2) (b := 20000001) μ RR SS sub hCard hj (C := C) (L := L) hC hL
    (truncatedVolume ((l/10:ℕ):ℝ)) (fun j => patchOriginCount (patchCenter t j) t)
    (fun ω => (W ω:ℝ)) (fun i ω => (X i ω:ℝ))
    (truncatedVolume_nonneg _) (fun j _ => patchOriginCount_nonneg _ _)
    (fun _ _ => Nat.cast_nonneg _) hWI hXI (integrable_truncatedVolume_pow _ _ μ)
    (fun j _ => patchOriginCount_fourth_integrable_on_finite μ _ _)
    hA hM hCovW hCovX
  push_cast at H
  rw [show (405:ℝ)^2 = 164025 by norm_num]
  exact H

#print axioms actual_reservoir_patch_budget

end KiwiLean.R404.Triangular

