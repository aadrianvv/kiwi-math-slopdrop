import KiwiLean.S0003.ClusterExponent
import KiwiLean.S0003.Exponentiation
import KiwiLean.S0003.VacancyTests

/-! The finite-test vacancy asymptotic follows from a relative
estimate in terms of additive polar capacities of separated
groups. The factor involving angular support functions is proved
here, uniformly in the chart maps and finite subpatterns. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
open Arrangement
namespace Polar

variable {α Ω ι : Type*} [LinearOrder α] [MeasurableSpace Ω] {d : ℕ}

lemma charts_bounded {K : Set (Chart d)} (h : IsCompact K) (Z : Finset (Coord d))
    (ζ : ℝ) : ∃ B : ℝ, ζ ≤ B ∧ ∀ A ∈ K, ∀ x ∈ Z, ‖embed (A x)‖ ≤ B := by
  induction Z using Finset.induction_on with
  | empty => exact ⟨ζ,le_rfl,by simp⟩
  | @insert x Z _ ih =>
    obtain ⟨B,hB,k⟩ := ih
    have H : Continuous (fun A : Chart d => embed (A x)) :=
      (PiLp.continuous_toLp _ _).comp (continuous_id.clm_apply continuous_const)
    obtain ⟨M,q⟩ := h.exists_bound_of_continuousOn H.continuousOn
    refine ⟨max B M,hB.trans (le_max_left _ _),fun A ha y hy => ?_⟩
    rcases Finset.mem_insert.mp hy with rfl|e
    · exact (q A ha).trans (le_max_right _ _)
    exact (k A ha y e).trans (le_max_left _ _)

def totalCost (s : Finset α) (D : α → Chart d) (Y : s → Finset (Coord d)) (u ζ : ℝ) :=
  ∑ x : s, u * clusterCapacity (D x) (Y x) u ζ

variable {E : ι → Experiment α Ω} {P : ι → Measure Ω}
    {A : ι → α → Set Ω} {D : ι → α → Chart d} {T : Finset (Label d) → ι → α → Finset α}
    {c ζ : ℝ} {u : ι → ℝ} {l : Filter ι}

def GroupEstimate (E : ι → Experiment α Ω) (P : ι → Measure Ω)
    (A : ι → α → Set Ω) (D : ι → α → Chart d)
    (T : Finset (Label d) → ι → α → Finset α) (c ζ : ℝ) (u : ι → ℝ) (l : Filter ι) :=
  ∀ k : ℕ, ∀ S, ∀ ε > (0:ℝ), ∀ᶠ i in l, ∀ s ∈ (E i).grid.layer k,
    ∃ v : s → Coord d → α, (∀ x : s, T S i x = (testOffsets c S).image (v x)) ∧
    ∀ Y : s → Finset (Coord d), (∀ x, Y x ⊆ testOffsets c S) →
      |(P i).real (joint (A i) (Mesh.additions s v Y)) /
        exp (-(totalCost s (D i) Y (u i) ζ)) - 1| ≤ ε

theorem vacancy_finite (hd : 3 ≤ d) (zp : 0 ≤ ζ) (large : Tendsto u l atTop)
    (scale : ∀ᶠ i in l, (E i).cap = exp (-baseCost d (u i) ζ))
    {K : Set (Chart d)} (hc : IsCompact K)
    (charts : ∀ᶠ i in l, ∀ x ∈ (E i).grid.sites, D i x ∈ K)
    (state : GroupEstimate E P A D T c ζ u l) :
    ∀ k : ℕ, ∀ S, ∀ ε > (0:ℝ), ∀ᶠ i in l, ∀ s ∈ (E i).grid.layer k,
      ∃ v : s → Coord d → α, (∀ x : s, T S i x = (testOffsets c S).image (v x)) ∧
      ∀ Y : s → Finset (Coord d), (∀ x, Y x ⊆ testOffsets c S) →
        |(P i).real (joint (A i) (Mesh.additions s v Y)) / (E i).cap^k -
          ∏ x : s, Mesh.jointFactor (D i) x (Y x)| ≤ ε := by
  intro k S ε ep
  obtain ⟨B,a,b⟩ := charts_bounded hc (cluster (testOffsets c S)) ζ
  have H := ((large.const_div_atTop (offsetError d B)).const_mul (k:ℝ)).rexp
  rw [mul_zero,exp_zero] at H
  have W := (H.const_mul (ε/2)).add (H.sub_const 1)
  have L := W.eventually (gt_mem_nhds (show ε/2*1+(1-1) < ε by linarith))
  filter_upwards [state k S (ε/2) (by linarith),large.eventually (eventually_gt_atTop 0),
    large.eventually (eventually_ge_atTop (4*B)),charts,scale,L] with i hi hp hg ht he hL
  intro s hs
  obtain ⟨v,hv,q⟩ := hi s hs
  obtain ⟨⟨sub,card⟩,_⟩ := (E i).grid.layer_mem.mp hs
  refine ⟨v,hv,fun Y hY => ?_⟩
  have C (x : s) (y : Coord d) (hy : y ∈ cluster (Y x)) : ‖embed (D i x y)‖ ≤ B :=
    b _ (ht _ (sub x.property)) _ (Finset.insert_subset_insert 0 (hY x) hy)
  have R := product_exp_error (fun x : s => u i * clusterCapacity (D i x) (Y x) (u i) ζ)
    (fun x : s => betaRate d * supportMean (D i x) (Y x)) (q Y hY)
    (fun x => exponent_error _ _ hd hp hg zp a (C x))
    (fun _ => exponent_nonneg _ _ hd)
  rw [Fintype.card_coe,card] at R
  rw [he]
  simp only [Mesh.jointFactor,neg_mul]
  exact R.trans hL.le

end Polar
end KiwiLean.S0003
