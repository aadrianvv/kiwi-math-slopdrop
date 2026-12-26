import KiwiLean.S0003.ClusterUpper

/-! Capacity and probability identities at the two ends of the tuple range. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.Polar
open Arrangement Real MeasureTheory Filter
open scoped Topology

variable {α Ω ι : Type*} [LinearOrder α] [MeasurableSpace Ω] {d : ℕ}

omit [LinearOrder α] in
lemma scaled_bound (s : Finset α) (D : α → Chart d) (Y : s → Finset (Coord d))
    {κ r u ζ B : ℝ} (hd : 3 ≤ d) (kp : 0 < κ) (rp : 0 < r)
    (h : 1 ≤ u) (g : 4*B ≤ u) (z : 0 ≤ ζ) (a : ζ ≤ B)
    (v : |clusterError d B| + betaRate d * B ≤ u)
    (b : ∀ i : s, ∀ x ∈ cluster (Y i), ‖embed (D i x)‖ ≤ B) :
    (∑ i, scaledCaps s D Y u ζ κ r i) ≤ (s.card * (2 * κ)) * r^(d-2) := by
  apply (Finset.sum_le_sum (s := Finset.univ) (fun (i : s) _ =>
    mul_le_mul_of_nonneg_left (cluster_upper _ _ hd h g z a v (b i))
      (show 0 ≤ κ*r^(d-2) by positivity))).trans
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
  exact le_of_eq (by ring)

lemma empty_offsets (c ζ u : ℝ) (S : Finset (Label d)) (A : α → Set Ω) (D : α → Chart d)
    (P : Measure Ω) [IsProbabilityMeasure P] (ε : ℝ) (he : 0 < ε) :
    ∃ v : (∅ : Finset α) → Coord d → α,
      ∀ Y : (∅ : Finset α) → Finset (Coord d), (∀ x, Y x ⊆ testOffsets c S) →
      |P.real (joint A (Mesh.additions ∅ v Y)) /
        exp (-(totalCost ∅ D Y u ζ)) - 1| ≤ ε := by
  refine ⟨fun j _ => j.val,fun Y _ => ?_⟩
  simpa [Mesh.additions,joint,totalCost,probReal_univ] using he.le

end KiwiLean.S0003.Polar
