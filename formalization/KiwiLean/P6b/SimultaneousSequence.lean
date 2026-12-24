import KiwiLean.P6b.SimultaneousUpper
import KiwiLean.P6b.BranchProjection
import KiwiLean.P6b.RecordUpper

/-! Any fixed-codimension projection under the original graph and
partition hypotheses. The common-neighbor conditions are measured
before deleting the exceptional vertices. -/
namespace KiwiLean.P6b.Fibers
open KiwiLean.P6a KiwiLean.P6b.TwoPart KiwiLean.P6b.Deletion Finset Filter
open scoped Topology Classical
noncomputable section

variable {U I : Type} [Fintype U] [DecidableEq U] [Fintype I] [DecidableEq I] [Nonempty I]
  {V W : ℕ → Type} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
  [∀ j, Fintype (W j)] [∀ j, DecidableEq (W j)]
  {v : I → ℝ} {η ξ : ℝ}

omit [Fintype I] [Nonempty I] in
theorem linked_of_common
    (G : ∀ j, SimpleGraph (V j)) (e : ∀ j, W j ⊕ U ≃ V j)
    (F : SimpleGraph U) (J : U → Finset I) (c : ∀ j, V j → I)
    (hn : Tendsto (fun j ↦ (Fintype.card (V j):ℝ)) atTop atTop)
    (hη : 0 < η)
    (he : ∀ᶠ j in atTop, ∀ u w, F.Adj u w →
      J u = J w ∧ (G j).Adj (returned (e j) u) (returned (e j) w))
    (hsize : ∀ᶠ j in atTop, ∀ t ∈ tests F, ∀ i ∉ J t.1,
      η * Fintype.card (V j) ≤
      ((pairNeighbors (G j) (c j) (returned (e j) t.1) (returned (e j) t.2) i).card:ℝ)) :
    ∀ᶠ j in atTop, Linked (G j) (e j) F (c j ∘ baseMap (e j)) J (η/2) := by
  filter_upwards [he,hsize,hn.eventually (eventually_ge_atTop ((Fintype.card U:ℝ)/(η/2)))]
    with j he' hs hN
  refine ⟨he',?_⟩
  intro t ht i hi
  let A := pairNeighbors (G j) (c j) (returned (e j) t.1) (returned (e j) t.2) i
  have hc : Fintype.card (V j) = Fintype.card (W j) + Fintype.card U :=
    (Fintype.card_congr (e j)).symm.trans Fintype.card_sum
  have hb : (A.card:ℝ) ≤ ((backset (baseMap (e j)) A).card:ℝ)+Fintype.card U := by
    exact_mod_cast card_le_backset_add (baseMap (e j)) A (Fintype.card U) hc
  have ha : backset (baseMap (e j)) A =
      links (G j) (e j) (c j ∘ baseMap (e j)) t i := by
    ext x
    simp [A,links,pairNeighbors,and_assoc]
  rw [ha] at hb
  have hs' : η * Fintype.card (V j) ≤ (A.card:ℝ) := hs t ht i hi
  have hm := (div_le_iff₀ (half_pos hη)).mp hN
  have hcard : (Fintype.card (W j):ℝ) ≤ Fintype.card (V j) := by
    rw [hc,Nat.cast_add]; exact le_add_of_nonneg_right (by positivity)
  linarith only [hb,hs',hm,mul_le_mul_of_nonneg_left hcard hη.le]

theorem simultaneous_sequence
    (G : ∀ j, SimpleGraph (V j)) (e : ∀ j, W j ⊕ U ≃ V j)
    (F : SimpleGraph U) (J : U → Finset I) (c : ∀ j, V j → I)
    (hv : ∀ i, 0 < v i) (hs : ∑ i, v i = 1)
    (hn : Tendsto (fun j ↦ (Fintype.card (V j):ℝ)) atTop atTop)
    (hm : ∀ i, Tendsto (fun j ↦ partMass (c j) i) atTop (𝓝 (v i)))
    (he : Tendsto (fun j ↦ editRate (G j) (c j)) atTop (𝓝 0))
    (hvol : ∀ δ > 0, ∀ᶠ j in atTop, Real.exp ((Fintype.card (V j):ℝ)*
      ((∑ i, v i * Real.log (v i))-δ)) ≤ gridVolume (G j))
    (hη : 0 < η)
    (hedge : ∀ᶠ j in atTop, ∀ u w, F.Adj u w →
      J u = J w ∧ (G j).Adj (returned (e j) u) (returned (e j) w))
    (hsize : ∀ᶠ j in atTop, ∀ t ∈ tests F, ∀ i ∉ J t.1,
      η * Fintype.card (V j) ≤
      ((pairNeighbors (G j) (c j) (returned (e j) t.1) (returned (e j) t.2) i).card:ℝ))
    (hξ : 0 < ξ) :
    ∀ᶠ j in atTop, gridVolume (G j) ≤
      gridVolume ((G j).comap (baseMap (e j))) * (factor F J v + ξ) := by
  obtain ⟨δ,hδ,N,h⟩ := simultaneous_upper F J hv hs (half_pos hη) hξ
  have hl := linked_of_common G e F J c hn hη hedge hsize
  have hc (j) : Fintype.card (V j) = Fintype.card (W j) + Fintype.card U :=
    (Fintype.card_congr (e j)).symm.trans Fintype.card_sum
  obtain ⟨hn',hm',he',hvol'⟩ := projected_partition_limits G c (fun j ↦ baseMap (e j))
    (Fintype.card U) (Eventually.of_forall hc) hn hm he hvol
    (Eventually.of_forall (fun j ↦ projected_le (G j) (e j)))
  have hmass : ∀ᶠ j in atTop, ∀ i, |partMass (c j ∘ baseMap (e j)) i - v i| < δ := by
    simpa only [Real.dist_eq] using
      (eventually_all.mpr fun i ↦ Metric.tendsto_nhds.mp (hm' i) δ hδ)
  filter_upwards [hl,hmass,he'.eventually_lt_const (show 0 < δ^2 by positivity),
    hvol' δ hδ,hn'.eventually (eventually_ge_atTop (N:ℝ)),
    hn'.eventually (eventually_gt_atTop 0)] with j h₁ h₂ h₃ h₄ h₅ h₆
  let _ : Nonempty (W j) := Fintype.card_pos_iff.mp (Nat.cast_pos.mp h₆)
  exact h _ _ (G j) (e j) (c j ∘ baseMap (e j)) (Nat.cast_le.mp h₅)
    (fun i ↦ (h₂ i).le) ((div_lt_iff₀ (pow_pos h₆ _)).mp h₃).le h₄ h₁

#print axioms simultaneous_sequence
end
end KiwiLean.P6b.Fibers
