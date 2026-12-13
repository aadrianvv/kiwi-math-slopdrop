import KiwiLean.P6b.Typical

/-! Simultaneous high occupancy on any selected set of parts, relative
to the actual clique-polytope volume. The selected subsets need not be
fixed before the graph is chosen. -/
namespace KiwiLean.P6b.Box
open Finset KiwiLean.P6a Real Filter
open scoped Classical Topology
noncomputable section

variable {V I : Type}

theorem joint_down (S : Finset I) (A : I → Finset V) (h : I → ℝ) (Q : ℕ) :
    Down (fun f ↦ ∃ i ∈ S, Few (A i) (h i) Q f) := by
  rintro x y hxy ⟨i,hi,hf⟩
  exact ⟨i,hi,few_down _ _ _ hxy hf⟩

/-- Finite union bound in the mesh model, with the limit taken at
fixed graph, selected set, and thresholds. -/
theorem joint_low [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S : Finset I) (A : I → Finset V) (h : I → ℝ) (Q : ℕ) :
    restrictedVolume G (fun f ↦ ∃ i ∈ S, Few (A i) (h i) Q f) ≤
      ∑ i ∈ S, restrictedVolume G (Few (A i) (h i) Q) := by
  have ht := tendsto_finsetSum S (fun i _ ↦
    restricted_limit G _ (few_down (A i) (h i) Q))
  apply le_of_tendsto_of_tendsto' (restricted_limit G _ (joint_down S A h Q)) ht
  intro k
  let B (i : I) := restrictedGrid G (Few (A i) (h i) Q) k
  have sub : restrictedGrid G (fun f ↦ ∃ i ∈ S, Few (A i) (h i) Q f) k ⊆ S.biUnion B := by
    intro z hz
    obtain ⟨hg,i,hi,hf⟩ := (mem_restricted G _).mp hz
    exact mem_biUnion.mpr ⟨i,hi,(mem_restricted G _).mpr ⟨hg,hf⟩⟩
  simp only [div_eq_mul_inv,← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast (card_le_card sub).trans card_biUnion_le

/-- A common relative bound for the union of all selected failure
events. The lower rate assumption is only used to divide the absolute
gap by the volume of the whole graph. -/
theorem typical_relative [Fintype I] [DecidableEq I] [Nonempty I]
    {v : I → ℝ} (hv : ∀ i, 0 < v i) (hs : ∑ i, v i = 1)
    {ε η ξ : ℝ} (hε : 0 < ε) (hη : 0 < η) (hξ : 0 < ξ) :
    ∃ μ > 0, ∃ δ > 0, ∃ N : ℕ,
    ∀ (W : Type) [Fintype W] [DecidableEq W] [Nonempty W]
      (G : SimpleGraph W) (c : W → I), N ≤ Fintype.card W →
      (∀ j, |partMass c j - v j| ≤ δ) →
      (mismatch G.Adj (fun x y ↦ c x ≠ c y):ℝ) ≤ δ^2 * (Fintype.card W:ℝ)^2 →
      exp ((Fintype.card W:ℝ) * ((∑ j, v j * log (v j)) - δ)) ≤ gridVolume G →
      ((Fintype.card I * editRadius G c:ℕ):ℝ) ≤ μ * Fintype.card W ∧
      ∀ (S : Finset I) (A : I → Finset W) (Q : ℕ),
        (∀ i ∈ S, ∀ x ∈ A i, c x = i) →
        (∀ i ∈ S, η * Fintype.card W ≤ ((A i).card:ℝ)) → (Q:ℝ) ≤ μ * Fintype.card W →
        restrictedVolume G (fun f ↦ ∃ i ∈ S, Few (A i) (v i-ε) Q f) ≤ ξ * gridVolume G := by
  obtain ⟨θ,hθ,μ,hμ,r,hr,M,h⟩ := typical hv hs hε hη
  let δ := min r (θ/2)
  have hδ : 0 < δ := lt_min hr (half_pos hθ)
  have hd : δ ≤ r := min_le_left _ _
  have ht : δ ≤ θ/2 := min_le_right _ _
  obtain ⟨N,hN⟩ := exists_nat_gt ((Fintype.card I:ℝ)/(ξ*(θ/2)))
  refine ⟨μ,hμ,δ,hδ,max N M,?_⟩
  intro W _ _ _ G c hn hm he hv₀
  have hsmall := h W G c (le_trans (le_max_right _ _) hn)
    (fun j ↦ (hm j).trans hd) (he.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hδ.le hd 2) (sq_nonneg _)))
  refine ⟨hsmall.1,?_⟩
  intro S A Q hA hA' hQ
  let n := (Fintype.card W:ℝ)
  let u := ∑ j, v j * log (v j)
  have hn' : 0 ≤ n := Nat.cast_nonneg _
  have haux : (Fintype.card I:ℝ) ≤ ξ * exp (n*(θ/2)) := by
    have h₁ : (Fintype.card I:ℝ) ≤ n * (ξ*(θ/2)) := by
      exact (div_le_iff₀ (by positivity)).mp
        (hN.le.trans (Nat.cast_le.mpr (le_trans (le_max_left _ _) hn)))
    have h₂ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (n*(θ/2))) hξ.le
    linarith only [h₁,h₂,hξ]
  have hsum : (∑ i ∈ S, restrictedVolume G (Few (A i) (v i-ε) Q)) ≤
      (Fintype.card I:ℝ) * exp (n*(u-θ)) := by
    refine (sum_le_card_nsmul S _ (exp (n*(u-θ)))
      (fun i hi ↦ hsmall.2 i (A i) Q (hA i hi) (hA' i hi) hQ)).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ S)) (Real.exp_pos _).le
  refine (joint_low G S A (fun i ↦ v i-ε) Q).trans (hsum.trans ?_)
  refine (mul_le_mul_of_nonneg_right haux (Real.exp_pos _).le).trans ?_
  rw [mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hξ.le
  refine (Real.exp_le_exp.mpr ?_).trans hv₀
  change n * (θ/2) + n * (u-θ) ≤ n * (u-δ)
  linarith only [mul_le_mul_of_nonneg_left ht hn']

#print axioms joint_low
#print axioms typical_relative
end
end KiwiLean.P6b.Box
