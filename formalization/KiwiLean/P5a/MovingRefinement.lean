module

public import KiwiLean.P5a.MovingAdjacent
public import KiwiLean.P5a.MovingTriple

/-! # Frozen variance for differences of two canonical comparisons

The two child resolutions are summed over the entire next level once.
The reference-block terms cancel on common times. On the remaining
times one uses the clock of the reference block, including for a child
whose reference is its parent. -/

@[expose] public section
namespace KiwiLean.P5a.ClockGrid
open Finset MeasureTheory Real

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Y : Ω → ℝ}
    {S : ℕ → ℝ} {z : ℕ → ℤ} {n m d : ℕ} {r : ℤ} {ρ B c c' : ℝ}

private theorem sum_siblings (D : ClockNode (m+1) → ℝ) :
    (∑ p : ClockNode m, (D (clockChild p true) + D (clockChild p false))) = ∑ q, D q := by
  let E : Bool × ClockNode m ≃ ClockNode (m+1) := Fin.consEquiv (fun _ => Bool)
  rw [← Fintype.sum_equiv E (fun i => D (E i)) D (fun _ => rfl), Fintype.sum_prod_type_right]
  simp only [Fintype.sum_bool, clockChild, E]

variable [IsProbabilityMeasure μ]

private theorem refinement_one (hY : MemLp Y 2 μ) (hμ : ∫ ω, Y ω ∂μ = 0)
    (hpos : ∀ u : ℝ, |u| ≤ 2 → 1 ≤ clock μ Y u)
    (hc' : 0 < c') (hC' : ∀ x, clock μ Y x ≤ c'/2) (hcc : c' ≤ c)
    (hz : Monotone z) (hm : m+1 < d) (p : ClockNode (m+1)) :
    let T : {k : ℕ} → ClockNode k → ℝ := fun {_} q => commonVariance μ Y S z n r d c c' q
    let R := fun b => comparisonIncrement μ Y S z n r d b (m := m+1)
    let w := (width d (m+1) : ℝ)
    let L := 8 * (1 + ∫ ω, Y ω ^ 2 ∂μ) * w * (16 * c * w)
    frozenVariance μ Y n (fun t y => R c' p t y - R c p t y) ≤
      3 * ((T (clockChild p true) + T (clockChild p false)) + T p + 3 * L) := by
  intro T R w L
  let P := block r d p
  let F := cutDelta μ Y S z n r d c c' P (clockChild p true)
  let G := cutDelta μ Y S z n r d c c' P (clockChild p false)
  let H := cutDelta μ Y S z n r d c c' P p
  have he : (fun t y => R c' p t y - R c p t y) = fun t y => F t y + G t y - H t y := by
    funext t y
    dsimp only [R, comparisonIncrement, F, G, H, P, cutDelta]
    ring
  rw [he]
  have h₁ := cutDelta_child (S := S) (n := n) (r := r) hY hμ hpos hc' hC' hcc hz hm p true
  have h₂ := cutDelta_child (S := S) (n := n) (r := r) hY hμ hpos hc' hC' hcc hz hm p false
  have h₃ := cutDelta_self (S := S) (n := n) (r := r) hY hμ hpos hc' hC' hcc hz
    (show m < d by omega) p
  refine (frozen_three (F := F) (G := G) (H := H)
    (cutDelta_memLp hY S z n r d c c' p (clockChild p true))
    (cutDelta_memLp hY S z n r d c c' p (clockChild p false))
    (cutDelta_memLp hY S z n r d c c' p p) n).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 3)
  exact (add_le_add (add_le_add h₁ h₂) h₃).trans_eq (by unfold T L w; ring)

/-- Second line of (5). Here c is the coarser clock spacing and c' the
finer one. The bound is uniform over all subsets and bounded weights. -/
theorem LevelVariance.weighted_refinement
    (h : LevelVariance μ Y S n r d (m+1) ρ B) (h' : LevelVariance μ Y S n r d (m+2) ρ B)
    (hY : MemLp Y 2 μ) (hμ : ∫ ω, Y ω ∂μ = 0)
    (hpos : ∀ u : ℝ, |u| ≤ 2 → 1 ≤ clock μ Y u)
    (hc' : 0 < c') (hC' : ∀ x, clock μ Y x ≤ c'/2) (hcc : c' ≤ c)
    (hz : Monotone z) (hm : m+1 < d) (Q : Finset (ClockNode (m+1)))
    (a : ClockNode (m+1) → ℝ) (ha : ∀ p ∈ Q, |a p| ≤ 2) :
    let R := fun b => comparisonIncrement μ Y S z n r d b (m := m+1)
    let w := (width d (m+1) : ℝ)
    let A := 1 + ∫ ω, Y ω ^ 2 ∂μ
    let V := 32 * c * (2:ℝ)^d + (32 + 24 * B) * (2:ℝ)^d * (√ρ * log (2 * ρ)^4)
    frozenVariance μ Y n (fun t y => ∑ p ∈ Q, a p * (R c' p t y - R c p t y)) ≤
      4 * (3 * ((24 * A * width d (m+2) * V + 24 * A * w * V) +
        (2:ℝ)^(m+1) * (3 * (8 * A * w * (16 * c * w))))) := by
  intro R w A V
  have hK := clock_nonneg (hY.integrable (by norm_num)) hμ
  have hC (x) := (hC' x).trans (div_le_div_of_nonneg_right hcc (by norm_num : (0:ℝ) ≤ 2))
  let F := fun (p : ClockNode (m+1)) t y => R c' p t y - R c p t y
  have hf (p) (_ : p ∈ Q) (t) (ht : t ∉ times z n (block r d p)) (y) : F p t y = 0 := by
    unfold F R
    rw [comparisonIncrement_support hK hc' hC' hz hm p t ht y,
      comparisonIncrement_support hK (hc'.trans_le hcc) hC hz hm p t ht y, sub_zero]
  refine (frozen_disjoint μ Y n Q (fun p => times z n (block r d p)) F a
    (fun _ _ _ _ hpq => times_disjoint z n (by omega) hpq) hf ha).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 4)
  have hnn (p) : 0 ≤ frozenVariance μ Y n (F p) :=
    sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ Q) (fun p _ _ => hnn p)).trans ?_
  refine (sum_le_sum (s := univ) fun p _ =>
    refinement_one (S := S) (n := n) (r := r) hY hμ hpos hc' hC' hcc hz hm p).trans ?_
  have hcard : Fintype.card (ClockNode (m+1)) = 2^(m+1) := by
    unfold ClockNode
    rw [Fintype.card_pi_const, Fintype.card_bool]
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_siblings, sum_const,
    card_univ, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add
    (h'.refinement hK hc' hC' hcc hz hm)
    (h.refinement hK hc' hC' hcc hz (by omega))) _) (by norm_num)

end KiwiLean.P5a.ClockGrid
