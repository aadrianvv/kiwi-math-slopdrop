import KiwiLean.P5d.WalkTails
import KiwiLean.P5d.CellRecurrence
import KiwiLean.P5d.DyadicLaw

/-! The fixed-scale upper transfer for the mean of the actual walk.
For each fixed coarse scale the recurrence holds eventually in the
fine scale. It does not assert a uniform speed in the CLT. -/
namespace KiwiLean.P5d
open MeasureTheory Finset Filter
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {d : ℕ} {P : ProbabilityMeasure Ω}
    {X : Ω → ℕ → VectorD d} {B : ProbabilityMeasure (WalkPath d)}

theorem weak_bound (n : ℕ) (x : ℕ → VectorD d) : weakLis n x ≤ n :=
  chain_bound (· ≤ ·) n (walk x)

theorem weak_pos {n : ℕ} (hn : 0 < n) (x : ℕ → VectorD d) : 0 < weakLis n x := by
  have hs : ({0} : Finset ℕ) ⊆ range n := singleton_subset_iff.mpr (mem_range.mpr hn)
  have hc : Chain (· ≤ ·) (walk x) {0} := by simp [Chain]
  exact (show 0 < ({0} : Finset ℕ).card by simp).trans_le (le_optimum hs hc)

theorem walk_add (x : ℕ → VectorD d) (k i : ℕ) :
    walk x (k+i) = walk x k + walk (shiftWord k x) i :=
  sum_range_add x k i

theorem weak_block_sup (N M : ℕ) (x : ℕ → VectorD d) :
    blockMax (· ≤ ·) N M (walk x) ≤
      univ.sup (fun c : Fin N ↦ weakLis M (shiftWord (M*c.val) x)) := by
  apply Finset.sup_le_iff.mpr
  intro b hb
  let c : Fin N := ⟨b,mem_range.mp hb⟩
  apply le_trans _ (Finset.le_sup (f := fun c : Fin N ↦ weakLis M (shiftWord (M*c.val) x))
    (mem_univ c))
  obtain ⟨s,hs,hh,he⟩ := chain_attained (· ≤ ·) M (block (walk x) M b)
  rw [← he]
  apply le_optimum (P := Chain (· ≤ ·) (walk (shiftWord (M*b) x))) hs
  intro i hi j hj hij
  have ht := hh i hi j hj hij
  change walk x (M*b+i) ≤ walk x (M*b+j) at ht
  rw [walk_add,walk_add] at ht
  exact le_of_add_le_add_left ht

def b (P : ProbabilityMeasure Ω) (X : Ω → ℕ → VectorD d) (m : ℕ) :=
  countMean (P : Measure Ω) (fun ω ↦ weakLis (2^m) (X ω))

theorem WalkIID.weak_integrable (h : WalkIID X (P : Measure Ω)) (n : ℕ) :
    Integrable (fun ω ↦ (weakLis n (X ω):ℝ)) (P : Measure Ω) :=
  count_integrable _ (fun ω ↦ weak_bound n (X ω))
    (fun j ↦ ((weak_wordScore d).measurable n j).preimage h.measurable)

theorem WalkIID.b_ge_one (h : WalkIID X (P : Measure Ω)) (m : ℕ) : 1 ≤ b P X m :=
  one_le_countMean (fun ω ↦ weak_pos (by positivity) (X ω)) (h.weak_integrable _)

theorem WalkIID.shift_geometric (h : WalkIID X (P : Measure Ω)) (k m : ℕ) :
    Geometric (P : Measure Ω) (fun ω ↦ weakLis (2^m) (shiftWord k (X ω)))
      (tailWidth (b P X m)) := by
  intro j
  rw [(weak_wordScore d).window_law (h.word (k+2^m)) (le_refl (k+2^m))]
  exact h.weak_geometric (2^m) j

theorem WalkIID.walk_recurrence (h : WalkIID X (P : Measure Ω))
    (hB : BrownianMesh X (P : Measure Ω) B) (k : ℕ) :
    ∀ᶠ m in atTop, b P X (k+m) ≤ 55 * a B k * (((k:ℝ)+1) * b P X m) := by
  have hk : 0 < (2:ℕ)^k := by positivity
  have h₁ : 1 ≤ a B k := cellMean_ge_one B hk
  have hp := h.dyadic_invariance hB
  have ht : Tendsto (fun m ↦ k+m) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ Nat.le_add_left m k) tendsto_id
  filter_upwards [ht.eventually (cellSecond_upper (2^k) hp 1 one_pos)] with m hlim
  let W (ω : Ω) := polygonal (2^(k+m)) (X ω)
  let Z (c : Fin (2^k)) (ω : Ω) := weakLis (2^m) (shiftWord (2^m*c.val) (X ω))
  have hz (c : Fin (2^k)) (j : ℕ) : MeasurableSet {ω | j ≤ Z c ω} := by
    have hh : Measurable (fun ω ↦ shiftWord (2^m*c.val) (X ω)) :=
      measurable_pi_iff.mpr (fun i ↦ (measurable_pi_apply (2^m*c.val+i)).comp h.measurable)
    exact ((weak_wordScore d).measurable (2^m) j).preimage hh
  have h₂ := h.b_ge_one m
  obtain ⟨hzi,hzb⟩ := max_moment (k := k) (Z := Z)
    (by rw [Fintype.card_fin]) h₂ (fun c ω ↦ weak_bound (2^m)
      (shiftWord (2^m*c.val) (X ω))) hz (fun c ↦ h.shift_geometric (2^m*c.val) m)
  have hwm : Measurable W := (polygonal_measurable _).comp h.measurable
  have hwi : Integrable (fun ω ↦ (count (2^k) (W ω):ℝ)^2) (P : Measure Ω) :=
    integrable_layers (φ := fun i ↦ (i:ℝ)^2) _ (fun ω ↦ count_le (2^k) (W ω))
      (fun j ↦ (count_closed _ j).measurableSet.preimage hwm) (by norm_num)
  have hwb : (∫ ω, (count (2^k) (W ω):ℝ)^2 ∂(P : Measure Ω)) ≤ 55*(a B k)^2 := by
    change cellSecond (2^k) (pathLaw P X (2^(k+m))) ≤ cellSecond (2^k) B + 1 at hlim
    rw [pathLaw_second P h.measurable] at hlim
    have hb : cellSecond (2^k) B ≤ 54*(a B k)^2 := hB.cell_second hk
    exact hlim.trans (by nlinarith only [hb,h₁])
  have hzb' := hzb.trans (mul_le_mul_of_nonneg_right (by norm_num : (54:ℝ) ≤ 55)
    (sq_nonneg _))
  apply product_moment (X := fun ω ↦ (count (2^k) (W ω):ℝ))
    (Y := fun ω ↦ ((univ.sup (fun c ↦ Z c ω):ℕ):ℝ))
    (F := fun ω ↦ (weakLis (2^(k+m)) (X ω):ℝ))
    (zero_lt_one.trans_le h₁)
    (mul_pos (by positivity : 0 < (k:ℝ)+1) (zero_lt_one.trans_le h₂))
    (h.weak_integrable _) hwi hzi _ hwb hzb'
  intro ω
  have hle : weakLis (2^(k+m)) (X ω) ≤
      count (2^k) (W ω) * univ.sup (fun c ↦ Z c ω) :=
    (polygonal_weak_bound k m (X ω)).trans (Nat.mul_le_mul_left _
      (weak_block_sup (2^k) (2^m) (X ω)))
  exact_mod_cast hle

#print axioms WalkIID.walk_recurrence
end
end KiwiLean.P5d
