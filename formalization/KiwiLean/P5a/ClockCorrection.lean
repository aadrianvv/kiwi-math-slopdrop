module

public import KiwiLean.P5a.ClockCorrectionCuts
public import KiwiLean.P5a.BlockNoise

/-! # Correcting the increments of the dyadic density tree

Equation (4) of `supporting/sharpwalk/upper.md` is pathwise. Target noise
can be any real-valued function of the node and time. Its terms cancel,
leaving only two fixed child-parent comparisons on retained intervals and
the clock masses of the omitted pieces. -/

@[expose] public section
namespace KiwiLean.P5a.ClockGrid
open MeasureTheory Finset

variable {Ω : Type*} [MeasurableSpace Ω]
    {n d m : ℕ} {r : ℤ} {z : ℕ → ℤ} {S : ℕ → ℝ} {J : CutTree} {E c : ℝ}

/-- Noise relative to a fixed spatial block, on the cut of q. -/
noncomputable def cutNoise (Z : Finset ℤ → ℕ → ℝ) (J : CutTree) (Y : TargetNoise)
    (B : Finset ℤ) (q : ClockNode m) : ℝ :=
  ∑ t ∈ J m q, (Y m q t - Z B t)

/-- C_B divided by the width of B. -/
noncomputable def correction (Z : Finset ℤ → ℕ → ℝ) (J : CutTree) (Y : TargetNoise)
    (r : ℤ) (d : ℕ) : ClockTree :=
  fun m p => cutNoise Z J Y (block r d p) p / width d m

/-- T_P divided by the width of P. Both children and the parent use the
same fixed reference block P, each over its own cut. -/
noncomputable def cutComparison (Z : Finset ℤ → ℕ → ℝ) (J : CutTree) (Y : TargetNoise)
    (r : ℤ) (d : ℕ) : ClockTree := fun m p =>
  let P := block r d p
  (cutNoise Z J Y P (clockChild p false) + cutNoise Z J Y P (clockChild p true) -
    cutNoise Z J Y P p) / width d m

/-- The contribution of one child after cancelling the moving target. -/
noncomputable def childDefect (K : ℝ → ℝ) (S : ℕ → ℝ) (z : ℕ → ℤ)
    (n : ℕ) (r : ℤ) (d : ℕ) (Z : Finset ℤ → ℕ → ℝ) (J : CutTree)
    (p : ClockNode m) (b : Bool) : ℝ :=
  let B := block r d (clockChild p b)
  let P := block r d p
  (∑ t ∈ times z n B, (blockClock K B (S t) - blockClock K P (S t))) -
    ∑ t ∈ J (m+1) (clockChild p b), (Z B t - Z P t)

theorem correction_identity (K : ℝ → ℝ) (S : ℕ → ℝ) (z : ℕ → ℤ)
    (n : ℕ) (r : ℤ) (hm : m < d) (p : ClockNode m)
    (Z : Finset ℤ → ℕ → ℝ) (J : CutTree) (Y : TargetNoise) :
    width d m * (treeComparison (density K S z n r d) (correction Z J Y r d) m p -
      cutComparison Z J Y r d m p) =
    childDefect K S z n r d Z J p false + childDefect K S z n r d Z J p true := by
  have hw : 0 < (width d (m+1) : ℝ) := Nat.cast_pos.mpr (width_pos d _)
  rw [treeComparison, childAverage, density_eq hm.le, density_eq hm, density_eq hm,
    times_split z n hm p, sum_union (times_children_disjoint z n r d p)]
  simp only [correction, cutComparison, cutNoise, childDefect, sum_sub_distrib,
    width_split hm, Nat.cast_mul, Nat.cast_ofNat]
  field_simp
  ring

/-- Even on an irregular set of omitted times, the absolute difference
of clock sums is bounded by the omitted parent mass. -/
theorem omitted_comparison {K : ℝ → ℝ} (hK : ∀ x, 0 ≤ K x) (S : ℕ → ℝ)
    (r : ℤ) (hm : m < d) (p : ClockNode m) (b : Bool) (F : Finset ℕ) :
    |∑ t ∈ F, (blockClock K (block r d (clockChild p b)) (S t) -
      blockClock K (block r d p) (S t))| ≤
      ∑ t ∈ F, parentClock K S r d (clockChild p b) t := by
  apply le_trans (abs_sum_le_sum_abs _ _)
  refine sum_le_sum fun t _ => ?_
  rw [parentClock, clockParent_child, abs_le]
  have h₁ := child_blockClock_le (r := r) hK (S t) hm p b
  have h₂ := blockClock_nonneg hK (block r d (clockChild p b)) (S t)
  constructor <;> linarith only [h₁, h₂]

variable {μ : Measure Ω} {X : Ω → ℝ}

theorem childDefect_bound (hK : ∀ x, 0 ≤ clock μ X x)
    (hJ : CutControl (clock μ X) S z n r d J E) (hm : m < d) (p : ClockNode m) (b : Bool) :
    |childDefect (clock μ X) S z n r d (blockNoise μ X S) J p b| ≤
      E * width d (m+1) + 2 * (width d m : ℝ) := by
  let q := clockChild p b
  let I := times z n (block r d q)
  let F := J (m+1) q
  let A := fun t => blockClock (clock μ X) (block r d q) (S t) -
    blockClock (clock μ X) (block r d p) (S t)
  let Z := fun t => blockNoise μ X S (block r d q) t - blockNoise μ X S (block r d p) t
  have h₁ : |∑ t ∈ I \ F, A t| ≤ E * width d (m+1) :=
    (omitted_comparison hK S r hm p b (I \ F)).trans (hJ.loss m hm q)
  have h₂ : |(∑ t ∈ F, A t) - ∑ t ∈ F, Z t| ≤ 2 * (width d m : ℝ) := by
    obtain ⟨i,j,he⟩ := hJ.interval m hm q
    unfold F
    rw [he]
    exact child_noise_comparison μ X S hm p b i j
  change |(∑ t ∈ I, A t) - ∑ t ∈ F, Z t| ≤ _
  have hi : F ⊆ I := hJ.inside m hm q
  rw [← sum_sdiff hi, add_sub_assoc]
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

/-- Equation (4) for arbitrary interval cuts with controlled omitted mass. -/
theorem correction_error (hK : ∀ x, 0 ≤ clock μ X x)
    (hJ : CutControl (clock μ X) S z n r d J E) (hm : m < d) (p : ClockNode m)
    (Y : TargetNoise) :
    |treeComparison (density (clock μ X) S z n r d)
      (correction (blockNoise μ X S) J Y r d) m p -
      cutComparison (blockNoise μ X S) J Y r d m p| ≤ E + 4 := by
  have hw : 0 < (width d m : ℝ) := Nat.cast_pos.mpr (width_pos d m)
  apply le_of_mul_le_mul_left _ hw
  rw [← abs_of_pos hw, ← abs_mul, correction_identity _ _ _ _ _ hm, abs_of_pos hw]
  apply le_trans (abs_add_le _ _)
  apply le_trans (add_le_add (childDefect_bound hK hJ hm p false)
    (childDefect_bound hK hJ hm p true))
  rw [width_split hm, Nat.cast_mul, Nat.cast_ofNat]
  exact le_of_eq (by ring)

/-- The actual normalized corrections at unit precision. -/
noncomputable def canonicalCorrection (μ : Measure Ω) (X : Ω → ℝ) (S : ℕ → ℝ)
    (z : ℕ → ℤ) (n : ℕ) (r : ℤ) (d : ℕ) (c : ℝ) (Y : TargetNoise) : ClockTree :=
  correction (blockNoise μ X S) (canonicalCuts (clock μ X) S z n r d c) Y r d

/-- The actual normalized comparisons at unit precision. -/
noncomputable def canonicalComparison (μ : Measure Ω) (X : Ω → ℝ) (S : ℕ → ℝ)
    (z : ℕ → ℤ) (n : ℕ) (r : ℤ) (d : ℕ) (c : ℝ) (Y : TargetNoise) : ClockTree :=
  cutComparison (blockNoise μ X S) (canonicalCuts (clock μ X) S z n r d c) Y r d

/-- The error bound needed in the tree potential argument, simultaneously
for every node of the canonical cut construction. -/
theorem canonical_correction_error [IsProbabilityMeasure μ] (hX : Integrable X μ)
    (hμ : ∫ ω, X ω ∂μ = 0) (hc : 0 < c) (hc' : (∫ ω, |X ω| ∂μ) ≤ c / 2)
    (hz : Monotone z) (S : ℕ → ℝ) (n : ℕ) (r : ℤ) (hm : m < d) (p : ClockNode m)
    (Y : TargetNoise) :
    |treeComparison (density (clock μ X) S z n r d)
      (canonicalCorrection μ X S z n r d c Y) m p -
      canonicalComparison μ X S z n r d c Y m p| ≤ 4 * c + 4 := by
  have hK := clock_nonneg hX hμ
  exact correction_error hK (canonicalCuts_control hK hc
    (fun x => (clock_le hX x).trans hc') hz S n r d) hm p Y

end KiwiLean.P5a.ClockGrid
