import KiwiLean.P5d.SegmentLaw
import KiwiLean.P5d.ProductMoment

/-! The two-resolution recurrence with an absolute constant, for every
supplied Brownian comparison law. -/
namespace KiwiLean.P5d
open Finset MeasureTheory
noncomputable section

variable {N d : ℕ}

theorem cellMean_ge_one (B : ProbabilityMeasure (WalkPath d)) (hN : 0 < N) :
    1 ≤ cellMean N B :=
  one_le_countMean (count_pos hN)
    (count_integrable _ (count_le N) (fun j ↦ (count_closed N j).measurableSet))

theorem zoom_le_segment (hN : 0 < N) (b : Fin N) (M : ℕ) (f : WalkPath d) :
    count M (zoom hN f b) ≤ count M (segment hN b f) := by
  obtain ⟨s,hs,⟨u,hu,hf⟩,he⟩ := count_attained M (zoom hN f b)
  rw [← he]
  exact le_optimum hs (show Hits M (segment hN b f) s from
    ⟨u,hu,fun i hi j hj hij ↦ (segment_order hN _ _ (zoom hN f b 0)).mpr
      (hf i hi j hj hij)⟩)

def a (B : ProbabilityMeasure (WalkPath d)) (m : ℕ) := cellMean (2^m) B

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℕ → VectorD d} {B : ProbabilityMeasure (WalkPath d)}

theorem BrownianMesh.cell_recurrence (hB : BrownianMesh X μ B) (k m : ℕ) :
    a B (k+m) ≤ 54 * a B k * (((k:ℝ)+1) * a B m) := by
  have hk : 0 < (2:ℕ)^k := by positivity
  have hm : 0 < (2:ℕ)^m := by positivity
  let Z (b : Fin (2^k)) (f : WalkPath d) := count (2^m) (segment hk b f)
  have hz (b : Fin (2^k)) (j : ℕ) : MeasurableSet {f | j ≤ Z b f} :=
    (count_closed _ _).measurableSet.preimage (segment_measurable hk b)
  have hg (b : Fin (2^k)) :
      Geometric (B : Measure (WalkPath d)) (Z b) (tailWidth (a B m)) := by
    intro j
    have hh := hB.cell_geometric hm j
    rw [← hB.segment_map hk b] at hh
    change ((B : Measure (WalkPath d)).map (segment hk b)).real
      {f | j*tailWidth (a B m) ≤ count (2^m) f} ≤ _ at hh
    rw [measureReal_def,Measure.map_apply (segment_measurable hk b)
      (count_closed _ _).measurableSet] at hh
    exact hh
  have h₁ := cellMean_ge_one B hk
  have h₂ := cellMean_ge_one B hm
  obtain ⟨hzi,hzb⟩ := max_moment (k := k) (Z := Z)
    (by rw [Fintype.card_fin]) h₂ (fun b f ↦ count_le (2^m) (segment hk b f)) hz hg
  have hp : 0 < a B k := zero_lt_one.trans_le h₁
  have hq : 0 < a B m := zero_lt_one.trans_le h₂
  unfold a
  rw [pow_add]
  apply product_moment (X := fun f : WalkPath d ↦ (count (2^k) f:ℝ))
    (Y := fun f ↦ ((univ.sup (fun b ↦ Z b f):ℕ):ℝ))
    (F := fun f ↦ (count (2^k*2^m) f:ℝ))
    hp (mul_pos (by positivity : 0 < (k:ℝ)+1) hq)
    (count_integrable _ (count_le _) (fun j ↦ (count_closed _ j).measurableSet))
    (count_sq_integrable _ _) hzi _ (hB.cell_second hk) hzb
  intro f
  have hle : count (2^k*2^m) f ≤ count (2^k) f * univ.sup (fun b ↦ Z b f) := by
    refine (count_split hk hm f).trans (Nat.mul_le_mul_left _ ?_)
    exact Finset.sup_le_iff.mpr (fun b hb ↦ (zoom_le_segment hk b _ f).trans
      (Finset.le_sup (f := fun b ↦ Z b f) hb))
  exact_mod_cast hle

#print axioms BrownianMesh.cell_recurrence
end
end KiwiLean.P5d
