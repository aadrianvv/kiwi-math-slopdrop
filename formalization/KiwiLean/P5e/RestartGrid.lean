import KiwiLean.P5e.RestartScale

namespace KiwiLean.P5e.Restart
open MeasureTheory ProbabilityTheory Filter Set KiwiLean.P5d
open scoped NNReal ENNReal Topology

noncomputable section
set_option maxHeartbeats 1000000

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → ℕ → VectorD 2} {B : ProbabilityMeasure Piece} {N : ℕ}

def fill (k : ℕ) (u : ↥(Iio k) → Piece) : Tape :=
  fun i => if hi : i < k then u ⟨i,hi⟩ else 0

def tail (k : ℕ) (v : ↥(Ici k) → Piece) : Tape :=
  fun i => v ⟨k+i,Nat.le_add_right k i⟩

theorem fill_meas (k : ℕ) : Measurable (fill k) := by
  refine measurable_pi_iff.mpr fun i => ?_
  by_cases h : i < k
  · simp only [fill,dite_eq_left h]
    exact measurable_pi_apply _
  · simp [fill,h]

theorem tail_meas (k : ℕ) : Measurable (tail k) :=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _

theorem shift_integer (B : ProbabilityMeasure Piece) (k : ℕ) {A D : Set Path}
    (hA : Known k A) (hD : MeasurableSet D) :
    Law B (A ∩ (fun x => shift x k) ⁻¹' D) = Law B A * Law B D := by
  let S := Iio k
  let T := Ici k
  let U (w : Tape) (i : ↥S) := w i
  let V (w : Tape) (i : ↥T) := w i
  let P := (stitch ∘ fill k) ⁻¹' A
  let Q' := (stitch ∘ tail k) ⁻¹' D
  have hp : MeasurableSet P := hA.1.preimage (stitch_meas.comp (fill_meas k))
  have hq : MeasurableSet Q' := hD.preimage (stitch_meas.comp (tail_meas k))
  have hx : iIndepFun (fun i (w : Tape) => w i) (tapes B) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => (B : Measure Piece))
      (X := fun _ => id) (fun _ => measurable_id)
  have he : IndepFun U V (tapes B) :=
    hx.indepFun_set S T (disjoint_left.mpr fun i hs ht =>
      not_lt_of_ge (show k ≤ i from ht) (show i < k from hs))
      (fun i => measurable_pi_apply i)
  have ha : U ⁻¹' P = stitch ⁻¹' A := by
    ext w
    exact hA.2 (stitch (fill k (U w))) (stitch w)
      (stitch_past fun i hi => by simp [fill,hi,U])
  let W (w : Tape) (j : ℕ) := w (k+j)
  have hw : Measurable W := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have hb : (tapes B).map W = tapes B :=
    Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : ℕ => (B : Measure Piece)) (f := fun j => k+j)
      (fun _ _ h => Nat.add_left_cancel h)
  have ht : tapes B (V ⁻¹' Q') = Law B D := by
    change tapes B (W ⁻¹' (stitch ⁻¹' D)) = _
    rw [← Measure.map_apply hw (hD.preimage stitch_meas),hb,Law,Measure.map_apply stitch_meas hD]
  have hu : stitch ⁻¹' ((fun x => shift x k) ⁻¹' D) = V ⁻¹' Q' := by
    ext w
    change shift (stitch w) k ∈ D ↔ stitch (fun i => w (k+i)) ∈ D
    rw [shift_stitch]
  have hf := (indepFun_iff_measure_inter_preimage_eq_mul.mp he) P Q' hp hq
  rw [ha,ht] at hf
  have hm : Measurable (fun x : Path => shift x k) :=
    shift_meas (X := id) measurable_id (measurable_const (a := (k:ℝ≥0)))
  have hd := hD.preimage hm
  rw [Law,Measure.map_apply stitch_meas (hA.1.inter hd),Measure.map_apply stitch_meas hA.1,
    preimage_inter,hu]
  exact hf

/-- At every deterministic rational time, the recentered infinite
future is independent of every Borel event determined by the prefix. -/
theorem shift_grid (hB : BrownianMesh X μ B) (hN : 0 < N) (k : ℕ) {A D : Set Path}
    (hA : Known ((k:ℝ≥0)/N) A) (hD : MeasurableSet D) :
    Law B (A ∩ (fun x => shift x ((k:ℝ≥0)/N)) ⁻¹' D) = Law B A * Law B D := by
  have hn : (0:ℝ≥0) < N := by positivity
  have hs : Known k (scale N ⁻¹' A) := by
    refine ⟨hA.1.preimage (scale_meas _),fun x y he => hA.2 _ _ ?_⟩
    intro t ht
    rw [scale_apply,scale_apply,he _ (by rw [mul_comm];exact (le_div_iff₀ hn).mp ht)]
  have he : (fun x => shift x ((k:ℝ≥0)/N)) ∘ scale N =
      scale N ∘ (fun x => shift x k) := by
    funext x
    apply ContinuousMap.ext
    intro t
    simp only [Function.comp_apply,shift_apply,scale_apply,smul_sub,mul_add,
      mul_div_cancel₀ _ hn.ne']
  have hm : Measurable (fun x : Path => shift x ((k:ℝ≥0)/N)) :=
    shift_meas (X := id) measurable_id (measurable_const (a := (k:ℝ≥0)/N))
  have hmap (E : Set Path) (hE : MeasurableSet E) : Law B (scale N ⁻¹' E) = Law B E := by
    rw [← Measure.map_apply (scale_meas _) hE,scale_integer hB hN]
  rw [← hmap _ (hA.1.inter (hD.preimage hm)),preimage_inter,← preimage_comp,he,
    preimage_comp,shift_integer B k hs (hD.preimage (scale_meas _)),hmap A hA.1,hmap D hD]

end
end KiwiLean.P5e.Restart
