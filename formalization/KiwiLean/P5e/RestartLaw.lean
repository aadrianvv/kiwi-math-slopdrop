import KiwiLean.P5e.RestartStitch

namespace KiwiLean.P5e.Restart
open MeasureTheory ProbabilityTheory Filter Set KiwiLean.P5d
open scoped NNReal ENNReal Topology

noncomputable section
set_option maxHeartbeats 1000000

def tapes (B : ProbabilityMeasure Piece) : Measure Tape :=
  Measure.infinitePi (fun _ : ℕ => (B : Measure Piece))

instance (B : ProbabilityMeasure Piece) : IsProbabilityMeasure (tapes B) := by
  unfold tapes
  infer_instance

def Law (B : ProbabilityMeasure Piece) : Measure Path := (tapes B).map stitch

instance (B : ProbabilityMeasure Piece) : IsProbabilityMeasure (Law B) :=
  (Measure.isProbabilityMeasure_map_iff stitch_meas.aemeasurable).mpr inferInstance

theorem starts (B : ProbabilityMeasure Piece) : ∀ᵐ x ∂Law B, x 0 = 0 := by
  refine (ae_map_iff stitch_meas.aemeasurable
    (measurableSet_eq_fun (continuous_eval_const (0:ℝ≥0)).measurable measurable_const)).mpr ?_
  exact ae_of_all _ stitch_zero

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → ℕ → VectorD 2} {B : ProbabilityMeasure Piece} {N : ℕ}

def address (hN : 0 < N) (j : ℕ) : ℕ × Fin N :=
  (j/N,⟨j%N,Nat.mod_lt _ hN⟩)

theorem address_inj (hN : 0 < N) : Function.Injective (address hN) := by
  intro i j he
  have hh : i/N = j/N := congrArg Prod.fst he
  have hr : i%N = j%N := congrArg (fun z => z.2.val) he
  exact (Nat.div_add_mod i N).symm.trans (by rw [hh,hr,Nat.div_add_mod])

def divide (hN : 0 < N) (w : Tape) : Tape :=
  fun i => segment hN (address hN i).2 (w (address hN i).1)

theorem divide_meas (hN : 0 < N) : Measurable (divide hN) :=
  measurable_pi_iff.mpr fun _ => (segment_measurable hN _).comp (measurable_pi_apply _)

/-- Subdividing every independent unit interval into N normalized
continuous pieces, then traversing them in order, preserves the tape law. -/
theorem divide_map (hB : BrownianMesh X μ B) (hN : 0 < N) :
    (tapes B).map (divide hN) = tapes B := by
  let Y (i : ℕ) (j : Fin N) (w : Tape) := segment hN j (w i)
  have hy (i : ℕ) (j : Fin N) : Measurable (Y i j) :=
    (segment_measurable hN j).comp (measurable_pi_apply i)
  have hm (i : ℕ) (j : Fin N) : (tapes B).map (Y i j) = (B : Measure Piece) := by
    change (tapes B).map (segment hN j ∘ (fun w : Tape => w i)) = _
    rw [← Measure.map_map (f := fun w : Tape => w i) (segment_measurable hN j) (measurable_pi_apply i),tapes,
      Measure.infinitePi_map_eval,hB.segment_map hN]
  have h₁ : iIndepFun (fun i w => (Y i · w)) (tapes B) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => (B : Measure Piece))
      (X := fun _ y j => segment hN j y) (fun _ =>
        measurable_pi_iff.mpr (segment_measurable hN))
  have h₂ (i : ℕ) : iIndepFun (Y i) (tapes B) := by
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun j => (hy i j).aemeasurable)).mpr
    change (tapes B).map ((fun x : Piece => fun j => segment hN j x) ∘
      (fun w : Tape => w i)) = _
    simp_rw [hm]
    rw [← Measure.map_map (f := fun w : Tape => w i) (measurable_pi_iff.mpr (segment_measurable hN))
      (measurable_pi_apply i),tapes,Measure.infinitePi_map_eval,
      (hB.segment_law hN).map_eq,Measure.map_id]
  have hi := (iIndepFun_uncurry' (X := Y) hy h₁ h₂).precomp (address_inj hN)
  have he := hi.map_fun_eq_infinitePi_map
    (fun i => hy (address hN i).1 (address hN i).2)
  simp_rw [hm] at he
  exact he

end
end KiwiLean.P5e.Restart
