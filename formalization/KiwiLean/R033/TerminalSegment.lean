import KiwiLean.R033.WindowMarkedMixing

/-! Any consecutive group of physical blocks, with both signs and the
last physical clipping, has the product law of two translated windows. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

def PathLaw.moveWindow {a b : ℝ} (Q : PathLaw (windowKernel a b)) (c : ℝ) :
    PathLaw (windowKernel (a * exp (-c)) (b * exp (-c))) where
  Ω := Q.Ω
  μ := Q.μ
  X := fun t => Q.X (t+c)
  meas := fun _ => Q.meas _
  cont := fun w => (Q.cont w).comp (continuous_id.add continuous_const)
  gaussian := Q.gaussian.comp_right (fun t => t+c)
  mean := fun _ => Q.mean _
  covar := fun t u => (Q.covar (t+c) (u+c)).trans (translated_windowKernel ..)

def terminalEdge (h j : ℕ) := cutDyad 2 ((h:ℝ)+2) j * exp (-terminalShift h 0)

def terminalSegment (F : FBM.{0} (1/2)) (h j n : ℕ) (sg : Bool) (z : DyadicWorld F) :
    C(ℝ,ℝ) :=
  ∑ i : Fin n, ((clippedDyadWindow F (by norm_num : (0:ℝ)<2)
    (by positivity : 0<(h:ℝ)+2) (j+i.val)).moveWindow (terminalShift h 0)).path
      (cutSign sg (z (j+i.val)).1)

def terminalSegmentPair (F : FBM.{0} (1/2)) (h j n : ℕ) (z : DyadicWorld F) :=
  (terminalSegment F h j n false z,terminalSegment F h j n true z)

theorem terminalSegment_law (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W] (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    (h j n : ℕ) :
    ∃ Q : PathLaw (windowKernel (terminalEdge h j) (terminalEdge h (j+n))),
      MeasurePreserving (terminalSegmentPair F h j n) W (Q.rowMeasure.prod Q.rowMeasure) := by
  let d := fun i : ℕ => cutDyad 2 ((h:ℝ)+2) (j+i)
  have dp (i) : 0 < d i := cutDyad_pos (by norm_num) (by positivity) _
  let B : ∀ i, PathLaw (windowKernel (d i) (d (i+1))) :=
    fun i => clippedDyadWindow F (by norm_num : (0:ℝ)<2)
      (by positivity : 0<(h:ℝ)+2) (j+i)
  let R := clipBrownWindow F (dp n) le_rfl
  obtain ⟨Q,T,p,read⟩ := window_chain_ready n d B R
  let L := Q.moveWindow (terminalShift h 0)
  have path : MeasurePreserving L.path Q.μ L.rowMeasure := ⟨L.path_meas,rfl⟩
  let e := fun (i : ℕ) (z : DyadicWorld F) => (z (j+i)).1
  have iid : iIndepFun e W :=
    (ind.precomp (show Function.Injective (fun i : ℕ => j+i) from
      fun _ _ h => Nat.add_left_cancel h)).comp (fun _ x => x.1) (fun _ => measurable_fst)
  have law := paired_noise_coordinates W F.μ e iid (fun i => noise (j+i)) n
  let a := fun z => (((fun i : Fin n => (e i.val z).1),(e n z).1),
    ((fun i : Fin n => (e i.val z).2),(e n z).2))
  have rz (w : F.Ω) (t : ℝ) : R.X t w = 0 := by
    change clipBrownRead F (d n) (d n) t w = 0
    rw [clipBrownRead_not_lt F (lt_irrefl _)]
  have eq : terminalSegmentPair F h j n =
      Prod.map (L.path ∘ T) (L.path ∘ T) ∘ a := by
    funext z
    apply Prod.ext
    · ext t
      have u := read (a z).1 (t+terminalShift h 0)
      rw [rz,add_zero] at u
      change terminalSegment F h j n false z t = _
      rw [terminalSegment,ContinuousMap.sum_apply]
      exact u.symm
    · ext t
      have u := read (a z).2 (t+terminalShift h 0)
      rw [rz,add_zero] at u
      change terminalSegment F h j n true z t = _
      rw [terminalSegment,ContinuousMap.sum_apply]
      exact u.symm
  refine ⟨L,?_⟩
  rw [eq]
  exact ((path.comp p).prod (path.comp p)).comp law

#print axioms terminalSegment_law
end KiwiLean.R033
