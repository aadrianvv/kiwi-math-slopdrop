import KiwiLean.R007.LogCellEnergy

/-! # The two original normal wings reduce to one logarithmic white noise -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low
open MeasureTheory ProbabilityTheory Filter Real SideCLT BlockFourier Gaussian Finset
open scoped ENNReal NNReal Classical Topology RealInnerProductSpace MeasureTheory ProbabilityTheory

theorem difference_normal (v : ℝ≥0) :
    MeasurePreserving (fun z : ℝ × ℝ => (z.2-z.1)/√2)
      ((gaussianReal 0 v).prod (gaussianReal 0 v)) (gaussianReal 0 v) := by
  let G := gaussianReal 0 v
  have hn : MeasurePreserving (fun x : ℝ => -x) G G :=
    ⟨by fun_prop,by simpa only [neg_zero] using gaussianReal_map_neg (μ:=0) (v:=v)⟩
  have hs : MeasurePreserving (fun z : ℝ × ℝ => z.1+z.2) (G.prod G) (gaussianReal 0 (v+v)) :=
    ⟨by fun_prop,by change G ∗ G = _; simpa only [zero_add,G] using
      (gaussianReal_conv_gaussianReal (m₁:=0) (m₂:=0) (v₁:=v) (v₂:=v))⟩
  have hd : MeasurePreserving (fun x : ℝ => x/√2) (gaussianReal 0 (v+v)) G := by
    refine ⟨by fun_prop,?_⟩
    rw [gaussianReal_map_div_const,zero_div]
    unfold G
    congr 1
    apply NNReal.coe_injective
    push_cast
    rw [Real.sq_sqrt (by norm_num)]
    ring
  have hh := hd.comp (hs.comp (hn.prod (MeasurePreserving.id G)))
  convert hh using 1
  funext z
  change _ = (-z.1+z.2)/√2
  ring

def normalizePair {d : ℕ} (z : (Fin d → ℝ) × (Fin d → ℝ)) (i : Fin d) :=
  (z.2 i - z.1 i)/√2

theorem difference_cells {M : ℝ} (hM : 0 < M) (d : ℕ) :
    MeasurePreserving normalizePair ((whiteCells hM 0 d).prod (whiteCells hM 0 d))
      (whiteCells hM 0 d) := by
  let G (i : Fin d) := gaussianReal 0 (cellVar hM (0+i.val))
  have H := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin d) G G
  exact (measurePreserving_pi (fun i => (G i).prod (G i)) G
    (fun i => difference_normal _)).comp H.symm

def onCells {d : ℕ} (x : Fin d → ℝ) (k : ℕ) := ∑ i, cutW k i.val * x i

theorem cells_as_gap {d : ℕ} (z : (Fin d → ℝ) × (Fin d → ℝ)) (k : ℕ) :
    √2 * onCells (normalizePair z) k = whiteGap z.1 z.2 k := by
  rw [onCells,whiteGap,mul_sum]
  apply sum_congr rfl
  intro i _
  unfold normalizePair
  field_simp

def singleSurvival (d K H : ℕ) (δ : ℝ) : Set (Fin d → ℝ) :=
  {z | ∀ k : ℕ, K ≤ k → k ≤ H → -δ*√(k:ℝ) ≤ √2 * onCells z k}

theorem measurable_singleSurvival (d K H : ℕ) (δ : ℝ) :
    MeasurableSet (singleSurvival d K H δ) := by
  unfold singleSurvival
  simp only [Set.ofPred_forall]
  refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => ?_
  exact measurableSet_le measurable_const (by unfold onCells; fun_prop)

theorem whitePrice_single {M : ℝ} (hM : 0 < M) (d K H : ℕ) (δ : ℝ) :
    whitePrice hM d K H δ = (whiteCells hM 0 d).real (singleSurvival d K H δ) := by
  have he : whiteSurvival d K H δ = normalizePair ⁻¹' singleSurvival d K H δ := by
    ext z
    simp only [whiteSurvival,Set.mem_ofPred,Set.mem_preimage,singleSurvival,cells_as_gap]
  rw [whitePrice,measureReal_def,he,(difference_cells hM d).measure_preimage
    (measurable_singleSurvival _ _ _ _).nullMeasurableSet]
  rfl

#print axioms whitePrice_single
end KiwiLean.R007.Switch.Low
