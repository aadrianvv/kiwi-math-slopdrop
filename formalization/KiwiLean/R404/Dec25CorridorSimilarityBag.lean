import KiwiLean.R404.Dec25CorridorCommonRoomLimit
import Mathlib.Topology.Sets.VietorisTopology
import Mathlib.Analysis.Normed.Module.Basic

/-! Continuity of taking the ordinary similarity image of an entire
unlabelled cluster ensemble (including the empty ensemble). This gives
the small marginal contrast for fixed brackets from similarity covariance
alone; no common coupling of the differently rescaled limit ensembles,
no boundary hitting assertion and no diameter-atom hypothesis. -/
noncomputable section
namespace KiwiLean.R404.GPSRoom
open Filter Set MeasureTheory TopologicalSpace
open scoped ENNReal Topology Classical
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def dil (c : E) (s : ℝ) (x : E) : E := c + s • (x-c)

theorem continuous_dil (c : E) (s : ℝ) : Continuous (dil c s) := by
  unfold dil
  fun_prop

def imagePiece (c : E) (s : ℝ) (V : NonemptyCompacts E) : NonemptyCompacts E :=
  V.map (dil c s) (continuous_dil c s)

theorem continuous_imagePiece (c : E) : Continuous (fun p : ℝ × NonemptyCompacts E => imagePiece c p.1 p.2) := by
  apply Continuous.nonemptyCompacts_map' (f:=fun p : ℝ × NonemptyCompacts E => p.2)
      (g:=fun p x=>dil c p.1 x) continuous_snd
  change Continuous (fun q : (ℝ × NonemptyCompacts E) × E=> c + q.1.1 • (q.2-c))
  fun_prop

def imageBag (c : E) (s : ℝ) (K : Compacts (NonemptyCompacts E)) : Compacts (NonemptyCompacts E) :=
  K.map (imagePiece c s) ((continuous_imagePiece c).comp (continuous_const.prodMk continuous_id))

theorem continuous_imageBag (c : E) :
    Continuous (fun p : ℝ × Compacts (NonemptyCompacts E) => imageBag c p.1 p.2) := by
  apply Continuous.compacts_map' (f:=fun p : ℝ × Compacts (NonemptyCompacts E)=>p.2)
    (g:=fun p v=>imagePiece c p.1 v) continuous_snd
  exact (continuous_imagePiece c).comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)

theorem imageBag_one (c : E) (K : Compacts (NonemptyCompacts E)) : imageBag c 1 K = K := by
  have E1 : dil c 1=id := by funext x; simp [dil]
  have E2 : imagePiece c 1=id := by
    funext V
    simp only [imagePiece,E1,NonemptyCompacts.map_id,id_eq]
  simp only [imageBag,E2,Compacts.map_id]

theorem similarity_probability {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (c : E) (K : Ω → Compacts (NonemptyCompacts E)) (score : Compacts (NonemptyCompacts E) → ℝ)
    (sc : Continuous score) (s a : ℕ→ℝ) (r : ℝ)
    (scale : Tendsto s atTop (𝓝 1)) (aperture : Tendsto a atTop (𝓝 r))
    (me : ∀n,MeasurableSet {x|score (imageBag c (s n) (K x))<a n})
    (mt : MeasurableSet {x|score (K x)<r}) (clean : ∀ᵐx ∂μ,score (K x)≠r) :
    Tendsto (fun n=>μ.real {x|score (imageBag c (s n) (K x))<a n}) atTop (𝓝 (μ.real {x|score (K x)<r})) := by
  have point : ∀ᵐ x ∂μ, ∀ᶠ n in atTop,
      (x∈{x|score (imageBag c (s n) (K x))<a n} ↔ x∈{x|score (K x)<r}) := by
    filter_upwards [clean] with x nx
    have H := ((sc.comp (continuous_imageBag c)).tendsto (1,K x)).comp (scale.prodMk_nhds tendsto_const_nhds)
    change Tendsto (fun n=>score (imageBag c (s n) (K x))) atTop (𝓝 (score (imageBag c 1 (K x)))) at H
    rw [imageBag_one] at H
    rcases nx.lt_or_gt with lo|hi
    · exact (H.eventually_lt aperture lo).mono (fun n yes=>iff_of_true yes lo)
    · exact (aperture.eventually_lt H hi).mono (fun n yes=>iff_of_false yes.not_gt hi.not_gt)
  exact (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp
    (tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop mt me point)

#print axioms continuous_imageBag
#print axioms similarity_probability
end KiwiLean.R404.GPSRoom
end
