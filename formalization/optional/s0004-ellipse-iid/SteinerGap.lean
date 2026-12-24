import OrderTypeLaw
import SteinerIID
import Mathlib.Analysis.Convex.Continuous

/-! From the genuine strict clustered conditional comparison to strictly
larger normalized iid polygon probability, without assuming that one
exceptional tuple has positive measure. Only the original finite-n
conditional AF/strict-cluster proofs from the ellipse lane are imported. -/
namespace KiwiLean.S0004.IID
open Set MeasureTheory Filter
open scoped ENNReal BigOperators Topology
noncomputable section

private def lowerFn (H J : ℝ→ℝ) (t q : ℝ) := t*midChord H J q-halfWidth H J q
private def widthFn (H J : ℝ→ℝ) (q : ℝ) := H q+J q

private lemma slab_graph {D : Set ℝ} (H J : ℝ→ℝ) (t : ℝ) {q : ℝ} (hq : q∈D) (y : ℝ) :
    (q,y)∈slab D H J t ↔ y∈Icc (lowerFn H J t q) (lowerFn H J t q+widthFn H J q) := by
  have eq : lowerFn H J t q+widthFn H J q=t*midChord H J q+halfWidth H J q := by
    unfold lowerFn widthFn halfWidth; ring
  rw [eq]; exact and_iff_right hq

/-- A strict physical endpoint-average witness on any single sorted interior
tuple forces strict improvement of the true iid polygon probability. -/
theorem iid_steiner_of_sample_gap {m : ℕ} (hm : 0 < m)
    {D : Set ℝ} (hd : Convex ℝ D) (hD : MeasurableSet D)
    {H J : ℝ→ℝ} (hHm : Measurable H) (hJm : Measurable J)
    (hH : ConcaveOn ℝ D H) (hJ : ConcaveOn ℝ D J)
    (hwidth : ∀q∈interior D,0<H q+J q)
    (z : ℕ→ℝ) (he : StrictMono z) (inD : ∀i,absc m z i∈interior D)
    (hgap : endpointAverage m z H J 1 < endpointAverage m z H J 0)
    (h0 : volume (slab D H J 0)≠0) (hfin : volume (slab D H J 0)≠⊤) :
    polygonProb (m+2) (slab D H J 1)<polygonProb (m+2) (slab D H J 0) := by
  let w := widthFn H J
  let lo := lowerFn H J
  let K := slab D H J
  let x := absc m z
  have hx : StrictMono x := absc_strict he
  have hloc : Icc (z 0) (z (m+1))⊆D := hd.ordConnected.out
    (show z 0∈D from interior_subset (inD 0)) (show z (m+1)∈D from interior_subset (inD (Fin.last (m+1))))
  have hcH (q) (hq:q∈interior D) : ContinuousAt H q :=
    (hH.continuousOn_interior q hq).continuousAt (isOpen_interior.mem_nhds hq)
  have hcJ (q) (hq:q∈interior D) : ContinuousAt J q :=
    (hJ.continuousOn_interior q hq).continuousAt (isOpen_interior.mem_nhds hq)
  have hcontlo (t : ℝ) (i) : ContinuousAt (lo t) (x i) :=
    (continuousAt_const.mul (((hcH _ (inD i)).sub (hcJ _ (inD i))).div_const 2)).sub
      (((hcH _ (inD i)).add (hcJ _ (inD i))).div_const 2)
  have hwc (i) : ContinuousAt w (x i) := (hcH _ (inD i)).add (hcJ _ (inD i))
  have hw (i) : 0<w (x i) := hwidth _ (inD i)
  have endpoint (t : ℝ) (ht : t∈Icc (-1:ℝ) 1) :
      volume.real (labelledFibre (K t) x)=endpointAverage m z H J t := by
    have Hc : ConcaveOn ℝ (Icc (z 0) (z (m+1))) H := hH.subset hloc (convex_Icc ..)
    have Jc : ConcaveOn ℝ (Icc (z 0) (z (m+1))) J := hJ.subset hloc (convex_Icc ..)
    rw [measureReal_def,labelledFibre_eq_endpointAverage z he D (fun i=>interior_subset (inD i)) H J
      (slab_measurable hD hHm hJm t) Hc Jc ht,ENNReal.toReal_ofReal]
    exact integral_nonneg (fun p => rectangleAssignment_nonneg m z H J t p)
  have ht1 : (1:ℝ)∈Icc (-1:ℝ) 1 := by constructor <;> norm_num
  have ht0 : (0:ℝ)∈Icc (-1:ℝ) 1 := by constructor <;> norm_num
  have gap : volume.real (labelledFibre (K 1) x)<volume.real (labelledFibre (K 0) x) := by
    rw [endpoint 1 ht1,endpoint 0 ht0]; exact hgap
  exact polygonProb_lt_of_one_fibre (slab_measurable hD hHm hJm 1) (slab_measurable hD hHm hJm 0)
    (slab_area_eq D hD H J hHm hJm 1) h0 hfin D x hx inD (lo 1) w (lo 0) w hw hw
    (hcontlo 1) hwc (hcontlo 0) hwc (fun _ hq=>slab_graph H J 1 hq) (fun _ hq=>slab_graph H J 0 hq)
    (labelledFibre_steiner hd hD hHm hJm hH hJ hm ht1) gap

#print axioms iid_steiner_of_sample_gap
end
end KiwiLean.S0004.IID
