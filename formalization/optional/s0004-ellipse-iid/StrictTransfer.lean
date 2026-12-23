import SteinerGap
import S0004StrictPhysical
import Mathlib.Analysis.Convex.Continuous

/-! From the genuine strict clustered conditional comparison to strictly
larger normalized iid polygon probability, without assuming that one
exceptional tuple has positive measure. Only the original finite-n
conditional AF/strict-cluster proofs from the ellipse lane are imported. -/
namespace KiwiLean.S0004.IID
open Set MeasureTheory Filter
open scoped ENNReal BigOperators Topology
noncomputable section

/-- A nonzero chord-centre bend at any three interior projection points
forces a strict comparison of the actual n=k+4 iid convex-position
probabilities. The proof uses a full-dimensional neighborhood of *ordered*
abscissae which remains in the physical projection, not the single cluster. -/
theorem iid_steiner_strict (k : ℕ) {D : Set ℝ} (hd : Convex ℝ D) (hD : MeasurableSet D)
    {H J : ℝ→ℝ} (hHm : Measurable H) (hJm : Measurable J)
    (hH : ConcaveOn ℝ D H) (hJ : ConcaveOn ℝ D J)
    (hwidth : ∀q∈interior D,0<H q+J q) {a s b : ℝ} (ha : a∈interior D) (hb : b∈interior D)
    (hs : a<s) (hb' : s<b) (hbend : bend H J a s b≠0)
    (h0 : volume (slab D H J 0)≠0) (hfin : volume (slab D H J 0)≠⊤) :
    polygonProb (k+4) (slab D H J 1)<polygonProb (k+4) (slab D H J 0) := by
  let m := k+2
  have iab : Icc a b ⊆ interior D := hd.interior.ordConnected.out ha hb
  have hHD := hH.subset (iab.trans interior_subset) (convex_Icc ..)
  have hJD := hJ.subset (iab.trans interior_subset) (convex_Icc ..)
  obtain ⟨e,he,hgap⟩ := ((eventually_uniformCluster_strict k hs hb').and
    (strict_physical_cluster k H J hs hb' hHD hJD
      (by dsimp [halfWidth]; linarith [hwidth a ha]) (by dsimp [halfWidth]; linarith [hwidth b hb])
      (hwidth s (iab ⟨hs.le,hb'.le⟩)) hbend)).exists
  let z := uniformCluster k a s b e
  let x := absc m z
  have ends : z 0=a ∧ z (m+1)=b := uniformCluster_ends k a s b e
  have inD (i) : x i∈interior D := by
    apply iab; rw [←ends.1,←ends.2]; exact ⟨he.monotone (Nat.zero_le _),he.monotone (by have H':=i.isLt; omega)⟩
  exact iid_steiner_of_sample_gap (m:=k+2) (by omega) hd hD hHm hJm hH hJ hwidth z he inD hgap h0 hfin

#print axioms iid_steiner_strict
end
end KiwiLean.S0004.IID
