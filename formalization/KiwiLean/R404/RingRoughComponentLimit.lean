import KiwiLean.R404.RingRoughProduct

/-! A single ordinary joint component price at an intermediate padding
suffices for each pair of tolerances. The extra scalar limit used for
the normalizer is just the panel with all three sets centred at zero. -/

noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open PivotalAngle.Amplitude
open scoped Topology Classical

def jointCount {k : ℕ} (e γ ρ δ η : ℝ) (S : Finset Index) (B : Finset Site)
    (y : Tuple k) (p : ℝ) (n : ℕ) :=
  let R := meshRadius n
  let A := Finset.univ.image (points γ n y)
  Bridge.mass (tupleRings γ ρ η y n ∩ countPlate S γ p A ⌊δ*R⌋₊ (microRadius e R) B n)

theorem ring_count_limit (charts : DomainCharts) {k : ℕ} {e γ ρ δ η r : ℝ}
    (gp : 0 < γ) (pos : 0 < ρ) (ip : 0 < η) (thin : 2*η < ρ) (rp : 0 < r)
    {S : Finset Index} {B : Finset Site} {y : Tuple k}
    (dist : Pairwise fun a b => 7*ρ < γ*dist (y a) (y b)) {p : ℝ}
    (origin : ∃ v, Tendsto (jointPanel ρ δ η r (fun _ => {0}) true) atTop (𝓝 v))
    (count : ∃ v, Tendsto (jointCount e γ ρ δ η S B y p) atTop (𝓝 v)) :
    ∃ v, Tendsto (ringCount e γ ρ δ η S B y p) atTop (𝓝 v) := by
  obtain ⟨m,base⟩ := origin
  have den : Tendsto (fun N => Bridge.mass (Rim.rings (ρ*N) ⌊η*N⌋₊ {0})) atTop (𝓝 m) :=
    base.congr fun N => origin_joint ρ δ η N rp
  obtain ⟨c,cp,floor⟩ := Seam.Arms.ranked_rings_floor_from_rectangles charts ip thin 1
  have low : c ≤ m := by
    apply ge_of_tendsto den
    filter_upwards [floor] with N pay
    exact pay {0} (by simp) (by simp)
  have lim : Tendsto (fun n => Bridge.mass (tupleRings γ ρ η y n)) atTop (𝓝 (m^k)) :=
    ((den.comp mesh_big).pow k).congr' ((tuple_ring_product gp pos dist η).mono fun _ eq => eq.symm)
  obtain ⟨v,price⟩ := count
  exact ⟨v/m^k,price.div lim (pow_pos (cp.trans_le low) k).ne'⟩

theorem ring_count_mono {k : ℕ} (e γ ρ δ η : ℝ) (S : Finset Index)
    (B : Finset Site) (y : Tuple k) (n : ℕ) :
    MonotoneOn (fun p => ringCount e γ ρ δ η S B y p n) (Ioo 0 1) := by
  intro t ht u hu le
  have sub : guard S B γ t n ⊆ guard S B γ u n := by
    unfold guard
    rw [test_preimage,test_preimage]
    exact preimage_mono (preimage_mono (monotone_tests S ht hu le))
  exact div_le_div_of_nonneg_right (measureReal_mono (inter_subset_inter Subset.rfl
    (preimage_mono (inter_subset_inter sub Subset.rfl)))) (Bridge.mass_nn _)

theorem component_compare {k : ℕ} {e γ ρ δ η ε t u : ℝ}
    {S : Finset Index} {B : Finset Site} {y : Tuple k} (ep : 0 < ε)
    (tp : 0 < t) (u1 : u < 1) {p : ℝ} (mid : p ∈ Icc t u)
    (price : ∃ v, Tendsto (ringCount e γ ρ δ η S B y p) atTop (𝓝 v)) :
    ∀ᶠ ij : ℕ × ℕ in atTop,
      ringCount e γ ρ δ η S B y t ij.1 ≤ ringCount e γ ρ δ η S B y u ij.2 + ε := by
  obtain ⟨v,lim⟩ := price
  have t1 := (mid.1.trans mid.2).trans_lt u1
  have up := tp.trans_le (mid.1.trans mid.2)
  have ok : p ∈ Ioo (0:ℝ) 1 := ⟨tp.trans_le mid.1,mid.2.trans_lt u1⟩
  have near := Metric.tendsto_nhds.mp lim _ (half_pos ep)
  filter_upwards [left_mesh.eventually near,right_mesh.eventually near] with ij a b
  rw [Real.dist_eq,abs_lt] at a b
  linarith only [a.2,b.1,ring_count_mono e γ ρ δ η S B y ij.1 ⟨tp,t1⟩ ok mid.1,
    ring_count_mono e γ ρ δ η S B y ij.2 ok ⟨up,u1⟩ mid.2]

#print axioms ring_count_limit
#print axioms component_compare
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
