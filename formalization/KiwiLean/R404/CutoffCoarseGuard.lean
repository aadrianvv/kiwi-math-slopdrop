import KiwiLean.R404.CutoffCoarse
import KiwiLean.R404.CutoffFrames

/-! # Finite simultaneous crossings under coarse deletion -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff
open Set MeasureTheory Filter GPSMarks GPSLocal ArmMenger GPSQuad Metric Snapshot
open scoped ENNReal NNReal Topology Classical

theorem measurable_simultaneous (S : Finset Index) (t : ℝ) (i : ℕ) :
    MeasurableSet (simultaneous S t i) := by
  rw [test_preimage]
  exact (continuous_encode _ _).measurable (closed S t).measurableSet

theorem actual_eq (e : ℝ) {S : Finset Index} {t : ℝ} {i : ℕ} {F : Finset Site}
    (sub : touch S t i ⊆ F) :
    actual e S t i = pairMeasure (meshRadius i) (after F (microRadius e (meshRadius i)) ⁻¹'
      simultaneous S t i) := by
  change markLaw.map (state selected e i) (allTests S t) = _
  rw [Measure.map_apply (measurable_state selected_meas _ _) (closed _ _).measurableSet]
  have eq := response_mass F e i _ (measurable_simultaneous S t i)
    (fun a b same => touch_reads S t i a b (fun _ hx => same (sub hx)))
  have eq' := congrArg ENNReal.ofReal eq
  simp only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at eq'
  exact eq'

def coarseProb (F : Finset Site) (e γ : ℝ) (S : Finset Index) (t : ℝ) (i : ℕ) : ℝ≥0∞ :=
  let R := meshRadius i
  pairMeasure R (coarse F (microRadius e R) ⌊γ*R⌋₊ ⁻¹' simultaneous S t i)

theorem coarse_lower (e γ : ℝ) {S : Finset Index} {t : ℝ} {i : ℕ} {F : Finset Site}
    (sub : touch S t i ⊆ F) : coarseProb F e γ S t i ≤ actual e S t i := by
  rw [actual_eq e sub]
  apply measure_mono
  intro p h j hj
  obtain ⟨K,hK,conn,inK,left,right⟩ := h j hj
  refine ⟨K,hK,conn,inK.trans (inter_subset_inter Subset.rfl ?_),left,right⟩
  intro z hz
  obtain ⟨k,hk,inside⟩ := mem_iUnion₂.mp hz
  exact mem_iUnion₂.mpr ⟨k,coarse_le _ _ _ _ hk,inside⟩

theorem robust_cells (S : Finset Index) {x y : ℝ} (xp : 0 < x) (xy : x < y) (y1 : y < 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (i : ℕ) (F : Finset Site) (n m r t : ℕ) (p : Config × Config),
    (4/3 + 2*((t+r:ℕ):ℝ))/meshRadius i < ρ/2 →
    1 ≤ r → r+1 < t → t ≤ n → t+r ≤ m →
    p ∉ collision F m n → p ∉ extras F r t →
    after F n p ∈ simultaneous S x i → coarse F n r p ∈ simultaneous S y i := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mem => (Finset.notMem_empty _ mem).elim⟩
  | @insert j S _ ih =>
    obtain ⟨c,cp,ind⟩ := ih
    obtain ⟨a,ap,ctl⟩ := Robust.almost_controls (easier j xp xy y1)
    obtain ⟨b,bp,sep⟩ := side_radii (pad x j)
    let ρ := min c (min a b)
    have ra : ρ ≤ a := (min_le_right _ _).trans (min_le_left _ _)
    have rb : ρ ≤ b := (min_le_right _ _).trans (min_le_right _ _)
    have pos : 0 < ρ := lt_min cp (lt_min ap bp)
    refine ⟨ρ,pos,?_⟩
    intro i F n m r t p fine rp wide tn gap off ok cross k hk
    rcases Finset.mem_insert.mp hk with rfl|hs
    · have h := coarse_path (mesh_pos i) pos _
        (sep.mono (thickening_mono rb _) (thickening_mono rb _)) fine rp wide tn gap off ok
        (cross k (Finset.mem_insert_self _ _))
      obtain ⟨K,hK,conn,inK,⟨z,hz,left⟩,w,hw,right⟩ := h
      exact ctl _ ⟨K,hK,conn,inK.trans (inter_subset_inter (thickening_mono ra _) Subset.rfl),
        ⟨z,hz,thickening_mono ra _ left⟩,w,hw,thickening_mono ra _ right⟩
    · exact ind i F n m r t p (fine.trans_le (by gcongr; exact min_le_left _ _))
        rp wide tn gap off ok (fun l hl => cross l (Finset.mem_insert_of_mem hl)) k hs

#print axioms actual_eq
#print axioms coarse_lower
#print axioms robust_cells
end KiwiLean.R404.Triangular.GPSPlane.Cutoff
