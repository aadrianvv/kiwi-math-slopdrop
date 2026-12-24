import KiwiLean.R404.VariableArmUnion
import KiwiLean.R404.Dec23GPSLocalTubeFlip
import KiwiLean.R404.Dec23GPSLocalTilePath

/-! Compare the two homogeneous configurations using common labels.
The intermediate variable-bias laws agree off the selected squares.
Their upper member agrees with the upper configuration on every tile
meeting the quad. Their lower member differs from the lower configuration
only on tiles lying entirely in the two end collars. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane
open Set MeasureTheory Metric GPSMarks GPSQuad
open scoped Classical

def edgeBias {R : ℝ} (rp : 0 < R) (Q : Quad Plane) (u v : Bias) (x : Site) : Bias :=
  if x ∈ around rp Q then v else u

theorem finite_tube_sites {R : ℝ} (rp : 0 < R) (r : ℝ) (Q : Quad Plane) :
    (frame R r Q).Finite := by
  have K : IsCompact (rectangle Q) := coe_rectK Q ▸ (rectK Q).isCompact
  let V := cthickening r (rectangle Q)
  refine ((exact_local_tiles rp).finite V K.cthickening).subset ?_
  intro i hi
  exact ⟨scaled R i,thickening_subset_cthickening r _ (hi (center_mem_tile _ _)),center_mem_tile _ _⟩

theorem tube_reads (R r : ℝ) (Q : Quad Plane) :
    Pivotal.ReadsSites (frame R r Q) (tubeEvent R r Q) := by
  have move {ω ν : Config} (eq : ∀ i ∈ frame R r Q, ω i = ν i)
      (yes : ω ∈ tubeEvent R r Q) : ν ∈ tubeEvent R r Q := by
    obtain ⟨x,hx,y,hy,w⟩ := yes
    exact ⟨x,hx,y,hy,w.mono (V:=openSites ν ∩ frame R r Q) (fun i hi => ⟨(eq i hi.2).symm.trans hi.1,hi.2⟩)⟩
  exact fun _ _ e => ⟨move e,move (fun i hi => (e i hi).symm)⟩

theorem tube_inc (R r : ℝ) (Q : Quad Plane) : IncreasingColors (tubeEvent R r Q) := by
  rintro ω ν ⟨x,hx,y,hy,w⟩ up
  exact ⟨x,hx,y,hy,w.mono (V:=openSites ω ∩ frame R r Q) (fun i hi => ⟨up i hi.1,hi.2⟩)⟩

theorem protected_mismatch_le {R r : ℝ} (rp : 0 < R) (pos : 0 < r) (Q : Quad Plane)
    (sep : Disjoint (thickening r (side Q false)) (thickening r (side Q true)))
    (fine : (4/3:ℝ)/R < r) (u v : Bias) (uv : u ≤ v) (centers : Finset Site) (k : ℕ)
    (cover : ∀ i ∈ around rp Q, ¬tile R i ⊆ collar Q r → i ∈ armSquares centers k) :
    markLaw.real {m | crossed (region R (configuration v m)) Q ∧
        ¬almostCrossed (region R (configuration u m)) r Q} ≤
      (variableLaw (varyOn (armSquares centers k) (edgeBias rp Q u v) v)).real (tubeEvent R r Q) -
      (variableLaw (varyOn (armSquares centers k) (edgeBias rp Q u v) u)).real (tubeEvent R r Q) := by
  let F := around rp Q
  let T := armSquares centers k
  let f := edgeBias rp Q u v
  let hi := varyOn T f v
  let lo := varyOn T f u
  let E := tubeEvent R r Q
  have high (i : Site) (h : i ∈ F) : hi i = v := by
    have e : f i = v := ite_eq_left h
    simp [hi,varyOn,e]
  have low (i : Site) (h : ¬tile R i ⊆ collar Q r) : lo i = u := by
    by_cases fr : i ∈ F
    · exact ite_eq_left (cover i fr h)
    have e : f i = u := ite_eq_right fr
    simp [lo,varyOn,e]
  have meas : MeasurableSet E := cylinder_measurable (finite_tube_sites rp r Q) (tube_reads R r Q)
  have incl : varied lo ⁻¹' E ⊆ varied hi ⁻¹' E := by
    intro m yes
    refine tube_inc R r Q yes ?_
    intro x hx
    have le : lo x ≤ hi x := by
      unfold lo hi varyOn
      split
      · exact uv
      exact le_rfl
    exact monotone_configuration m le x hx
  rw [←(measurePreserving_varied hi).measureReal_preimage meas.nullMeasurableSet,
    ←(measurePreserving_varied lo).measureReal_preimage meas.nullMeasurableSet,
    ←measureReal_sdiff incl (meas.preimage (measurePreserving_varied lo).measurable)]
  refine measureReal_mono ?_
  rintro m ⟨yes,no⟩
  have eq : EqOn (configuration v m) (varied hi m) {i | (rectangle Q ∩ tile R i).Nonempty} := by
    intro i hi'
    have h : i ∈ F := by simpa only [F,around,Set.Finite.mem_toFinset] using hi'
    simp only [configuration,varied,high i h]
  refine ⟨discrete_of_crossed rp fine Q _ ((GPSQuad.tile_reads Q eq).mp yes),?_⟩
  intro hit
  apply no
  apply tube_trim pos sep _ (tube_of_discrete rp Q (varied lo m) hit)
  rintro x ⟨col,out⟩
  obtain ⟨i,op,inside⟩ := mem_iUnion₂.mp col
  have h : ¬tile R i ⊆ collar Q r := fun sub => out (sub inside)
  refine mem_iUnion₂.mpr ⟨i,?_,inside⟩
  simpa only [openSites,mem_ofPred_eq,configuration,varied,low i h] using op

#print axioms protected_mismatch_le
end KiwiLean.R404.Triangular.GPSPlane
