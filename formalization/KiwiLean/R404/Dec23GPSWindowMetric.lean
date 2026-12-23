import KiwiLean.R404.Dec23GPSCoreRisk

/-! A supremum over *both* time directions in the actual compact-quad
state is priced by genuinely protected four-flank events in a finite
list of fixed physical regions. The localization radii grow linearly
in the physical mesh; there is no microscopic degeneracy in the estimate. -/
noncomputable section
open Real Set Filter Metric MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology Classical
namespace KiwiLean.R404.Triangular.GPSPlane
open GPSMarks GPSQuad GPSCutoff GPSLocal

private theorem almost_mono {r s : ℝ} (h : r≤s) {V : Set Plane} {Q : Quad Plane} :
    almostCrossed V r Q → almostCrossed V s Q := by
  rintro ⟨K,C,N,U,⟨a,ak,al⟩,b,bk,br⟩
  exact ⟨K,C,N,U.trans (inter_subset_inter (thickening_mono h _) Subset.rfl),
    ⟨a,ak,thickening_mono h _ al⟩,b,bk,thickening_mono h _ br⟩

def macroRadius (r R : ℝ) : ℕ := ⌊r*R/16⌋₊

theorem macro_room {r R : ℝ} (rp : 0<R) (span : 64≤r*R) :
    2≤macroRadius r R ∧ r*R/32≤(macroRadius r R:ℝ) ∧
      (4/3 + 2*((macroRadius r R+1:ℕ):ℝ))/R<r/2 := by
  have n : 0≤r*R/16 := by linarith
  have H := Nat.floor_le n
  have I := Nat.lt_floor_add_one (r*R/16)
  change (macroRadius r R:ℝ)≤r*R/16 at H
  change r*R/16<(macroRadius r R:ℝ)+1 at I
  refine ⟨by exact_mod_cast (show (2:ℝ)≤macroRadius r R by linarith only [span,I]),by linarith only [span,I],?_⟩
  rw [div_lt_iff₀ rp,Nat.cast_add_one]
  nlinarith only [span,H]

theorem signed_window_metric_bound (d : Set (Quad Plane)) (hd : Dense d) {δ : ℝ} (pos : 0<δ) :
    ∃ G : Finset (GPSHereditary.Guard GPSQuad.Robust d), ∃ r : GPSHereditary.Guard GPSQuad.Robust d → ℝ,
      (∀g,0<r g) ∧ ∀ᶠ R : ℝ in atTop, ∀ (rp : 0<R) {T rate : ℝ} (hr : 0≤rate) (hT : 0≤T)
        (keep : Config → Set Site) (_meas : ∀i,MeasurableSet {w | i∈keep w}),
      let q := activatedBias rate T hr hT
      markLaw.real {m | ∃s∈Icc (-T) T, δ≤dist (encode R rp (process rate hr m s)) (encode R rp (signedCut rate hr keep m s))} ≤
        ∑g : G, 2*q.val*(∑i : around rp g.val.val.2,
          ((siteLaw half).prod (siteLaw q)).real (coreRisk i (macroRadius (r g.val) R) keep)) := by
  obtain ⟨G,z,hz,H⟩ := finite_almost_metric (Ω:=Marks) (T:=ℝ) d hd pos
  choose v hv dis using (fun g : GPSHereditary.Guard GPSQuad.Robust d => side_radii g.val.2)
  let r (g : GPSHereditary.Guard GPSQuad.Robust d) := min (z g) (v g)
  have hrp (g) : 0<r g := lt_min (hz g) (hv g)
  have sep (g) := (dis g).mono (thickening_mono (min_le_right (z g) (v g)) _) (thickening_mono (min_le_right (z g) (v g)) _)
  have large (g : G) : ∀ᶠ R : ℝ in atTop,64≤r g.val*R :=
    ((tendsto_id.const_mul_atTop (hrp g.val)).eventually_ge_atTop (64:ℝ))
  refine ⟨G,r,hrp,?_⟩
  filter_upwards [Filter.eventually_all.mpr large] with R ready
  intro rp T rate hr hT keep meas
  let q := activatedBias rate T hr hT
  let clamp (s : ℝ) := max (-T) (min T s)
  have inWindow (s) : clamp s ∈ Icc (-T) T :=
    ⟨le_max_left _ _,max_le (by linarith only [hT]) (min_le_left _ _)⟩
  let A (m : Marks) (s : ℝ) := process rate hr m (clamp s)
  let B (m : Marks) (s : ℝ) := signedCut rate hr keep m (clamp s)
  have inc : {m | ∃s∈Icc (-T) T, δ≤dist (encode R rp (process rate hr m s)) (encode R rp (signedCut rate hr keep m s))} ⊆
      {m | ∃s, δ≤dist (encode R rp (A m s)) (encode R rp (B m s))} := by
    rintro m ⟨s,hs,hh⟩
    exact ⟨s,by simpa only [A,B,clamp,min_eq_right hs.2,max_eq_right hs.1] using hh⟩
  refine ((measureReal_mono (μ:=markLaw) inc).trans (H R rp A B markLaw)).trans (Finset.sum_le_sum (fun g _ => ?_))
  let Q := g.val.val.2
  have front : adverse R Q (z g.val) A B ⊆ windowAlarm R (r g.val) T rate hr Q keep := by
    rintro m ⟨s,yes,no⟩;exact ⟨clamp s,inWindow _,Or.inl ⟨yes,fun h => no (almost_mono (min_le_left _ _) h)⟩⟩
  have back : adverse R Q (z g.val) B A ⊆ windowAlarm R (r g.val) T rate hr Q keep := by
    rintro m ⟨s,yes,no⟩;exact ⟨clamp s,inWindow _,Or.inr ⟨yes,fun h => no (almost_mono (min_le_left _ _) h)⟩⟩
  have C := macro_room rp (ready g)
  have bound := protected_cutoff_cost rp (hrp g.val) hr hT Q (sep g.val) C.1 C.2.2 keep meas
  exact (add_le_add ((measureReal_mono (μ:=markLaw) front).trans bound) ((measureReal_mono (μ:=markLaw) back).trans bound)).trans_eq (by ring)
#print axioms signed_window_metric_bound
end KiwiLean.R404.Triangular.GPSPlane
