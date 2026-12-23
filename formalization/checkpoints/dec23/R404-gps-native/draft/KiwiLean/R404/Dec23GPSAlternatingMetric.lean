import KiwiLean.R404.Dec23GPSSignedMetricLocalization
import KiwiLean.R404.Dec23GPSAlternatingWindow

/-! A supremum over *both* time directions in the actual compact-quad
state is priced by genuinely protected four-flank events in a finite
list of fixed physical regions. The localization radii grow linearly
in the physical mesh; there is no microscopic degeneracy in the estimate. -/
noncomputable section
open Real Set Filter Metric MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology Classical
namespace KiwiLean.R404.Triangular.GPSPlane
open GPSMarks GPSQuad GPSCutoff GPSLocal

theorem signed_window_alternating_bound (d : Set (Quad Plane)) (hd : Dense d) {δ : ℝ} (pos : 0<δ) :
    ∃ G : Finset (GPSHereditary.Guard GPSQuad.Robust d), ∃ r : GPSHereditary.Guard GPSQuad.Robust d → ℝ,
      (∀g,0<r g) ∧ ∀ᶠ R : ℝ in atTop, ∀ (rp : 0<R) {T rate : ℝ} (hr : 0≤rate) (hT : 0≤T)
        (keep : Config → Set Site) (_meas : ∀i,MeasurableSet {w | i∈keep w}),
      let q := activatedBias rate T hr hT
      markLaw.real {m | ∃s∈Icc (-T) T, δ≤dist (encode R rp (process rate hr m s)) (encode R rp (signedCut rate hr keep m s))} ≤
        ∑g : G, 2*q.val*(∑i : around rp g.val.val.2,
          ((siteLaw half).prod (siteLaw q)).real (angularRisk i (macroRadius (r g.val) R) keep)) := by
  obtain ⟨G,r,hrp,sep,H⟩:=signed_window_localization d hd pos
  have large (g:G):∀ᶠ R:ℝ in atTop,64≤r g.val*R:=
    (tendsto_id.const_mul_atTop (hrp g.val)).eventually_ge_atTop _
  refine ⟨G,r,hrp,?_⟩
  filter_upwards [H,Filter.eventually_all.mpr large] with R H larg
  intro rp T rate hr hT keep meas
  refine (H rp hr hT keep meas).trans (Finset.sum_le_sum (fun g _=>?_))
  have C:=macro_room rp (larg g)
  have bound:=alternating_cutoff_cost rp (hrp g.val) hr hT g.val.val.2 (sep g.val) C.1 C.2.2 keep meas
  exact (mul_le_mul_of_nonneg_left bound (show 0≤(2:ℝ) by norm_num)).trans_eq (by ring)
#print axioms signed_window_alternating_bound
end KiwiLean.R404.Triangular.GPSPlane
