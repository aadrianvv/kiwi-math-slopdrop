import KiwiLean.R404.Dec23SingleSquareQuantile
import KiwiLean.R404.Dec23OrderedPhysicalState
import KiwiLean.R404.Dec23IntegerDiskClock
/-! Honest common probe for threshold calibration: the closed Voronoi
mosaic is crossed by a compact connected set in the stated SAME
geometric quad. The two inputs are observations of precisely this
event, with no silent identification of finite inner/outer board conventions. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane
open Set Filter Real MeasureTheory Metric GPSMarks
open scoped ENNReal Topology
def clipBias (x:ℝ):Bias:=⟨max 0 (min 1 (1/2+x)),le_max_left ..,max_le zero_le_one (min_le_left _ _)⟩
theorem clipBias_mono:Monotone clipBias:=fun x y h=>show max 0 (min 1 (1/2+x))≤max 0 (min 1 (1/2+y)) from
  max_le_max le_rfl (min_le_min le_rfl (add_le_add_right h _))
theorem clipBias_sub (u:Bias):clipBias ((u:ℝ)-1/2)=u:=by
  apply Subtype.ext
  change max 0 (min 1 (1/2+((u:ℝ)-1/2)))=u.val
  rw [show 1/2+((u:ℝ)-1/2)=(u:ℝ) by ring,min_eq_right u.property.2,max_eq_right u.property.1]
def quadChance (Q:GPSQuad.Quad Plane) (n:ℕ) (p:Bias):ℝ:=
  (meshStateLaw (⟨(n+1:ℕ),by exact_mod_cast Nat.zero_lt_succ n⟩,p):Measure State).real {v|Q∈v.crossed}
theorem quadChance_mono (Q:GPSQuad.Quad Plane) (n:ℕ):Monotone (quadChance Q n):=by
  intro p q h
  have H:=OrderedRead.test_le (state_law_included (n+1:ℕ) (by exact_mod_cast Nat.zero_lt_succ n) h)
    {v:State|Q∈v.crossed} (GPSQuad.fixed_crossing_closed Q).measurableSet (fun {_ _} inc hx=>inc hx)
  exact ENNReal.toReal_mono (measure_ne_top _ _) H
theorem quadChance_literal (Q:GPSQuad.Quad Plane) (n:ℕ) (p:Bias):
    quadChance Q n p=(siteLaw p).real {w|GPSQuad.crossed (⋃z∈openSites w,tile (n+1:ℕ) z) Q}:=by
  let rp:0<((n+1:ℕ):ℝ):=by exact_mod_cast Nat.zero_lt_succ n
  change (((siteLaw p).map (encode (n+1:ℕ) rp)) {v|Q∈v.crossed}).toReal=_
  rw [Measure.map_apply (continuous_encode _ _).measurable (GPSQuad.fixed_crossing_closed Q).measurableSet]
  rfl
theorem signed_shift_from_one_quad {U:ℝ→Set Site}{C d:ℝ}(disk:Clock.DiskInput U C d)
    (Q:GPSQuad.Quad Plane) (F:ℝ→ℝ) (strict:StrictMono F) (cont:Continuous F) (tail:Tendsto F atBot (𝓝 0))
    (crossing:∀t,Tendsto (fun n=>quadChance Q n (clipBias (t*ThresholdClock.step (fun j=>Clock.weight (U j)) n))) atTop (𝓝 (F t)))
    (q:ℕ→Bias){b:ℝ}(bp:0<b) (small:b<F 0)
    (single:Tendsto (fun n=>quadChance Q n (q n)) atTop (𝓝 b)):
    ∃A:ℝ,0<A ∧ Tendsto (fun n:ℕ=>((q n:ℝ)-1/2)*((n+1:ℕ):ℝ)^(3/4:ℝ)) atTop (𝓝 (-A)):=by
  apply ThresholdClock.single_negative_quantile (fun n x=>quadChance Q n (clipBias x))
    (fun n=>(quadChance_mono Q n).comp clipBias_mono) disk.positive (disk.asymptotic.comp tendsto_natCast_atTop_atTop)
    F strict cont tail crossing _ bp small
  simpa only [clipBias_sub] using single
#print axioms quadChance_literal
#print axioms signed_shift_from_one_quad
end KiwiLean.R404.Triangular.GPSPlane