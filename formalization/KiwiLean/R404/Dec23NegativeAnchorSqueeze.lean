import KiwiLean.R404.Dec23OrderLawSqueeze
import KiwiLean.R404.Dec23OrderedPhysicalState
import KiwiLean.R404.Dec23AnchorMeshDilation
/-! All negative tilted weak laws from just one calibrated negative
original integer-mesh state law. Its probabilities need not be
monotone as functions of the mesh. No common trajectory or coupling
to a continuum law, no J1, no pivotal estimates and no time modulus.
The comparison couplings on each REAL mesh are built from the true
common independent uniform labels. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane
open Set Filter Real MeasureTheory Metric DiskThreshold GPSMarks
open scoped ENNReal Topology
def negativeSlope (a:ℝ) (c:Factor):ℝ:=-a/c.val^(3/4:ℝ)
theorem negativeSlope_strict {a:ℝ}(ap:0<a){c z:Factor}(lt:c.val<z.val):
    negativeSlope a c<negativeSlope a z:=by
  have pow:=Real.rpow_lt_rpow c.property.le lt (by norm_num:(0:ℝ)<3/4)
  have lower:=div_lt_div_of_pos_left ap (Real.rpow_pos_of_pos c.property (3/4:ℝ)) pow
  simpa only [negativeSlope,neg_div] using neg_lt_neg lower

theorem state_at_any_negative_slope {q:ℕ→Bias}{v:ProbabilityMeasure State}{a:ℝ}(ap:0<a)
    (base:Tendsto (natBiasLaw q) atTop (𝓝 v))
    (raw:Tendsto (fun n:ℕ=>((q n:ℝ)-1/2)*((n+1:ℕ):ℝ)^(3/4:ℝ)) atTop (𝓝 (-a)))
    (c:Factor){R:ℕ→ℝ}(rp:∀i,0<R i) (big:Tendsto R atTop atTop) (p:ℕ→Bias)
    (scaledBias:Tendsto (fun i=>((p i:ℝ)-1/2)*(R i)^(3/4:ℝ)) atTop (𝓝 (negativeSlope a c))):
    Tendsto (fun n=>meshStateLaw (⟨R n,rp n⟩,p n)) atTop (𝓝 (v.map (dilate c))):=by
  obtain ⟨l,_,lh,ll⟩:=exists_seq_strictMono_tendsto' c.property
  obtain ⟨h,_,hh,hl⟩:=exists_seq_strictAnti_tendsto c.val
  let L:=fun k:ℕ=>(⟨l k,(lh k).1⟩:Factor)
  let H:=fun k:ℕ=>(⟨h k,c.property.trans (hh k)⟩:Factor)
  have limL:Tendsto L atTop (𝓝 c):=tendsto_subtype_rng.mpr ll
  have limH:Tendsto H atTop (𝓝 c):=tendsto_subtype_rng.mpr hl
  let B:=fun (f:Factor) (n:ℕ)=>q ⌊f.val*R n⌋₊
  let O:=fun (f:Factor) (n:ℕ)=>meshStateLaw (⟨R n,rp n⟩,B f n)
  apply OrderedRead.two_scale_squeeze GPSHereditary.included_closed (fun x y=>state_law_antisymm x y)
    (fun k=>O (L k)) (fun k=>O (H k)) _ (fun k=>v.map (dilate (L k))) (fun k=>v.map (dilate (H k))) _
    (dilate_one_law_continuous v limL) (dilate_one_law_continuous v limH)
    (fun k=>round_anchor_law base (L k) rp big) (fun k=>round_anchor_law base (H k) rp big)
  intro k
  have small:negativeSlope a (L k)<negativeSlope a c:=negativeSlope_strict ap (lh k).2
  have large:negativeSlope a c<negativeSlope a (H k):=negativeSlope_strict ap (hh k)
  have down:∀ᶠ n in atTop,((B (L k) n:ℝ)-1/2)*(R n)^(3/4:ℝ)<((p n:ℝ)-1/2)*(R n)^(3/4:ℝ):=
    (round_anchor_bias raw (L k) rp big).eventually_lt scaledBias small
  have up:∀ᶠ n in atTop,((p n:ℝ)-1/2)*(R n)^(3/4:ℝ)<((B (H k) n:ℝ)-1/2)*(R n)^(3/4:ℝ):=
    scaledBias.eventually_lt (round_anchor_bias raw (H k) rp big) large
  filter_upwards [down,up] with n dn un
  have pos:=Real.rpow_pos_of_pos (rp n) (3/4:ℝ)
  exact ⟨state_law_included _ _ ((sub_lt_sub_iff_right (1/2:ℝ)).mp ((mul_lt_mul_iff_left₀ pos).mp dn)).le,
    state_law_included _ _ ((sub_lt_sub_iff_right (1/2:ℝ)).mp ((mul_lt_mul_iff_left₀ pos).mp un)).le⟩

theorem negative_unit_choose (a s:ℝ) (ap:0<a) (sp:0<s):
    ∃c:Factor,negativeSlope a c= -s:=by
  let y:=a/s
  have yp:0<y:=div_pos ap sp
  refine ⟨⟨y^(4/3:ℝ),Real.rpow_pos_of_pos yp _⟩,?_⟩
  change -a/(y^(4/3:ℝ))^(3/4:ℝ)= -s
  rw [←Real.rpow_mul yp.le,show (4/3:ℝ)*(3/4)=1 by norm_num,Real.rpow_one]
  change -a/(a/s)= -s
  field_simp [ap.ne',sp.ne']

#print axioms state_at_any_negative_slope
#print axioms negative_unit_choose
end KiwiLean.R404.Triangular.GPSPlane