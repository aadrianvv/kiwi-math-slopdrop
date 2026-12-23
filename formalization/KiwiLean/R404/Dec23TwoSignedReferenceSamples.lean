import KiwiLean.R404.Dec23ReferenceSamples
import KiwiLean.R404.Dec23UnitTagSnapshots
import KiwiLean.R404.Dec23CamiaPublishedConnections
/-! Remove all continuum-many biased-time comparisons from ordinary area
correlations. The actual signed bias, integer cell floors and probability
event agree exactly after a physical dilation of the marked plane. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory Function PeriodicPlateau KiwiLean.R398.Arm
open scoped ENNReal NNReal Topology

theorem reference_sample_dilate {m:ℕ}{s R θ ε:ℝ}(sp:0<s)(rp:0<R)
    (am:ε*s^(3/4:ℝ)=θ)(y:Fin m→ℝ×ℝ):
    sampledTagMass (nearCriticalProbability θ R) R y=
      s^(armExponent*((m+1:ℕ):ℝ))*sampledTagMass (nearCriticalProbability ε (R/s)) (R/s) (fun i=>s • y i):=by
  have p:nearCriticalProbability ε (R/s)=nearCriticalProbability θ R:=signed_cancellation sp rp am
  simp only [sampledTagMass,lattice_floor_cancels sp,p,Real.div_rpow rp.le sp.le]
  field_simp [(Real.rpow_pos_of_pos sp (armExponent*((m+1:ℕ):ℝ))).ne']

theorem reference_nonzero_from_two_signed_reads {lam:ℝ}(ne:lam≠0)
    (unit:∀ε:ℝ,ε=1 ∨ ε= -1→SignedReferenceCorrelations ε):SignedReferenceCorrelations lam:=by
  intro m mp y inj
  let s:=|lam|^(4/3:ℝ)
  let ε:ℝ:=if 0<lam then 1 else -1
  have sp:0<s:=Real.rpow_pos_of_pos (abs_pos.mpr ne) _
  have s34:s^(3/4:ℝ)=|lam|:=by dsimp only [s];rw [←Real.rpow_mul (abs_nonneg lam),show (4/3:ℝ)*(3/4)=1 by norm_num,Real.rpow_one]
  have sign:ε=1 ∨ ε= -1:=by by_cases pos:0<lam <;> simp [ε,pos]
  have am:ε*s^(3/4:ℝ)=lam:=by
    rw [s34]
    by_cases pos:0<lam
    · simp [ε,pos,abs_of_pos pos]
    · simp [ε,pos,abs_of_nonpos (le_of_not_gt pos)]
  let w:=fun i=>s • y i
  have forms:Fin.cons (α:=fun _:Fin (m+1)=>ℝ×ℝ) (0:ℝ×ℝ) w=
      fun i=>s • Fin.cons (α:=fun _:Fin (m+1)=>ℝ×ℝ) (0:ℝ×ℝ) y i:=by
    funext j
    refine Fin.cases ?_ (fun _=>rfl) j
    exact (smul_zero s).symm
  have wi:Injective (Fin.cons (0:ℝ×ℝ) w):=by
    rw [forms]
    intro i j eq
    apply inj
    have same:=congrArg (fun x:ℝ×ℝ=>s⁻¹ • x) eq
    simpa only [smul_smul,inv_mul_cancel₀ sp.ne',one_smul] using same
  obtain ⟨A,H⟩:=unit ε sign mp w wi
  have inf:Tendsto (fun r:ℝ=>r/s) atTop atTop:=by simpa only [div_eq_mul_inv,id_eq] using tendsto_id.atTop_mul_const (inv_pos.mpr sp)
  refine ⟨_,((H.comp inf).const_mul (s^(armExponent*((m+1:ℕ):ℝ)))).congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R rp
  exact (reference_sample_dilate sp rp am y).symm

theorem reference_at_zero {c:ℝ}(hc:0<c)(disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    (published:CamiaPlaneConnectionLaw):SignedReferenceCorrelations 0:=by
  intro m mp y inj
  obtain ⟨A,H⟩:=camia_point_power hc disk (camia_whole_plane_of_published published) mp y inj
  refine ⟨A,H.congr fun R=>?_⟩
  have eq:nearCriticalProbability 0 R=critical:=by
    apply Subtype.ext
    dsimp only [nearCriticalProbability]
    norm_num [critical]
  rw [eq]
  rfl

#print axioms reference_nonzero_from_two_signed_reads
#print axioms reference_at_zero
end KiwiLean.R404.Triangular.RecordCross
