import KiwiLean.R033.DoubleSech
import KiwiLean.R033.NegativeCompactSech
import KiwiLean.R033.CurveWallContact

/-! Compact tests remain continuity sets under arbitrary laws for the
two truncated windows. The third, independent stationary noise is
enough to exclude contact at every point of the compact interval. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real TopologicalSpace KiwiLean.P4b KiwiLean.P4b.FBM
open KiwiLean.P4b.Gauss
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

def doubleEvent (J : ℝ) : Set (ℝ × DoubleState) := {u | u.2 ∈ doubleTest u.1 J}

theorem doubleEvent_closed (J : ℝ) : IsClosed (doubleEvent J) := by
  change IsClosed {u : ℝ × DoubleState | ∀ t ∈ Icc (-J) J, doubleRead u.1 u.2 t ≤ 0}
  simp only [ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le (by unfold doubleRead edge; fun_prop) continuous_const

theorem doubleEvent_inside {a J : ℝ} {z : DoubleState}
    (pass : ∀ t ∈ Icc (-J) J, doubleRead a z t < 0) : (a,z) ∈ interior (doubleEvent J) := by
  let R (u : ℝ × DoubleState) : C(ℝ,ℝ) :=
    ⟨doubleRead u.1 u.2,by unfold doubleRead edge; fun_prop⟩
  have cr := ContinuousMap.continuous_of_continuous_uncurry R doubleRead_cont
  have op := (ContinuousMap.isOpen_setOfPred_mapsTo
    (isCompact_Icc (a:=-J) (b:=J)) (isOpen_Iio (a:=(0:ℝ)))).preimage cr
  refine interior_maximal ?_ op (show MapsTo (R (a,z)) (Icc (-J) J) (Iio (0:ℝ)) from ?_)
  · intro u hu t ht
    exact (show R u t < 0 from hu ht).le
  exact fun _ ht => pass _ ht

theorem double_contact_slice (G : PathLaw stationary) (a : ℝ) {J : ℝ} (jp : 0 ≤ J)
    (x : C(ℝ,ℝ) × C(ℝ,ℝ)) :
    G.μ {w | (a,x,G.path w) ∈ frontier (doubleEvent J)} = 0 := by
  let T := Icc (-J) J
  let : Nonempty T := ⟨⟨0,⟨neg_nonpos.mpr jp,jp⟩⟩⟩
  let t (i : ℕ) : ℝ := denseSeq T i
  let b (u : ℝ) := edge u (exp 0) * edge (-u) (exp 0)
  let c (u : ℝ) := edge (-u) a * x.1 u + edge u (exp 0) * x.2 (-u)
  let g (u : ℝ) := -c u / b u
  have bp (u) : 0 < b u := mul_pos (edge_pos ..) (edge_pos ..)
  have cg : Continuous g := (show Continuous c by unfold c edge; fun_prop).neg.div
    (show Continuous b by unfold b edge; fun_prop) (fun u => (bp u).ne')
  have read (u) (w : G.Ω) :
      doubleRead a (x,G.path w) u = c u + G.X (-u) w * b u := by
    change edge (-u) a * x.1 u + edge u (exp 0) *
      (x.2 (-u) + edge (-u) (exp 0)*G.X (-u) w) = _
    unfold c b
    ring
  obtain ⟨d,hd⟩ := (show IsCompact T from isCompact_Icc).image cg |>.bddBelow
  obtain ⟨p,hp,floor⟩ := negative_compact_countable G (show 0 ≤ 2*J by positivity)
    (le_max_left 0 (1-d))
  have loc (i) : -t i ∈ Icc (-J) (-J+2*J) := by
    have e : t i ∈ T := (denseSeq T i).2
    constructor <;> linarith only [e.1,e.2]
  have low : 0 < G.μ.real {w | ∀ i, G.X (-t i) w ≤ g (t i)-1} := by
    refine hp.trans_le ((floor (-J) _ loc).trans (measureReal_mono ?_))
    intro w hw i
    apply (hw i).trans
    have lb : d ≤ g (t i) := hd (mem_image_of_mem _ (denseSeq T i).2)
    linarith only [lb,le_max_right (0:ℝ) (1-d)]
  have null := gaussian_curve_null (G.gaussian.comp_right (fun i => -t i))
    (fun _ => G.meas _) (fun _ => G.mean _) (g ∘ t) low
  refine measure_mono_null ?_ null
  intro w hw
  have accepted : (a,x,G.path w) ∈ doubleEvent J := (doubleEvent_closed J).closure_eq ▸ hw.1
  constructor
  · intro i
    have e := accepted (t i) (denseSeq T i).2
    rw [read] at e
    change G.X (-t i) w ≤ g (t i)
    apply (le_div_iff₀ (bp _)).mpr
    linarith only [e]
  intro n strict
  apply hw.2
  apply doubleEvent_inside
  intro u hu
  have far : G.X (-u) w ≤ g u - 1/((n:ℝ)+1) := by
    apply (denseRange_denseSeq T).induction_on
      (p:=fun x => G.X (-x) w ≤ g x - 1/((n:ℝ)+1)) ⟨u,hu⟩
      (isClosed_le ((G.cont _).comp continuous_subtype_val.neg)
        ((cg.comp continuous_subtype_val).sub continuous_const))
    exact strict
  have close := (lt_div_iff₀ (bp u)).mp (far.trans_lt (sub_lt_self _ (by positivity)))
  rw [read]
  linarith only [close]

#print axioms double_contact_slice
end KiwiLean.R033
