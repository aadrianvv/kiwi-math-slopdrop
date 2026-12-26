import KiwiLean.R007.WhiteLoads
import KiwiLean.P4a.IsonormalLaw

/-! The genuine stationary and finite-window Gaussian fields driven by a
single real white noise. Independence here concerns the entire interior
field and the entire pair of external noises, not just a covariance at a
single time. The almost sure decomposition is simultaneous on any countable
family of observation times, in particular on all rational times. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set MeasureTheory ProbabilityTheory Filter Real KiwiLean.P4a.Isonormal
open scoped RealInnerProductSpace

theorem stationary_realisation :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P ∧
      ∃ G : ℝ → Ω → ℝ, (∀ t, Measurable (G t)) ∧ IsGaussianProcess G P ∧
        (∀ t, (∫ ω, G t ω ∂P) = 0) ∧ ∀ s t, (∫ ω,G s ω*G t ω ∂P)=covariance (t-s) := by
  obtain ⟨Ω,m,P,p,G,hm,hg,hz,hc⟩:=exists_gaussian_family load
  exact ⟨Ω,m,P,p,G,hm,hg,hz,fun s t=>(hc s t).trans (load_inner _ _)⟩

def exterior (T:ℝ) : Bool → Driving
  | false=>beginNoise
  | true=>endNoise T

theorem interior_exterior (T t:ℝ) (i:Bool) : ⟪interior T t,exterior T i⟫=0 := by
  cases i
  · apply localLoad_orthogonal (Ioc 0 T) (Iic 0) measurableSet_Ioc measurableSet_Iic
    exact Set.disjoint_left.mpr fun _ hx hy=>hx.1.not_ge hy
  · apply localLoad_orthogonal (Ioc 0 T) (Ioi T) measurableSet_Ioc measurableSet_Ioi
    exact Ioc_disjoint_Ioi_same

theorem exteriors_orthogonal {T:ℝ} (hT:0≤T) : ⟪beginNoise,endNoise T⟫=0 := by
  apply localLoad_orthogonal
  exact Set.disjoint_left.mpr fun _ hx hy=>hy.not_ge (hx.trans hT)

variable {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω} {J:Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}

theorem independent_endpoints
    (law:∀ x,HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P) (T:ℝ) :
    IndepFun (fun ω s=>J (interior T s) ω) (fun ω i=>J (exterior T i) ω) P :=
  eval_indep law (interior T) (exterior T) (interior_exterior T)

theorem endpoints_independent
    (law:∀ x,HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P) {T:ℝ} (hT:0≤T) :
    IndepFun ⇑(J beginNoise) ⇑(J (endNoise T)) P := by
  have H:=eval_indep law (fun _:Unit=>beginNoise) (fun _:Unit=>endNoise T)
    (fun _ _=>exteriors_orthogonal hT)
  exact H.comp (measurable_pi_apply ()) (measurable_pi_apply ())

theorem split_observation (J:Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)) {T t:ℝ} (ht:t∈Icc 0 T) :
    ⇑(J (load t))=ᵐ[P] fun ω=>J (interior T t) ω+exp (-t/2)*J beginNoise ω+
      exp (-(T-t)/2)*J (endNoise T) ω := by
  let L:=J (interior T t)
  let A:=J beginNoise
  let B:=J (endNoise T)
  let a:=exp (-t/2)
  let b:=exp (-(T-t)/2)
  rw [load_split ht,map_add,map_add,map_smul,map_smul]
  filter_upwards [Lp.coeFn_add (L+a • A) (b • B),Lp.coeFn_add L (a • A),
    Lp.coeFn_smul a A,Lp.coeFn_smul b B] with ω p q u v
  change ((L+a • A)+b • B) ω = _
  rw [p]
  change (L+a • A) ω+(b • B) ω=_
  rw [q,v]
  change (L ω+(a • A) ω)+b*B ω=_
  rw [u]
  rfl

theorem split_countable {ι:Type} [Countable ι] (J:Driving →ₗᵢ[ℝ] (Lp ℝ 2 P))
    {T:ℝ} (q:ι→ℝ) (hq:∀ i,q i∈Icc 0 T) :
    ∀ᵐ ω ∂P, ∀ i, J (load (q i)) ω=J (interior T (q i)) ω+
      exp (-(q i)/2)*J beginNoise ω+exp (-(T-q i)/2)*J (endNoise T) ω :=
  ae_all_iff.mpr fun i=>split_observation J (hq i)

#print axioms stationary_realisation
#print axioms independent_endpoints
#print axioms endpoints_independent
#print axioms split_countable
end KiwiLean.R007.Gaussian
