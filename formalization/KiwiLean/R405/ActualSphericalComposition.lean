import KiwiLean.R405.ActualSphericalAnalyticOrder
import KiwiLean.R405.ActualSphereBranchData

namespace KiwiLean.R405
open Polynomial Filter Function
open scoped OnePoint Polynomial Topology
noncomputable section

/-- A normalized, genuine, degree-at-least-two rational map in its literal
homogeneous coordinate representation. -/
structure GenuineRationalPair where
  n : ℕ
  degree_ge : 2≤n
  P : ℂ[X]
  Q : ℂ[X]
  qne : Q≠0
  nonconstant : ∀ c : ℂ,P≠C c*Q
  pd : P.natDegree≤n
  qd : Q.natDegree≤n
  no_common : ∀ z,P.eval z≠0 ∨ Q.eval z≠0
  top : P.coeff n≠0 ∨ Q.coeff n≠0

namespace GenuineRationalPair

def f (p : GenuineRationalPair) := sphereRational p.n p.P p.Q
def e (p : GenuineRationalPair) := sphereLocalOrder p.n p.P p.Q
def parameter (x : OnePoint ℂ) : ℂ→OnePoint ℂ :=
  x.elim inverseParameter (fun z t => ((t+z:ℂ):OnePoint ℂ))

theorem parameter_injective (x : OnePoint ℂ) : Injective (parameter x) := by
  cases x using OnePoint.rec with
  | coe z =>
    intro a b h
    exact add_right_cancel (OnePoint.coe_injective h)
  | infty =>
    intro a b h
    change inverseParameter a=inverseParameter b at h
    by_cases ha : a=0
    · by_cases hb : b=0
      · exact ha.trans hb.symm
      · simp [inverseParameter,ha,hb] at h
    · by_cases hb : b=0
      · simp [inverseParameter,ha,hb] at h
      · have H : a⁻¹=b⁻¹ := OnePoint.coe_injective (by simpa [inverseParameter,ha,hb] using h)
        exact inv_injective H

def localMap (p : GenuineRationalPair) (x : OnePoint ℂ) : ℂ→ℂ :=
  fun t => centeredSphericalGerm p.n p.P p.Q x (t+sphericalBase x)

theorem epos (p : GenuineRationalPair) (x : OnePoint ℂ) : 0<p.e x :=
  sphereLocalOrder_pos p.n p.P p.Q p.qne p.nonconstant p.pd p.qd p.no_common p.top x

theorem centered_analytic (p : GenuineRationalPair) (x : OnePoint ℂ) :
    AnalyticAt ℂ (centeredSphericalGerm p.n p.P p.Q x) (sphericalBase x) := by
  by_contra hn
  have H := centered_spherical_order p.n p.P p.Q p.qne p.nonconstant p.no_common p.top x
  rw [analyticOrderAt_of_not_analyticAt hn] at H
  have hp := p.epos x
  exact (Nat.ne_of_gt hp) (by exact_mod_cast H.symm)

theorem centered_zero (p : GenuineRationalPair) (x : OnePoint ℂ) :
    centeredSphericalGerm p.n p.P p.Q x (sphericalBase x)=0 := by
  apply (p.centered_analytic x).analyticOrderAt_ne_zero.mp
  rw [centered_spherical_order p.n p.P p.Q p.qne p.nonconstant p.no_common p.top x]
  exact_mod_cast (Nat.ne_of_gt (p.epos x))

theorem localMap_analytic (p : GenuineRationalPair) (x : OnePoint ℂ) :
    AnalyticAt ℂ (p.localMap x) 0 := by
  have H : AnalyticAt ℂ (fun t : ℂ => t+sphericalBase x) 0 := by fun_prop
  exact (p.centered_analytic x).comp_of_eq H (by simp)

theorem localMap_zero (p : GenuineRationalPair) (x : OnePoint ℂ) : p.localMap x 0=0 := by
  simpa [localMap] using p.centered_zero x

theorem localMap_order (p : GenuineRationalPair) (x : OnePoint ℂ) :
    analyticOrderAt (p.localMap x) 0 = (p.e x:ℕ∞) := by
  have H : AnalyticAt ℂ (fun t : ℂ => t+sphericalBase x) 0 := by fun_prop
  have H' : deriv (fun t : ℂ => t+sphericalBase x) 0 ≠ 0 := by simp
  unfold localMap
  change analyticOrderAt ((centeredSphericalGerm p.n p.P p.Q x) ∘ (fun t=>t+sphericalBase x)) 0 = _
  rw [analyticOrderAt_comp_of_deriv_ne_zero H H']
  simp only [zero_add]
  exact centered_spherical_order p.n p.P p.Q p.qne p.nonconstant p.no_common p.top x

/-- The actual target projective chart agrees locally with the centered
finite ratio or inverse ratio, for a genuine nonzero pair of center values. -/
private theorem projective_param_local (A B : ℂ[X]) (z : ℂ)
    (h : A.eval z≠0 ∨ B.eval z≠0) :
    let y := projectiveValue (A.eval z) (B.eval z)
    let g : ℂ→ℂ := y.elim (fun t=>B.eval t/A.eval t) (fun c t=>A.eval t/B.eval t-c)
    (fun t=>projectiveValue (A.eval (t+z)) (B.eval (t+z))) =ᶠ[𝓝 0]
      (fun t=>parameter y (g (t+z))) := by
  dsimp only
  by_cases hb : B.eval z=0
  · have ha := h.resolve_right (not_not.mpr hb)
    have H : ∀ᶠ t : ℂ in 𝓝 0, A.eval (t+z)≠0 := by
      have K : ContinuousAt (fun t : ℂ=>A.eval (t+z)) 0 := by fun_prop
      exact K.eventually_ne (by simpa using ha)
    filter_upwards [H] with t ht
    rw [show projectiveValue (A.eval z) (B.eval z)=∞ by simp [projectiveValue,hb]]
    change projectiveValue (A.eval (t+z)) (B.eval (t+z)) =
      inverseParameter (B.eval (t+z)/A.eval (t+z))
    by_cases hbt : B.eval (t+z)=0
    · simp [projectiveValue,inverseParameter,hbt]
    · simp [projectiveValue,inverseParameter,hbt,ht]
  · have H : ∀ᶠ t : ℂ in 𝓝 0, B.eval (t+z)≠0 := by
      have K : ContinuousAt (fun t : ℂ=>B.eval (t+z)) 0 := by fun_prop
      exact K.eventually_ne (by simpa using hb)
    filter_upwards [H] with t ht
    rw [show projectiveValue (A.eval z) (B.eval z)=(A.eval z/B.eval z:ℂ) by simp [projectiveValue,hb]]
    change projectiveValue (A.eval (t+z)) (B.eval (t+z)) =
      ((A.eval (t+z)/B.eval (t+z)-A.eval z/B.eval z+A.eval z/B.eval z:ℂ):OnePoint ℂ)
    simp [projectiveValue,ht]

theorem local_parameter_relation (p : GenuineRationalPair) (x : OnePoint ℂ) :
    p.f ∘ parameter x =ᶠ[𝓝 0] parameter (p.f x) ∘ p.localMap x := by
  cases x using OnePoint.rec with
  | coe z =>
    exact projective_param_local p.P p.Q z (p.no_common z)
  | infty =>
    let A := reflect p.n p.P
    let B := reflect p.n p.Q
    have H : A.eval 0≠0 ∨ B.eval 0≠0 := by simpa [A,B,reflected_eval_zero] using p.top
    have E := projective_param_local A B 0 H
    have hy : p.f ∞=projectiveValue (A.eval 0) (B.eval 0) := by simp [f,sphereRational,A,B,reflected_eval_zero]
    filter_upwards [E] with t ht
    change sphereRational p.n p.P p.Q (inverseParameter t) =
      parameter (p.f ∞) (p.localMap ∞ t)
    rw [rational_reciprocal_chart p.n p.P p.Q p.pd p.qd t]
    rw [show p.localMap ∞ t =
        (p.f ∞).elim (fun w=>B.eval w/A.eval w) (fun c w=>A.eval w/B.eval w-c) t by
          simp [localMap,centeredSphericalGerm,sphericalBase,sphericalNumerator,A,B,f]]
    rw [hy]
    simpa [A,B] using ht

theorem localMap_tendsto (p : GenuineRationalPair) (x : OnePoint ℂ) :
    Tendsto (p.localMap x) (𝓝 0) (𝓝 0) := by
  have H : Tendsto (p.localMap x) (𝓝 0) (𝓝 (p.localMap x 0)) := (p.localMap_analytic x).continuousAt
  simpa only [p.localMap_zero x] using H

/-- The genuine analytic local maps of a commuting square coincide as germs
in the actual centered source and target coordinates. -/
theorem local_square (a b c d : GenuineRationalPair) (x : OnePoint ℂ)
    (h : a.f ∘ b.f = c.f ∘ d.f) :
    a.localMap (b.f x) ∘ b.localMap x =ᶠ[𝓝 0]
      c.localMap (d.f x) ∘ d.localMap x := by
  have Hx : a.f (b.f x)=c.f (d.f x) := congrFun h x
  have H1 := b.local_parameter_relation x
  have H2 := (a.local_parameter_relation (b.f x)).comp_tendsto (b.localMap_tendsto x)
  have H3 := d.local_parameter_relation x
  have H4 := (c.local_parameter_relation (d.f x)).comp_tendsto (d.localMap_tendsto x)
  filter_upwards [H1,H2,H3,H4] with z h1 h2 h3 h4
  apply parameter_injective (a.f (b.f x))
  simp only [Function.comp_apply] at h1 h2 h3 h4 ⊢
  rw [Hx]
  calc
    parameter (c.f (d.f x)) (a.localMap (b.f x) (b.localMap x z)) =
        a.f (parameter (b.f x) (b.localMap x z)) := by rw [← Hx, ← h2]
    _ = a.f (b.f (parameter x z)) := by rw [← h1]
    _ = c.f (d.f (parameter x z)) := congrFun h (parameter x z)
    _ = c.f (parameter (d.f x) (d.localMap x z)) := by rw [h3]
    _ = _ := h4

/-- The actual multiplicative local-degree equation for every commuting
rational square, including any of the four points at infinity. -/
theorem local_degree_square (a b c d : GenuineRationalPair) (x : OnePoint ℂ)
    (h : a.f ∘ b.f = c.f ∘ d.f) :
    a.e (b.f x)*b.e x=c.e (d.f x)*d.e x := by
  -- Here the first analyticity facts have center 0, as required by the
  -- actual inner local maps, which vanish at their centers.
  have A' : analyticOrderAt (a.localMap (b.f x) ∘ b.localMap x) 0 =
      (a.e (b.f x):ℕ∞)*(b.e x:ℕ∞) := by
    have ha : AnalyticAt ℂ (a.localMap (b.f x)) (b.localMap x 0) := by
      rw [b.localMap_zero x]; exact a.localMap_analytic _
    rw [ha.analyticOrderAt_comp (b.localMap_analytic x),b.localMap_zero x]
    simp only [sub_zero,a.localMap_order,b.localMap_order]
  have B' : analyticOrderAt (c.localMap (d.f x) ∘ d.localMap x) 0 =
      (c.e (d.f x):ℕ∞)*(d.e x:ℕ∞) := by
    have hc : AnalyticAt ℂ (c.localMap (d.f x)) (d.localMap x 0) := by
      rw [d.localMap_zero x]; exact c.localMap_analytic _
    rw [hc.analyticOrderAt_comp (d.localMap_analytic x),d.localMap_zero x]
    simp only [sub_zero,c.localMap_order,d.localMap_order]
  have H := analyticOrderAt_congr (local_square a b c d x h)
  rw [A',B',← ENat.natCast_mul,← ENat.natCast_mul] at H
  exact_mod_cast H

#print axioms local_parameter_relation
#print axioms local_degree_square
end GenuineRationalPair
end
end KiwiLean.R405
