import KiwiLean.R405.ActualSphericalComposition
import KiwiLean.R405.SchwarzAnalyticTrace
/-! # The real structure preserves the actual ramification index
The centered affine and reciprocal sphere charts intertwine complex
conjugation exactly. Reflecting the analytic unit in a local factorization
therefore preserves the positive local order, including over infinity. -/
namespace KiwiLean.R405
open Set Filter Function Topology Complex
open scoped OnePoint ComplexConjugate
noncomputable section
namespace GenuineRationalPair
local notation "Jℂ" => OnePoint.map (conj:ℂ→ℂ)
theorem parameter_conjugate (x:OnePoint ℂ) (z:ℂ) :
    Jℂ (parameter x z) = parameter (Jℂ x) (conj z) := by
  cases x using OnePoint.rec with
  | coe x => change ((conj (z+x):ℂ):OnePoint ℂ) = ((conj z+conj x:ℂ):OnePoint ℂ)
             rw [map_add]
  | infty => change Jℂ (inverseParameter z) = inverseParameter (conj z)
             by_cases hz:z=0
             · simp [inverseParameter,hz]
             · have hc:conj z≠0:=by simpa using hz
               simp [inverseParameter,hz,hc]
theorem genuine_mirror_map (p:GenuineRationalPair) (r:Function.Commute p.f Jℂ) (x:OnePoint ℂ) :
    p.localMap (Jℂ x) =ᶠ[𝓝 0] mirror (p.localMap x) := by
  have ct:Tendsto conj (𝓝 (0:ℂ)) (𝓝 0):=by simpa using (continuous_conj.tendsto (0:ℂ))
  have L:=(p.local_parameter_relation x).comp_tendsto ct
  filter_upwards [L,p.local_parameter_relation (Jℂ x)] with z l m
  apply parameter_injective (p.f (Jℂ x))
  change p.f (parameter x (conj z))=parameter (p.f x) (p.localMap x (conj z)) at l
  change p.f (parameter (Jℂ x) z)=parameter (p.f (Jℂ x)) (p.localMap (Jℂ x) z) at m
  rw [←m]
  change p.f (parameter (Jℂ x) z)=parameter (p.f (Jℂ x)) (conj (p.localMap x (conj z)))
  rw [r x,←parameter_conjugate]
  calc p.f (parameter (Jℂ x) z) = p.f (Jℂ (parameter x (conj z))) := by rw [parameter_conjugate,conj_conj]
       _ = Jℂ (p.f (parameter x (conj z))) := r _
       _ = _ := congrArg Jℂ l

theorem real_local_degree (p:GenuineRationalPair) (r:Function.Commute p.f Jℂ) (x:OnePoint ℂ) :
    p.e (Jℂ x) = p.e x := by
  have H := p.genuine_mirror_map r x
  have ct:Tendsto conj (𝓝 (0:ℂ)) (𝓝 0):=by simpa using (continuous_conj.tendsto (0:ℂ))
  obtain ⟨u,ua,u0,loc⟩:=(p.localMap_analytic x).analyticOrderAt_eq_natCast.mp (p.localMap_order x)
  have ord:analyticOrderAt (p.localMap (Jℂ x)) 0 = (p.e x:ℕ∞) :=by
    apply (p.localMap_analytic _).analyticOrderAt_eq_natCast.mpr
    refine ⟨mirror u,by simpa using analytic_mirror ua,?_,?_⟩
    · simpa only [mirror,Function.comp_apply,map_zero,map_ne_zero] using u0
    · filter_upwards [H,ct.eventually loc] with z eq v
      change p.localMap (Jℂ x) z=conj (p.localMap x (conj z)) at eq
      rw [eq,v]
      simp only [sub_zero,smul_eq_mul,map_mul,map_pow,conj_conj,mirror,Function.comp_apply]
  rw [p.localMap_order] at ord
  exact_mod_cast ord
#print axioms genuine_mirror_map
#print axioms real_local_degree
end GenuineRationalPair
end
end KiwiLean.R405