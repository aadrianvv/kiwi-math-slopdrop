import KiwiLean.R405.OriginalRationalNeighborhoods

/-! # Exact analytic scalar readings in the actual finite and reciprocal sphere charts -/
namespace KiwiLean.R405
open Set Filter Function Topology Complex Polynomial
open scoped OnePoint Polynomial
noncomputable section

def sphereRead (o z:OnePoint ℂ) : ℂ :=
  o.elim (z.elim 0 Inv.inv) (fun a => z.elim 0 (·-a))

@[simp] theorem sphereRead_center (o:OnePoint ℂ) : sphereRead o o=0 := by
  cases o using OnePoint.rec <;> simp [sphereRead]

theorem sphereRead_inv_parameter (v:ℂ) : sphereRead ∞ (inverseParameter v)=v := by
  by_cases e:v=0 <;> simp [sphereRead,inverseParameter,e]

theorem genuine_sphere_target_read {D:ℂ→OnePoint ℂ} (h:SphericalAnalyticLift D) :
    AnalyticAt ℂ (sphereRead (D 0) ∘ D) 0 ∧
    sphereSource (D 0) ∘ sphereRead (D 0) ∘ D =ᶠ[𝓝 0] D := by
  obtain ⟨u,hu,he|he⟩:=h
  · have eq:D 0=(u 0:OnePoint ℂ):=he.self_of_nhds
    constructor
    · apply (hu.fun_sub analyticAt_const : AnalyticAt ℂ (fun z=> u z-u 0) 0).congr
      filter_upwards [he] with z hz
      rw [Function.comp_apply,eq,hz]
      rfl
    · filter_upwards [he] with z hz
      simp [Function.comp_apply,eq,hz,sphereRead,sphereSource]
  · have eq:D 0=inverseParameter (u 0):=he.self_of_nhds
    by_cases e:u 0=0
    · have eq':D 0=∞:=by simpa [e,inverseParameter] using eq
      constructor
      · apply hu.congr
        filter_upwards [he] with z hz
        change u z=sphereRead (D 0) (D z)
        simp only [eq',hz,Function.comp_apply,sphereRead_inv_parameter]
      · filter_upwards [he] with z hz
        simp only [Function.comp_apply,eq',hz,sphereRead_inv_parameter,sphereSource,OnePoint.elim_infty]
    · have eq':D 0=((u 0)⁻¹:ℂ):=by simpa [inverseParameter,e] using eq
      have tail := hu.continuousAt.eventually_ne e
      constructor
      · apply ((hu.inv e).fun_sub analyticAt_const :
          AnalyticAt ℂ (fun z=> (u z)⁻¹-(u 0)⁻¹) 0).congr
        filter_upwards [he,tail] with z hz hn
        simp [Function.comp_apply,eq',hz,inverseParameter,hn,sphereRead]
      · filter_upwards [he,tail] with z hz hn
        simp [Function.comp_apply,eq',hz,inverseParameter,hn,sphereRead,sphereSource]

/-- A nonconstant spherical germ remains nonconstant in this actual centered
chart: the explicit local inverse determines the *whole* original point. -/
theorem sphereRead_nonconstant {D:ℂ→OnePoint ℂ} (h:SphericalAnalyticLift D)
    (hn:¬∀ᶠ z in 𝓝 (0:ℂ),D z=D 0) :
    ¬∀ᶠ z in 𝓝 (0:ℂ),sphereRead (D 0) (D z)=0 := by
  intro c
  apply hn
  filter_upwards [c,(genuine_sphere_target_read h).2] with z hz hh
  change sphereSource (D 0) (sphereRead (D 0) (D z))=D z at hh
  rw [hz,sphereSource_zero] at hh
  exact hh.symm


#print axioms genuine_sphere_target_read
#print axioms sphereRead_nonconstant
end
end KiwiLean.R405
