import KiwiLean.R405.OriginalSheetTopology
import KiwiLean.R405.SurfaceReflection
import KiwiLean.R405.SchwarzAnalyticTrace

/-! # The real involution really is antiholomorphic on the original forward-germ surface
In *the actual atlas* constructed from primitive singular sheets, the second
chart read of the involution is holomorphic after conjugation. This is obtained
from the actual unreduced collar reflection, even at branched parameters.
-/
namespace KiwiLean.R405
open Set Filter Function Topology Complex AtlasCertificate
open scoped ComplexConjugate Manifold ContDiff
noncomputable section

def OriginalAntiholomorphic {X:Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (J:X→X) : Prop := ∀x, AnalyticAt ℂ
    (conj ∘ chartAt ℂ (J x) ∘ J ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)

theorem true_reflection_intrinsically_anti {U:Set ℂ} {Y:Type*} (hU:IsOpen U) (P:ℕ→U→Y)
    [ChartedSpace ℂ (StageSurface P)] (op:∀n,IsOpenMap (stagePoint P n))
    (orig:OriginalStageAtlasReads P (planarCenteredSheet hU)) (S:ℂ→ℂ)
    (ana:∀z∈U,AnalyticAt ℂ S z) (r:U→U) (real:∀z:U,(r z:ℂ)=conj (S z))
    (J:StageSurface P→StageSurface P) (rj:∀n z,J (stagePoint P n z)=stagePoint P n (r z)) :
    OriginalAntiholomorphic J := by
  intro x
  induction x using Quotient.inductionOn' with | _ w =>
   obtain ⟨n,u⟩:=w
   let x:=stagePoint P n u
   let e:=chartAt ℂ x
   let t:=chartAt ℂ (J x)
   let q:ℂ→StageSurface P:=stagePoint P n ∘ collarParam u
   have q0:q 0=x := by simp [q,x]
   have full:Filter.map q (𝓝 0)=𝓝 x := by
     change Filter.map (stagePoint P n ∘ (planarCenteredSheet hU).param u) (𝓝 0)=_
     rw [←Filter.map_map,((planarCenteredSheet hU).full u).self_of_nhds,(planarCenteredSheet hU).center,
       (op n).map_nhds_eq (stagePoint_continuous P n).continuousAt]
   have ex:x∈e.source := mem_chart_source ℂ x
   have hit:stagePoint P n (r u)∈t.source := by rw [←rj]; exact mem_chart_source ℂ (J x)
   have ea:AnalyticAt ℂ (e ∘ q) 0:=orig n u e (chart_mem_atlas ℂ x) ex
   have en:¬∀ᶠ z in 𝓝 (0:ℂ),(e ∘ q) z=(e ∘ q) 0 := by
     simpa only [Function.comp_apply,q0] using open_chart_nonconstant e ex q full
   let b:=t ∘ stagePoint P n ∘ collarParam (r u)
   have eb:AnalyticAt ℂ b 0:=orig n (r u) t (chart_mem_atlas ℂ (J x)) hit
   let D:ℂ→ℂ:=fun z=>S ((collarParam u z).1)-S u
   have D0:D 0=0:=by simp [D]
   have pa:AnalyticAt ℂ (fun z=>(collarParam u z).1) 0 := by
     apply (analyticAt_id.fun_add analyticAt_const).congr
     exact (collar_coordinate hU u (show (0:ℂ)+u.1∈U by simp)).symm
   have hD:AnalyticAt ℂ D 0:=by
     have hc:AnalyticAt ℂ S ((collarParam u 0).1):=by simpa only [collarParam_zero] using ana _ u.2
     exact (hc.comp (f:=fun z:ℂ=>(collarParam u z).1) pa).fun_sub analyticAt_const
   have hc (z:ℂ): conj (D z)+(r u:ℂ)=(r (collarParam u z):ℂ) := by
     simp only [D,map_sub,real,sub_add_cancel]
   have ident(z:ℂ) : collarParam (r u) (conj (D z))=r (collarParam u z) := by
     have mem : conj (D z)+(r u:ℂ)∈U := hc z ▸ (r (collarParam u z)).2
     apply Subtype.ext
     simpa only [collarParam, dite_eq_left mem] using hc z
   let H:=conj ∘ t ∘ J ∘ e.symm
   have read:AnalyticAt ℂ (H ∘ (e ∘ q)) 0 := by
     have hm:AnalyticAt ℂ (mirror b) (D 0) := by simpa only [D0,map_zero] using analytic_mirror eb
     apply (hm.comp hD).congr
     filter_upwards [(show ∀ᶠ v in 𝓝 (0:ℂ),q v∈e.source from Filter.mem_map.mp (full.le (e.open_source.mem_nhds ex)))] with v hv
     change conj (t (stagePoint P n (collarParam (r u) (conj (D v))))) =
       conj (t (J (e.symm (e (q v)))))
     rw [ident,e.left_inv hv]
     change _=conj (t (J (stagePoint P n (collarParam u v))))
     rw [rj]
   have H0:=analytic_read_reflects ea en read
   change AnalyticAt ℂ H (e (q 0)) at H0
   rw [q0] at H0
   exact H0

#print axioms true_reflection_intrinsically_anti
end
end KiwiLean.R405
