import KiwiLean.R033.GoodSiteCount
import KiwiLean.R033.CopyChoiceLaw
import Mathlib.MeasureTheory.Integral.Pi
/-! Average the conditional loss of a factor one half per switchable site
over the original iid pair experiment. This produces the exact exponential
moment (1-p/2)^N, without any anticoncentration hypothesis on a single draw. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped ENNReal
def goodRetention {X:Type*} (G:Set X) (x:X):ℝ:=1-G.indicator (fun _=>(1/2:ℝ)) x

theorem retention_product {X:Type*} (N:ℕ) (g:Set X) (v:Fin N→X):
    (∏i:Fin N,goodRetention g (v i))=(1/2:ℝ)^(goodSites N g v).card:=by
  classical
  have E(i:Fin N):goodRetention g (v i)=(if v i∈g then 1/2 else 1):=by
    by_cases h:v i∈g <;> norm_num [goodRetention,h]
  simp only [E,←Finset.prod_filter,Finset.prod_const,goodSites]

theorem average_sparse_mask (ν:Measure ℝ) [IsProbabilityMeasure ν] (N:ℕ)
    (G:Set (ℝ×ℝ)) (hg:MeasurableSet G) (S:Set (Fin N→ℝ)) (ms:MeasurableSet S)
    (H:∀v:Fin N→ℝ×ℝ,(uniformOn (Set.univ:Set (Finset (Fin N)))).real
      {s|chooseCopy s v∈S}≤(1/2:ℝ)^(goodSites N G v).card):
    (Measure.pi (fun _:Fin N=>ν)).real S ≤(1-(ν.prod ν).real G/2)^N:=by
  classical
  let η:=ν.prod ν
  let M:=Measure.pi (fun _:Fin N=>η)
  let W:=uniformOn (Set.univ:Set (Finset (Fin N)))
  let F:=fun v:Fin N→ℝ×ℝ=>∏i:Fin N,goodRetention G (v i)
  have fpos(v):0≤F v:=by dsimp only [F];rw [retention_product];positivity
  have hret:Integrable (goodRetention G) η:=(integrable_const 1).sub ((integrable_const _).indicator hg)
  have FI:Integrable F M:=Integrable.fintype_prod (fun _=>hret)
  have one:∫z,goodRetention G z ∂η=1-η.real G/2:=by
    unfold goodRetention
    rw [integral_sub (integrable_const _) ((integrable_const _).indicator hg),integral_indicator_const _ hg,integral_const]
    simp only [probReal_univ,smul_eq_mul];ring
  have all:∫v,F v ∂M=(1-η.real G/2)^N:=by
    dsimp only [F,M]
    rw [integral_fintype_prod_eq_pow,one,Fintype.card_fin]
  let E:=(fun z:Finset (Fin N)×(Fin N→ℝ×ℝ)=>chooseCopy z.1 z.2) ⁻¹' S
  have me:MeasurableSet E:=chooseCopy_meas ms
  have rep: (W.prod M) E=(Measure.pi (fun _:Fin N=>ν)) S:=(arbitrary_iid_switch_representation ν W).measure_preimage ms.nullMeasurableSet
  have point(v:Fin N→ℝ×ℝ): W ((fun x=>(x,v)) ⁻¹' E) ≤ENNReal.ofReal (F v):=by
    apply (ENNReal.toReal_le_toReal (measure_ne_top W _) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal (fpos v)]
    exact (H v).trans_eq (retention_product N G v).symm
  have bd:(W.prod M) E ≤ ENNReal.ofReal (∫v,F v ∂M):=by
    rw [Measure.prod_apply_symm me,ofReal_integral_eq_lintegral_ofReal FI (ae_of_all _ fpos)]
    exact lintegral_mono point
  rw [rep] at bd
  have realbd:=ENNReal.toReal_mono ENNReal.ofReal_ne_top bd
  rw [ENNReal.toReal_ofReal (integral_nonneg fpos),all] at realbd
  exact realbd
#print axioms average_sparse_mask
end KiwiLean.R033
