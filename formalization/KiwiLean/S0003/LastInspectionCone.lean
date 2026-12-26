import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Prod
/-! The exact time-ordered Fubini change (outer horizon t, last inspection
s) ↦ (s,t−s). We integrate nonnegative probes so no assumed integrability
of a stochastic resolvent, or of its future conditional kernels, is needed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set MeasureTheory
open scoped ENNReal
theorem last_inspection_quadrant (F:ℝ×ℝ→ℝ≥0∞) (fm:Measurable F) :
    (∫⁻t in Ioi (0:ℝ),∫⁻s in Ioo (0:ℝ) t,F (s,t-s))=
      ∫⁻s in Ioi (0:ℝ),∫⁻h in Ioi (0:ℝ),F (s,h) := by
  classical
  let Q:=Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)
  let K:=Q.indicator F
  have qm:MeasurableSet Q:=measurableSet_Ioi.prod measurableSet_Ioi
  have km:Measurable K:=fm.indicator qm
  have hm:Measurable (fun z:ℝ×ℝ=>K (z.2,z.1-z.2)):=
    km.comp (measurable_snd.prodMk (measurable_fst.sub measurable_snd))
  have fiber (t:ℝ):
      (∫⁻s,K (s,t-s))=(Ioi (0:ℝ)).indicator (fun z=>∫⁻s in Ioo (0:ℝ) z,F (s,z-s)) t := by
    by_cases tp:t∈Ioi (0:ℝ)
    · rw [indicator_of_mem tp,←lintegral_indicator measurableSet_Ioo]
      apply lintegral_congr
      intro s
      by_cases good:s∈Ioo (0:ℝ) t
      · exact (indicator_of_mem (show (s,t-s)∈Q from ⟨good.1,sub_pos.mpr good.2⟩) _).trans
          (indicator_of_mem good (fun u:ℝ=>F (u,t-u))).symm
      · have out:(s,t-s)∉Q:=fun h=>good ⟨h.1,sub_pos.mp h.2⟩
        exact (indicator_of_notMem out _).trans (indicator_of_notMem good (fun u:ℝ=>F (u,t-u))).symm
    · rw [indicator_of_notMem tp]
      have zz:(fun s=>K (s,t-s))=(fun _:ℝ=>(0:ℝ≥0∞)):=by
        funext s
        have out:(s,t-s)∉Q:=fun h=>tp (lt_trans (show 0<s from h.1) (sub_pos.mp (show 0<t-s from h.2)))
        exact indicator_of_notMem out F
      rw [zz,lintegral_zero]
  have sep (s:ℝ): (∫⁻h,K (s,h))=
      (Ioi (0:ℝ)).indicator (fun s=>∫⁻h in Ioi (0:ℝ),F (s,h)) s := by
    by_cases sp:s∈Ioi (0:ℝ)
    · rw [indicator_of_mem sp,←lintegral_indicator measurableSet_Ioi]
      apply lintegral_congr
      intro h
      by_cases hp:h∈Ioi (0:ℝ)
      · exact (indicator_of_mem (show (s,h)∈Q from ⟨sp,hp⟩) _).trans (indicator_of_mem hp (fun v:ℝ=>F (s,v))).symm
      · exact (indicator_of_notMem (show (s,h)∉Q from fun p=>hp p.2) _).trans (indicator_of_notMem hp (fun v:ℝ=>F (s,v))).symm
    · rw [indicator_of_notMem sp]
      have zz:(fun h=>K (s,h))=(fun _:ℝ=>(0:ℝ≥0∞)):=by
        funext h
        exact indicator_of_notMem (show (s,h)∉Q from fun p=>sp p.1) _
      rw [zz,lintegral_zero]
  calc
    _ = ∫⁻t,∫⁻s,K (s,t-s) := by
      rw [←lintegral_indicator measurableSet_Ioi]
      exact lintegral_congr fun t=>(fiber t).symm
    _ = ∫⁻s,∫⁻t,K (s,t-s) := lintegral_lintegral_swap (μ:=volume) (ν:=volume) hm.aemeasurable
    _ = ∫⁻s,∫⁻h,K (s,h) := lintegral_congr fun s=>lintegral_sub_right_eq_self (fun h=>K (s,h)) s
    _ = _ := by
      rw [←lintegral_indicator measurableSet_Ioi]
      exact lintegral_congr sep

#print axioms last_inspection_quadrant
end KiwiLean.S0003

