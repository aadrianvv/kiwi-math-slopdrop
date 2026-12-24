import KiwiLean.R007.RawBorelDecoder
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.Analysis.Normed.Operator.LinearIsometry
/-! One fixed deterministic Borel decoder works for *every* realization
and every window in which the same approximants are readable. The
subsequence is not chosen under a survival-conditioned or horizon-specific law. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter
open scoped ENNReal Topology

def universalRawDecoder {X:Type*} (d:ℕ→X→ℝ) (x:X):ℝ:=limUnder atTop (fun n=>d n x)

theorem universal_raw_decoder_meas {X:Type*} [MeasurableSpace X] {d:ℕ→X→ℝ}
    (m:∀n,Measurable (d n)):Measurable (universalRawDecoder d):=
  (StronglyMeasurable.limUnder (fun n=>(m n).stronglyMeasurable)).measurable

theorem universal_raw_decoder_ae {X E Ω:Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P:Measure Ω} (J:E →ₗᵢ[ℝ] Lp ℝ 2 P) (r:Ω→X) (d:ℕ→X→ℝ)
    (u:E) (v:ℕ→E) (sum:Summable (fun n=>‖v n-u‖))
    (seen:∀n,∀ᵐw ∂P,d n (r w)=J (v n) w):∀ᵐw ∂P,universalRawDecoder d (r w)=J u w := by
  let z:=fun n=>J (v n-u)
  have ss:Summable fun n=>‖z n‖:=by simpa only [z,J.norm_map] using sum
  have fin:(∑'n,eLpNorm (z n) 2 P)≠⊤:=by
    simpa only [←Lp.enorm_def] using (tsum_enorm_ne_top_iff_summable_norm.2 ss)
  have a:=summable_norm_of_tsum_eLpNorm_ne_top (by norm_num : (1:ℝ≥0∞)≤2) fin
  have each(n:ℕ):∀ᵐw ∂P,z n w=d n (r w)-J u w:=by
    dsimp only [z];rw [map_sub]
    filter_upwards [Lp.coeFn_sub (J (v n)) (J u),seen n] with w eq same
    exact eq.trans (congrArg (fun x:ℝ=>x-J u w) same.symm)
  filter_upwards [a,ae_all_iff.mpr each] with w summ eq
  have norm:Tendsto (fun n=>‖d n (r w)-J u w‖) atTop (𝓝 0):=
    summ.tendsto_atTop_zero.congr (fun n=>congrArg Norm.norm (eq n))
  have small:Tendsto (fun n=>d n (r w)-J u w) atTop (𝓝 0):=tendsto_zero_iff_norm_tendsto_zero.2 norm
  have hit:Tendsto (fun n=>d n (r w)) atTop (𝓝 (J u w)):=by
    simpa only [sub_add_cancel,zero_add] using small.add_const (J u w)
  exact hit.limUnder_eq
#print axioms universal_raw_decoder_ae
end KiwiLean.R007.Gaussian
