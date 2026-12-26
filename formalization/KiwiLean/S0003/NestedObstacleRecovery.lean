import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Tactic
/-! Preservation of the exact limiting height from collar-localized
smooth approximants. First fix the multiplicative energy error η, then
remove it after the L² error has vanished. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter
open scoped Topology
variable {H:Type*} [NormedAddCommGroup H]

theorem nested_epigraph_recovery {G B:Set (H×ℝ)} {u:H} {s:ℝ} (mem:(u,s)∈closure G)
    (test:∀η:ℝ,0<η→∃C:ℝ,∀z∈G,∃v:H,
      ‖v-u‖≤‖z.1-u‖ ∧ (v,(1+η)*z.2+C*‖z.1-u‖^2)∈B):
    (u,s)∈closure B := by
  obtain ⟨z,hz,lim⟩:=mem_closure_iff_seq_limit.mp mem
  have zl:Tendsto (fun n=>(z n).1) atTop (𝓝 u):=(continuous_fst.tendsto (u,s)).comp lim
  have sl:Tendsto (fun n=>(z n).2) atTop (𝓝 s):=(continuous_snd.tendsto (u,s)).comp lim
  have zd:=tendsto_iff_norm_sub_tendsto_zero.mp zl
  have lift (η:ℝ) (ep:0<η):(u,(1+η)*s)∈closure B:=by
    obtain ⟨C,one⟩:=test η ep
    choose v cost yes using (fun n=>one (z n) (hz n))
    have vl:Tendsto v atTop (𝓝 u):=tendsto_iff_norm_sub_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds zd (fun i=>norm_nonneg _) cost)
    have tl:Tendsto (fun n=>(1+η)*(z n).2+C*‖(z n).1-u‖^2) atTop (𝓝 ((1+η)*s)):=by
      simpa only [zero_pow (by decide : 2≠0),mul_zero,add_zero] using
        (sl.const_mul (1+η)).add ((zd.pow 2).const_mul C)
    exact mem_closure_iff_seq_limit.mpr ⟨_,yes,vl.prodMk_nhds tl⟩
  let δ:ℕ→ℝ:=fun n=>1/((n:ℝ)+1)
  have dp(n:ℕ):0<δ n:=by dsimp only [δ];positivity
  have d0:Tendsto δ atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have ts:Tendsto (fun n=>(1+δ n)*s) atTop (𝓝 s):=by
    simpa only [add_zero,one_mul] using ((tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop)).add d0).mul_const s
  exact isClosed_closure.mem_of_tendsto (tendsto_const_nhds.prodMk_nhds ts)
    (Eventually.of_forall (fun n=>lift (δ n) (dp n)))

#print axioms nested_epigraph_recovery
end KiwiLean.S0003
