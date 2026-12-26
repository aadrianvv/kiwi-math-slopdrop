import Mathlib.Topology.Sequences
import Mathlib.Topology.Instances.Real.Lemmas
/-! Compact-uniform convergence only on actual, realizable observation
records. No artificial extension of a sliced-out low input record to
sizes that never occurred, and no continuity of finite-size densities. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open Set Filter
open scoped Topology
theorem uniform_on_realized_records {E:Type*}[PseudoMetricSpace E] {Ω:ℕ→Type*}
    (obs:∀n,Ω n→E)(val:∀n,Ω n→ℝ)(g:E→ℝ)(K:Set E)(hc:IsCompact K)(gc:ContinuousOn g K)
    (H:∀j:ℕ→ℕ, StrictMono j→∀w:((k:ℕ)→Ω (j k)),∀z∈K,
      Tendsto (fun k=>obs (j k) (w k)) atTop (𝓝 z)→
        Tendsto (fun k=>val (j k) (w k)) atTop (𝓝 (g z))) {ε:ℝ}(ep:0<ε):
    ∀ᶠ n in atTop,∀w:Ω n,obs n w∈K→|val n w-g (obs n w)|<ε:=by
  by_contra! h
  obtain ⟨j,hj,Hj⟩:=extraction_of_frequently_atTop h
  choose w hw he using Hj
  obtain ⟨z,zk,l,hl,Hl⟩:=hc.tendsto_subseq hw
  have Hx:Tendsto (fun k=>obs (j (l k)) (w (l k))) atTop (𝓝 z):=Hl
  have Hg:=(gc z zk).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ Hx
    (Eventually.of_forall fun k=>hw (l k)))
  have Hv:=H (j ∘ l) (hj.comp hl) (fun k=>w (l k)) z zk Hx
  have D:Tendsto (fun k=>|val (j (l k)) (w (l k))-g (obs (j (l k)) (w (l k)))|) atTop (𝓝 0):=by
    simpa only[Function.comp_apply,sub_self,abs_zero] using (Hv.sub Hg).abs
  rcases (D.eventually (gt_mem_nhds ep)).exists with ⟨k,hk⟩
  exact (not_lt_of_ge (he (l k))) hk
#print axioms uniform_on_realized_records
end KiwiLean.R007.BlockFourier.MacroBridge

