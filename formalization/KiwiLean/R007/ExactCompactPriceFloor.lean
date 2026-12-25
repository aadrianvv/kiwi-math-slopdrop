import KiwiLean.R007.ExactRealizableUniform
import Mathlib.Order.Filter.AtTopBot.Archimedean
/-! Lower rather than equivalent form of compact-uniform gluing.
Any cofinal sequence of REALIZED records in a compact set which
converges must retain a positive limiting lower price. The price
can depend on the limiting record; no convergence theorem for every
early mark, or even continuity of the finite prices, is needed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open Set Filter
open scoped Topology
theorem compact_realized_floor {E:Type*}[PseudoMetricSpace E]{Ω:ℕ→Type*}
    (obs:∀n,Ω n→E)(val:∀n,Ω n→ℝ)(K:Set E)(hc:IsCompact K)
    (test:∀j:ℕ→ℕ,Tendsto j atTop atTop→∀w:((k:ℕ)→Ω (j k)),∀z∈K,
      Tendsto (fun k=>obs (j k) (w k)) atTop (𝓝 z)→
        ∃c:ℝ,0<c ∧ ∀ᶠ k in atTop,c≤val (j k) (w k)):
    ∃c:ℝ,0<c ∧ ∀ᶠ n in atTop,∀w:Ω n,obs n w∈K→c≤val n w:=by
  by_contra! h
  let δ:=fun k:ℕ=>(1:ℝ)/((k:ℝ)+1)
  have dn(k):0<δ k:=by dsimp only[δ];positivity
  have pick(k:ℕ):∃n:ℕ,k≤n ∧ ∃w:Ω n,obs n w∈K ∧ val n w<δ k:=
    frequently_atTop.mp (h (δ k) (dn k)) k
  choose j jk w wk small using pick
  have jt:Tendsto j atTop atTop:=tendsto_atTop_mono jk tendsto_id
  obtain ⟨z,zk,l,la,conv⟩:=hc.tendsto_subseq wk
  obtain ⟨c,cp,H⟩:=test (j∘l) (jt.comp la.tendsto_atTop) (fun k=>w (l k)) z zk conv
  have dt:Tendsto δ atTop (𝓝 0):=tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop)
  have A:∀ᶠ k in atTop,δ (l k)<c:=(dt.comp la.tendsto_atTop).eventually (gt_mem_nhds cp)
  obtain ⟨k,hk,hk'⟩:=(H.and A).exists
  exact (not_lt_of_ge hk) ((small (l k)).trans hk')
#print axioms compact_realized_floor
end KiwiLean.R007.BlockFourier.MacroBridge
