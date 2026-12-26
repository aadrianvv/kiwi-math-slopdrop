import KiwiLean.R404.TileExhaust

/-! Simultaneous normal limits on the domain and on the
unit disk. The common filter is needed to pass the inverse identities. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.TileDomain
open KiwiLean.R404.Triangular Set Filter Metric SC.Grid
open scoped Topology Classical

namespace Mapping

variable {U : Set ℂ} {F : ℕ → ℂ → ℂ} {l : Filter ℕ}

def reversed (U : Set ℂ) (F : ℕ → ℂ → ℂ) (i : ℕ) := Function.invFunOn (F i) U

theorem Exhausts.fwd (h : Exhausts F U) (op : IsOpen U) : Regular F l U 1 := by
  intro z hz
  obtain ⟨r,rp,sub⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds hz)
  exact ⟨r,rp,sub,Eventually.of_forall fun i => ⟨(h.1 i).1.diff.mono sub,
    fun _ m => (mem_ball_zero_iff.mp ((h.1 i).1.into (sub m))).le⟩⟩

theorem Exhausts.back (h : Exhausts F U) (op : IsOpen U) (bd : Bornology.IsBounded U)
    (tail : l ≤ atTop) : ∃ M, Regular (reversed U F) l (ball 0 1) M := by
  obtain ⟨M,cap⟩ := bd.exists_norm_le
  refine ⟨M,?_⟩
  intro z hz
  obtain ⟨s,a,b⟩ := exists_between (mem_ball.mp hz)
  obtain ⟨r,rp,sub⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds (mem_ball.mpr a))
  refine ⟨r,rp,sub.trans (ball_subset_ball b.le),?_⟩
  filter_upwards [(h.2 s b).filter_mono tail] with i hi
  refine ⟨((h.1 i).1.inverse op).mono (sub.trans hi),?_⟩
  intro w hw
  obtain ⟨x,hx,rfl⟩ := hi (sub hw)
  exact cap _ (Function.invFunOn_apply_mem hx)

theorem Exhausts.inside (h : Exhausts F U) (tail : l ≤ atTop)
    {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) :
    ∀ᶠ i in l, reversed U F i z ∈ U ∧ F i (reversed U F i z) = z := by
  obtain ⟨s,a,b⟩ := exists_between (mem_ball.mp hz)
  filter_upwards [(h.2 s b).filter_mono tail] with i hi
  obtain ⟨x,hx,rfl⟩ := hi (mem_ball.mpr a)
  exact ⟨Function.invFunOn_apply_mem hx,Function.invFunOn_apply_eq hx⟩

theorem Exhausts.pair (h : Exhausts F U) (op : IsOpen U) (bd : Bornology.IsBounded U) :
    ∃ (l : Filter ℕ) (f g : ℂ → ℂ), l.NeBot ∧ l ≤ atTop ∧
      TendstoLocallyUniformlyOn F f l U ∧ DifferentiableOn ℂ f U ∧
      TendstoLocallyUniformlyOn (reversed U F) g l (ball 0 1) ∧ DifferentiableOn ℂ g (ball 0 1) := by
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have tail : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨M,r⟩ := h.back op bd tail
  obtain ⟨f,tf,df⟩ := Regular.normal (u := u) (h.fwd op)
  obtain ⟨g,tg,dg⟩ := r.normal (u := u)
  exact ⟨u,f,g,inferInstance,tail,tf,df,tg,dg⟩

#print axioms Exhausts.pair

end Mapping

end KiwiLean.R398.Arm.Transform.Stop.Peel.TileDomain
