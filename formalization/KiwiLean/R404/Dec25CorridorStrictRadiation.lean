import KiwiLean.R404.Dec25CorridorAnnularContinuity
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-! Fixed-site and closed-hex annuli can differ at the last layer.
Comparing two annuli therefore gives inequalities only with STRICT
slack in both radii. Such inequalities suffice for simultaneous
two-radius regularity, without assuming monotonicity on the horizontal
or vertical lines or any right continuity of microscopic probabilities. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
open Filter Set
open scoped Topology Classical

private def lowerSet (F:ℝ→ℝ→ℝ)(r i:ℝ):Set ℝ:=
  insert 0 {t|∃s j, r < s ∧ 0 < j ∧ j < i ∧ 2*j < s ∧ t=F s j}

private def env (F:ℝ→ℝ→ℝ)(r i:ℝ):ℝ:=sSup (lowerSet F r i)

private theorem lowerBdd {F:ℝ→ℝ→ℝ}
    (bounds:∀r i,0 < i→2*i < r→0≤F r i ∧ F r i≤1)(r i:ℝ):BddAbove (lowerSet F r i):=by
  refine ⟨1,?_⟩
  rintro a (rfl|⟨u,k,_,p,_,g,rfl⟩)
  · exact zero_le_one
  exact (bounds u k p g).2

private theorem env_mono {F:ℝ→ℝ→ℝ}
    (bounds:∀r i,0 < i→2*i < r→0≤F r i ∧ F r i≤1)
    {r i s j:ℝ}(sr:s≤r)(ij:i≤j):env F r i≤env F s j:=by
  apply csSup_le (insert_nonempty ..)
  rintro a (rfl|⟨u,k,ru,kp,ki,gu,rfl⟩)
  · exact le_csSup (lowerBdd bounds _ _) (mem_insert ..)
  exact le_csSup (lowerBdd bounds _ _) (Or.inr ⟨u,k,sr.trans_lt ru,kp,ki.trans_le ij,gu,rfl⟩)

private theorem env_below {F:ℝ→ℝ→ℝ}
    (bounds:∀r i,0 < i→2*i < r→0≤F r i ∧ F r i≤1)
    (nest:∀r i s j,0 < i→2*j < s→s < r→i < j→F r i≤F s j)
    {r i:ℝ}(p:0 < i)(g:2*i < r):env F r i≤F r i:=by
  apply csSup_le (insert_nonempty ..)
  rintro a (rfl|⟨u,k,ru,kp,ki,_,rfl⟩)
  · exact (bounds r i p g).1
  exact nest u k r i kp g ru ki

private theorem env_above {F:ℝ→ℝ→ℝ}(bounds:∀r i,0 < i→2*i < r→0≤F r i ∧ F r i≤1)
    {r i s j:ℝ}(p:0 < i)(g:2*i < r)(sr:s < r)(ij:i < j): F r i≤env F s j:=
  le_csSup (lowerBdd bounds _ _) (Or.inr ⟨r,i,sr,p,ij,g,rfl⟩)

attribute [local irreducible] env

set_option maxHeartbeats 600000 in
private theorem strip_continuous {F:ℝ→ℝ→ℝ}
    (bounds:∀r i,0 < i→2*i < r→0≤F r i ∧ F r i≤1)
    (nest:∀r i s j,0 < i→2*j < s→s < r→i < j→F r i≤F s j)
    {r i:ℝ}(p:0 < i)(g:2*i < r)(c:ContinuousAt (fun z:ℝ×ℝ=>env F z.1 z.2) (r,i)):
    ContinuousAt (fun z:ℝ×ℝ=>F z.1 z.2) (r,i):=by
  have move:Tendsto (fun d:ℝ=> env F (r-d) (i+d)) (𝓝 0) (𝓝 (env F r i)):=by
    have arg:Tendsto (fun d:ℝ=>(r-d,i+d)) (𝓝 0) (𝓝 (r,i)):=by
      simpa only [sub_zero,add_zero] using (by fun_prop : ContinuousAt (fun d:ℝ=>(r-d,i+d)) 0).tendsto
    exact Filter.Tendsto.comp (f:=fun d:ℝ=>(r-d,i+d)) (g:=fun z:ℝ×ℝ=>env F z.1 z.2) c arg
  have eq:F r i=env F r i:=by
    apply le_antisymm _ (env_below bounds nest p g)
    have mv : Tendsto (fun d:ℝ=>env F (r-d) (i+d)) (𝓝[>] 0) (𝓝 (env F r i)) := move.mono_left nhdsWithin_le_nhds
    apply le_of_tendsto_of_tendsto (show Tendsto (fun _:ℝ=>F r i) (𝓝[>] 0) (𝓝 (F r i)) from tendsto_const_nhds) mv
    filter_upwards [self_mem_nhdsWithin] with d (hd:0 < d)
    exact env_above bounds p g (sub_lt_self _ hd) (lt_add_of_pos_right _ hd)
  have f:ContinuousAt (fun z:ℝ×ℝ=>z.1) (r,i):=continuous_fst.continuousAt
  have h:ContinuousAt (fun z:ℝ×ℝ=>z.2) (r,i):=continuous_snd.continuousAt
  have wk:∀ᶠ z:ℝ×ℝ in 𝓝 (r,i),0 < z.2 ∧ 2*z.2 < z.1:=(h.eventually_const_lt p).and
    ((continuousAt_const.mul h).eventually_lt f g)
  change Tendsto _ _ (𝓝 (F r i))
  rw [eq,tendsto_order]
  constructor
  · intro l hl
    filter_upwards [c.eventually_const_lt hl,wk] with z low good
    exact low.trans_le (env_below bounds nest good.1 good.2)
  intro l hl
  have positive:∀ᶠ d:ℝ in 𝓝[>] 0,0 < d:=self_mem_nhdsWithin
  have sm:∀ᶠ d:ℝ in 𝓝[>] 0,env F (r-d) (i+d) < l:=(move.eventually_lt_const hl).filter_mono nhdsWithin_le_nhds
  obtain ⟨d,hd,small⟩:=(positive.and sm).exists
  filter_upwards [wk,f.eventually_const_lt (sub_lt_self _ hd),h.eventually_lt_const (lt_add_of_pos_right _ hd)] with z good lo hi
  exact (env_above bounds good.1 good.2 lo hi).trans_lt small

theorem regular_strict_annuli {I:Type*}[Countable I](F:I→ℝ→ℝ→ℝ)
    (bounds:∀a r i,0 < i→2*i < r→0≤F a r i ∧ F a r i≤1)
    (nest:∀a r i s j,0 < i→2*j < s→s < r→i < j→F a r i≤F a s j):
    ∃ B:Set ℝ,B.Countable ∧ ∀ρ∉B,∃ E:Set ℝ,E.Countable ∧
      ∀η∉E,0 < η→2*η < ρ→∀a,ContinuousAt (fun p:ℝ×ℝ=>F a p.1 p.2) (ρ,η):=by
  obtain ⟨B,hB,good⟩:=regular_radii (fun a=>env (F a)) (fun a _ _ _ ab=>env_mono (bounds a) ab le_rfl)
    (fun a _ _ _ ab=>env_mono (bounds a) le_rfl ab)
  refine ⟨B,hB,fun ρ rr=>?_⟩
  obtain ⟨E,hE,ok⟩:=good ρ rr
  exact ⟨E,hE,fun η ei ip wide a=>strip_continuous (bounds a) (nest a) ip wide (ok η ei a)⟩

#print axioms regular_strict_annuli
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
end



