import KiwiLean.R404.Dec23InvertedQuadGuard
import KiwiLean.R404.Dec23FineGraphLaw
/-! One physical color controls the other uniformly across *different*
sufficiently fine meshes. No percolation probability, parameter, or
continuum crossing regularity enters this geometric statement. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane
open Set Filter Real Metric GPSQuad GPSHereditary SquareDuality
open scoped ENNReal Topology
def bicolour (R:ℝ)(rp:0<R)(w:Config):State×State:=(encode R rp w,encode R rp (KiwiLean.R398.flipColors w))
def physicalPairs (R:ℝ):Set (State×State):=if rp:0<R then Set.range (bicolour R rp) else ∅

theorem flip_involution (w:Config):KiwiLean.R398.flipColors (KiwiLean.R398.flipColors w)=w:=by
  funext i;exact Bool.not_not _

theorem bicolour_uniform:asymptotic_uniform physicalPairs:=by
  classical
  intro δ dp
  have op:IsOpen {p:State×State|dist p.1 p.2<δ}:=isOpen_lt continuous_dist continuous_const
  obtain ⟨G,guards⟩:=finite_guard_pairs testFamily_dense op (fun x=>by change dist x x<δ;simpa only [dist_self] using dp)
  have prices (g:G):∃a>0,∃n:ℕ,∀R:ℝ,(n:ℝ)≤R→∀S:ℝ,(n:ℝ)≤S→∀(rp:0<R)(sp:0<S)(w v:Config),
      g.val.val.2∈(encode R rp w).crossed→ g.val.val.1∉(encode S sp v).crossed→
      a≤dist (encode R rp (KiwiLean.R398.flipColors w)) (encode S sp (KiwiLean.R398.flipColors v)):=inverted_guard g.val.prop.2.2
  choose a ap n cost using prices
  have near:∀ᶠ r in 𝓝[>] (0:ℝ),∀g:G,r<a g:=eventually_all.mpr (fun g=>(eventually_lt_nhds (ap g)).filter_mono nhdsWithin_le_nhds)
  have almostPos:∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),0<r:=self_mem_nhdsWithin
  obtain ⟨r,rp,rs⟩:=(almostPos.and near).exists
  let N:=max 1 (Finset.univ.sup n)
  have N1:1≤N:=le_max_left _ _
  have bound (g:G):n g≤N:=(Finset.le_sup (f:=n) (Finset.mem_univ g)).trans (le_max_right _ _)
  refine ⟨r,rp,N,?_⟩
  intro R nr S ns X hx Y hy close
  have nreal:(1:ℝ)≤N:=by exact_mod_cast N1
  have pr:0<R:=zero_lt_one.trans_le (nreal.trans nr)
  have ps:0<S:=zero_lt_one.trans_le (nreal.trans ns)
  rw [physicalPairs,dite_eq_left pr] at hx
  rw [physicalPairs,dite_eq_left ps] at hy
  obtain ⟨w,rfl⟩:=hx
  obtain ⟨v,rfl⟩:=hy
  by_contra far
  obtain ⟨g,gg,bad⟩:=guards (bicolour R pr w).2 (bicolour S ps v).2 far
  let k:G:=⟨g,gg⟩
  have cR:(n k:ℝ)≤R:=(show (n k:ℝ)≤N by exact_mod_cast bound k).trans nr
  have cS:(n k:ℝ)≤S:=(show (n k:ℝ)≤N by exact_mod_cast bound k).trans ns
  rcases bad with ⟨yes,no⟩|⟨yes,no⟩
  · have H:=cost k R cR S cS pr ps (KiwiLean.R398.flipColors w) (KiwiLean.R398.flipColors v) yes no
    rw [flip_involution,flip_involution] at H
    exact (close.trans (rs k)).not_ge H
  · have H:=cost k S cS R cR ps pr (KiwiLean.R398.flipColors v) (KiwiLean.R398.flipColors w) yes no
    rw [flip_involution,flip_involution,dist_comm] at H
    exact (close.trans (rs k)).not_ge H

#print axioms bicolour_uniform
end KiwiLean.R404.Triangular.GPSPlane