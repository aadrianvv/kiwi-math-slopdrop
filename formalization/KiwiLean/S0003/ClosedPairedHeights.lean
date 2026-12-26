import KiwiLean.S0003.ClosedEpigraphMinimizer
import Mathlib.Topology.Sequences
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic
/-! Closure preserves simultaneous two-output energy budgets. Only the two
scalar heights are compactified; there is no compactness assumption on the
physical vectors. The resulting equality applies even to killed domains,
which need not contain the constant function. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Topology
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def PairedHeights (G:Set (V×ℝ)):Prop:=
  ∀z∈G,∀w∈G,∃s t:ℝ,(z.1+w.1,s)∈G ∧ (z.1-w.1,t)∈G ∧ s+t≤2*(z.2+w.2)

omit [NormedSpace ℝ V] in
theorem paired_heights_closure {G:Set (V×ℝ)} (nn:∀z∈G,0≤z.2) (pair:PairedHeights G):
    PairedHeights (closure G):=by
  rintro z hz w hw
  obtain ⟨f,mf,lf⟩:=mem_closure_iff_seq_limit.mp hz
  obtain ⟨g,mg,lg⟩:=mem_closure_iff_seq_limit.mp hw
  choose p q mp mq bud using fun n=>pair (f n) (mf n) (g n) (mg n)
  have bd:Tendsto (fun n=>2*((f n).2+(g n).2)) atTop (𝓝 (2*(z.2+w.2))):=
    tendsto_const_nhds.mul (((continuous_snd.tendsto z).comp lf).add ((continuous_snd.tendsto w).comp lg))
  obtain ⟨K,hK⟩:=bd.bddAbove_range
  have bounded (n:ℕ):(p n,q n)∈Icc (0:ℝ) K ×ˢ Icc (0:ℝ) K:=by
    have ps:0≤p n:=nn _ (mp n)
    have qs:0≤q n:=nn _ (mq n)
    have h:2*((f n).2+(g n).2)≤K:=hK (mem_range_self n)
    exact ⟨⟨ps,by linarith [bud n]⟩,⟨qs,by linarith [bud n]⟩⟩
  obtain ⟨v,_hv,φ,inc,lφ⟩:=
    (isCompact_Icc.prod isCompact_Icc).tendsto_subseq bounded
  have hidx:=inc.tendsto_atTop
  have pφ:Tendsto (p ∘ φ) atTop (𝓝 v.1):=((continuous_fst.tendsto v).comp lφ)
  have qφ:Tendsto (q ∘ φ) atTop (𝓝 v.2):=((continuous_snd.tendsto v).comp lφ)
  refine ⟨v.1,v.2,?_,?_,?_⟩
  · exact mem_closure_of_tendsto (((((continuous_fst.tendsto z).comp lf).add ((continuous_fst.tendsto w).comp lg)).comp hidx).prodMk_nhds pφ)
      (Eventually.of_forall fun n=>mp (φ n))
  · exact mem_closure_of_tendsto (((((continuous_fst.tendsto z).comp lf).sub ((continuous_fst.tendsto w).comp lg)).comp hidx).prodMk_nhds qφ)
      (Eventually.of_forall fun n=>mq (φ n))
  · exact le_of_tendsto_of_tendsto' (pφ.add qφ) (bd.comp hidx) (fun n=>bud (φ n))

theorem closed_paired_energy_eq {G:Set (V×ℝ)} (nn:∀z∈G,0≤z.2) (pair:PairedHeights G)
    (half:MapsTo (fun z:V×ℝ=>((1/2:ℝ) • z.1,z.2/4)) G G)
    (u v:V) (hu:(energyFiber (closure G) u).Nonempty) (hv:(energyFiber (closure G) v).Nonempty):
    closedEnergy (closure G) (u+v)+closedEnergy (closure G) (u-v)=
    2*(closedEnergy (closure G) u+closedEnergy (closure G) v):=by
  let Q:=closedEnergy (closure G)
  have nn':∀z∈closure G,0≤z.2:=
    fun _ hz=>closure_minimal (s:=G) (t:={z:V×ℝ|0≤z.2}) nn
      (isClosed_le continuous_const continuous_snd) hz
  have bottom (x:V) (hx:(energyFiber (closure G) x).Nonempty):(x,Q x)∈closure G:=
    closedEnergy_mem _ isClosed_closure (fun _ _ h=>nn' _ h) x hx
  have below (x:V) (t:ℝ) (ht:(x,t)∈closure G):Q x≤t:=
    csInf_le (show BddBelow (energyFiber (closure G) x) from ⟨0,fun _ h=>nn' _ h⟩) ht
  have pc:=paired_heights_closure nn pair
  obtain ⟨s,t,sp,tm,st⟩:=pc _ (bottom u hu) _ (bottom v hv)
  change s+t≤2*(Q u+Q v) at st
  have hp:(energyFiber (closure G) (u+v)).Nonempty:=⟨s,sp⟩
  have hm:(energyFiber (closure G) (u-v)).Nonempty:=⟨t,tm⟩
  refine le_antisymm (le_trans (add_le_add (below _ _ sp) (below _ _ tm)) st) ?_
  obtain ⟨a,b,ap,bm,ab⟩:=pc _ (bottom _ hp) _ (bottom _ hm)
  have hh:=half.closure (by fun_prop)
  have au:=hh ap
  have bv:=hh bm
  change ((1/2:ℝ) • ((u+v)+(u-v)),a/4)∈closure G at au
  change ((1/2:ℝ) • ((u+v)-(u-v)),b/4)∈closure G at bv
  rw [show (1/2:ℝ) • ((u+v)+(u-v))=u by module] at au
  rw [show (1/2:ℝ) • ((u+v)-(u-v))=v by module] at bv
  change a+b≤2*(Q (u+v)+Q (u-v)) at ab
  change 2*(Q u+Q v)≤Q (u+v)+Q (u-v)
  linarith [below _ _ au,below _ _ bv]

#print axioms paired_heights_closure
#print axioms closed_paired_energy_eq
end KiwiLean.S0003

