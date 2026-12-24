import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Sequences
import Mathlib.Topology.MetricSpace.Isometry
/-! An elementary metric version of the joint-continuity mechanism for
separately continuous actions (Ellis). This avoids a hidden tameness or
extendability assumption for arbitrary parametrized quads: the orbit of
one *fixed* full state is continuous for the hit/miss topology simply
because its crossed set is closed. -/
noncomputable section
namespace KiwiLean.R404.BaireScaleRead
open Set Filter Topology
variable {P X : Type*} [TopologicalSpace P] [BaireSpace P] [MetricSpace X]
/-- If the moved configurations already converge along a subsequence,
separate continuity and Baire force their limit to be the original one.
Only multiplication along the given scale sequence is needed. -/
theorem identify (e:P) (a:P→X→X) (mul:P→P→P)
    (unit:∀ s,a e s=s) (act:∀ g h s,a (mul g h) s=a g (a h s))
    (point:∀ s,Continuous (fun g=>a g s)) (spatial:∀ g,Continuous (a g))
    (s:ℕ→X)(c:ℕ→P)(x y:X)(atx:Tendsto s atTop (𝓝 x))
    (aty:Tendsto (fun n=>a (c n) (s n)) atTop (𝓝 y))
    (translate:∀g,Tendsto (fun n=>mul g (c n)) atTop (𝓝 g)) : y=x := by
  by_contra ne
  let δ := dist x y / 2
  have pos : 0 < δ := half_pos (dist_pos.mpr (Ne.symm ne))
  let C := fun N:ℕ=> ⋂ k≥N,{g:P|dist (a g (s k)) (a g x)≤δ}
  have closed (N:ℕ) : IsClosed (C N) :=
    isClosed_iInter fun k=>isClosed_iInter fun _=>isClosed_le ((point _).dist (point _)) continuous_const
  have allC : ⋃ N,C N = univ := by
    apply eq_univ_of_forall
    intro g
    obtain ⟨N,hn⟩:=eventually_atTop.mp (Metric.tendsto_nhds.mp (((spatial g).tendsto x).comp atx) δ pos)
    exact mem_iUnion.mpr ⟨N,mem_iInter.mpr (fun k=> mem_iInter.mpr (fun hk=>(hn k hk).le))⟩
  let W := {g:P|δ < dist (a g x) (a g y)}
  have wopen:IsOpen W:=isOpen_lt continuous_const ((point _).dist (point _))
  have we:e∈W:=by
    change δ < dist (a e x) (a e y)
    rw [unit,unit]; exact half_lt_self (dist_pos.mpr (Ne.symm ne))
  obtain ⟨g,hg,big⟩:=(dense_iUnion_interior_of_closed closed allC).exists_mem_open wopen ⟨e,we⟩
  obtain ⟨N,hN⟩:=mem_iUnion.mp hg
  have ev:= (translate g).eventually (isOpen_interior.mem_nhds hN)
  have bd : ∀ᶠ n in atTop,dist (a g (a (c n) (s n))) (a (mul g (c n)) x)≤δ := by
    filter_upwards [ev,eventually_ge_atTop N] with n near hn
    have H := mem_iInter.mp (mem_iInter.mp (interior_subset near) n) hn
    rwa [←act]
  have estimate:dist (a g y) (a g x)≤δ:=le_of_tendsto
    ((((spatial g).tendsto _).comp aty).dist (((point x).tendsto _).comp (translate g))) bd
  change δ < dist (a g x) (a g y) at big
  rw [dist_comm (a g x) (a g y)] at big
  exact big.not_ge estimate

theorem at_unit [CompactSpace X] (e:P) (a:P→X→X) (mul:P→P→P)
    (unit:∀s,a e s=s) (act:∀g h s,a (mul g h) s=a g (a h s))
    (point:∀s,Continuous (fun g=>a g s)) (spatial:∀g,Continuous (a g))
    (s:ℕ→X)(c:ℕ→P)(x:X)(atx:Tendsto s atTop (𝓝 x))
    (translate:∀g,Tendsto (fun n=>mul g (c n)) atTop (𝓝 g)) :
    Tendsto (fun n=>a (c n) (s n)) atTop (𝓝 x) := by
  apply Filter.tendsto_of_subseq_tendsto
  intro ns sub
  obtain ⟨y,_,j,ij,near⟩:=isCompact_univ.tendsto_subseq (fun i=>mem_univ (a (c (ns i)) (s (ns i))))
  have fine:=sub.comp ij.tendsto_atTop
  have eq:=identify e a mul unit act point spatial (fun n=>s (ns (j n))) (fun n=>c (ns (j n))) x y
      (atx.comp fine) near (fun g=>(translate g).comp fine)
  exact ⟨j,eq ▸ near⟩
#print axioms at_unit
end KiwiLean.R404.BaireScaleRead
