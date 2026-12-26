import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Data.Finset.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! Joint arbitrary hit/miss patterns when no event in one family can
occur with an event in the other. The laws need not be independent;
indeed the conclusion accounts for their strongest negative dependence. -/
namespace KiwiLean.R404.MixedPanels
open MeasureTheory Set Filter
open scoped Topology Classical
noncomputable section

def atom {Ω ι:Type*}(E:ι→ℕ→Set Ω)(Y N:Finset ι)(n:ℕ):Set Ω:=
  {w|(∀ i∈Y,w∈E i n) ∧ ∀ i∈N,w∉E i n}

theorem atom_measurable {Ω ι:Type*} [MeasurableSpace Ω]
    {E:ι→ℕ→Set Ω}(hm:∀i n,MeasurableSet (E i n))(Y N:Finset ι)(n:ℕ):
    MeasurableSet (atom E Y N n):=by
  classical
  have eq:atom E Y N n=(⋂ i:Y,E i.val n)∩(⋂i:N,(E i.val n)ᶜ):=by
    ext w
    simp [atom]
  rw [eq]
  exact (MeasurableSet.iInter (fun i:Y=>hm i.val n)).inter
    (MeasurableSet.iInter (fun i:N=>(hm i.val n).compl))

theorem incompatible_atoms {Ω ι ξ:Type*} [MeasurableSpace Ω]
    (μ:Measure Ω)[IsProbabilityMeasure μ](A:ι→ℕ→Set Ω)(B:ξ→ℕ→Set Ω)
    (mb:∀j n,MeasurableSet (B j n))
    (exclusive:∀ᶠ n in atTop,∀i j,Disjoint (A i n) (B j n))
    (pa:∀Y N,∃x:ℝ,Tendsto (fun n=>μ.real (atom A Y N n)) atTop (𝓝 x))
    (pb:∀Y N,∃x:ℝ,Tendsto (fun n=>μ.real (atom B Y N n)) atTop (𝓝 x))
    (Y N:Finset ι)(Z M:Finset ξ) :
    ∃x:ℝ,Tendsto (fun n=>μ.real (atom A Y N n ∩ atom B Z M n)) atTop (𝓝 x):=by
  classical
  rcases Y.eq_empty_or_nonempty with rfl|⟨i,hi⟩
  · rcases Z.eq_empty_or_nonempty with rfl|⟨j,hj⟩
    · obtain ⟨x,hx⟩:=pa ∅ N
      obtain ⟨y,hy⟩:=pb ∅ M
      refine ⟨x+y-1,((hx.add hy).sub_const 1).congr' ?_⟩
      filter_upwards [exclusive] with n ex
      have u:atom A ∅ N n ∪ atom B ∅ M n=univ:=by
        apply eq_univ_of_forall
        intro w
        by_cases f:∀i∈N,w∉A i n
        · exact Or.inl ⟨by simp,f⟩
        push Not at f
        obtain ⟨i,_,ai⟩:=f
        exact Or.inr ⟨by simp,fun j _ bj=>(Set.disjoint_left.mp (ex i j)) ai bj⟩
      have sum:=measureReal_union_add_inter (μ:=μ) (s:=atom A ∅ N n) (atom_measurable mb ∅ M n)
      rw [u,probReal_univ] at sum
      change μ.real (atom A ∅ N n)+μ.real (atom B ∅ M n)-1=_
      linarith
    obtain ⟨x,lim⟩:=pb Z M
    refine ⟨x,lim.congr' ?_⟩
    filter_upwards [exclusive] with n ex
    apply congrArg μ.real
    apply Set.Subset.antisymm _ inter_subset_right
    intro w bw
    exact ⟨⟨by simp,fun i _ aw=>(Set.disjoint_left.mp (ex i j)) aw (bw.1 j hj)⟩,bw⟩
  rcases Z.eq_empty_or_nonempty with rfl|⟨j,hj⟩
  · obtain ⟨x,lim⟩:=pa Y N
    refine ⟨x,lim.congr' ?_⟩
    filter_upwards [exclusive] with n ex
    apply congrArg μ.real
    apply Set.Subset.antisymm _ inter_subset_left
    intro w aw
    exact ⟨aw,⟨by simp,fun j _ bw=>(Set.disjoint_left.mp (ex i j)) (aw.1 i hi) bw⟩⟩
  refine ⟨0,tendsto_const_nhds.congr' ?_⟩
  filter_upwards [exclusive] with n ex
  have eq:atom A Y N n ∩ atom B Z M n=∅:=by
    apply eq_empty_iff_forall_notMem.mpr
    intro w bad
    exact (Set.disjoint_left.mp (ex i j)) (bad.1.1 i hi) (bad.2.1 j hj)
  rw [eq,measureReal_empty]

#print axioms incompatible_atoms
end
end KiwiLean.R404.MixedPanels
