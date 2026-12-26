import KiwiLean.R405.FibreInertiaTransfer
/-! # On at most two critical values the genuine sphere fibres are totally ramified
The raw unweighted Hurwitz identity forces either at least three branch
values, or exactly two single fibres of full degree. This gives goodness
of the original least-common-multiple inertia without a Galois closure. -/
namespace KiwiLean.R405
open Set
noncomputable section
variable {X:Type*} {h:X→X}

def inertiaWeight (H:SphereBranchData h):X→ℕ:=fibreLcmWeight H (fun _=>1)
theorem finite_inertia_marks (H:SphereBranchData h) : (marks (inertiaWeight H)).Finite :=by
  apply fibre_push_finite
  have K:marks (fun _:X=>(1:ℕ))=∅:=by ext x;simp [marks]
  rw [K];exact finite_empty

theorem degree_dvd_inertia (H:SphereBranchData h) (x:X) : H.e x∣inertiaWeight H (h x):=by
  simpa only [inertiaWeight,mul_one] using fibre_weight_dvd H (fun _=>1) x

theorem inertia_critical_fibre_account (H:SphereBranchData h) (T:Finset X)
    (all:marks (inertiaWeight H)⊆(T:Set X)) :
    (∑w∈T,((H.degree:ℝ)-(H.fiber w).card))=2*H.degree-2 := by
  classical
  let S:=T.biUnion H.fiber
  have pair:(T:Set X).PairwiseDisjoint H.fiber:=by
    intro w _ u _ ne
    apply Finset.disjoint_left.mpr
    intro x h1 h2
    exact ne (((H.mem_fiber _ _).mp h1).symm.trans ((H.mem_fiber _ _).mp h2))
  have off (x:X) (hx:x∉S) : H.e x=1 :=by
    have hu:h x∉T:=fun hy=>hx (Finset.mem_biUnion.mpr ⟨h x,hy,(H.mem_fiber _ _).mpr rfl⟩)
    have h1:inertiaWeight H (h x)=1:=by by_contra ng;exact hu (all ng)
    exact Nat.dvd_one.mp (h1 ▸ degree_dvd_inertia H x)
  let A:=S∪H.critical
  have l:S⊆A:=Finset.subset_union_left
  have r:H.critical⊆A:=Finset.subset_union_right
  have ls:(∑x∈S,((H.e x:ℝ)-1))=(∑x∈A,((H.e x:ℝ)-1)):=
    Finset.sum_subset l fun x _ hx=>by simp [off x hx]
  have rs:(∑x∈H.critical,((H.e x:ℝ)-1))=(∑x∈A,((H.e x:ℝ)-1)):=
    Finset.sum_subset r fun x _ hx=>by simp [H.unramified x hx]
  rw [←H.hurwitz,rs,←ls]
  change _=∑x∈T.biUnion H.fiber,((H.e x:ℝ)-1)
  rw [Finset.sum_biUnion pair]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.sum_sub_distrib]
  have sdegree: (∑x∈H.fiber w,(H.e x:ℝ))=H.degree:=by exact_mod_cast H.fiber_degree w
  simp [sdegree]

theorem two_values_totally_ramified (H:SphereBranchData h) (T:Finset X)
    (all:marks (inertiaWeight H)⊆(T:Set X)) (small:T.card≤2) :
    T.card=2 ∧ ∀w∈T,∃x,H.fiber w={x} ∧ H.e x=H.degree ∧ inertiaWeight H w=H.degree := by
  classical
  have cardpos (w:X) : 1≤(H.fiber w).card:=by
    obtain ⟨x,xe⟩:=branch_surjective H w
    exact Finset.card_pos.mpr ⟨x,(H.mem_fiber _ _).mpr xe⟩
  have D:=inertia_critical_fibre_account H T all
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at D
  have lower:(T.card:ℝ)≤∑w∈T,((H.fiber w).card:ℝ):=by
    calc (T.card:ℝ)=∑_w∈T,(1:ℝ):=by simp
         _≤_:=Finset.sum_le_sum (fun w _=>by exact_mod_cast cardpos w)
  have degree:(2:ℝ)≤H.degree:=by exact_mod_cast H.degree_ge
  have card:T.card=2:=by
    by_contra! no
    have less:(T.card:ℝ)≤1:=by exact_mod_cast (show T.card≤1 by omega)
    nlinarith [mul_nonneg (sub_nonneg.mpr less) (sub_nonneg.mpr (show (1:ℝ)≤H.degree by linarith))]
  have cardR:(T.card:ℝ)=2:=by exact_mod_cast card
  rw [cardR] at D
  refine ⟨card,?_⟩
  intro w hw
  have one:(H.fiber w).card=1:=by
    by_contra ne
    have strict:(1:ℝ)<(H.fiber w).card:=by exact_mod_cast (show 1<(H.fiber w).card by have :=cardpos w;omega)
    have lt: (∑_u∈T,(1:ℝ)) < ∑u∈T,((H.fiber u).card:ℝ):=
      Finset.sum_lt_sum (fun u _=>by exact_mod_cast cardpos u) ⟨w,hw,strict⟩
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one,cardR] at lt
    linarith
  obtain ⟨x,xe⟩:=Finset.card_eq_one.mp one
  have order:H.e x=H.degree:=by simpa only [xe,Finset.sum_singleton] using H.fiber_degree w
  refine ⟨x,xe,order,?_⟩
  simp [inertiaWeight,fibreLcmWeight,xe,order]

theorem inertia_good (H:SphereBranchData h) : GoodWeight (inertiaWeight H) := by
  classical
  let fin:=finite_inertia_marks H
  let T:=fin.toFinset
  have link:T.card=(marks (inertiaWeight H)).ncard:=(ncard_eq_toFinset_card _ fin).symm
  have subsetT:marks (inertiaWeight H)⊆(T:Set X):=fun _ h=>fin.mem_toFinset.mpr h
  constructor
  · intro one
    have L:=two_values_totally_ramified H T subsetT (by omega)
    omega
  · intro small u hu v hv
    have B:=(two_values_totally_ramified H T subsetT (by omega)).2
    obtain ⟨_,_,_,eu⟩:=B u (fin.mem_toFinset.mpr hu)
    obtain ⟨_,_,_,ev⟩:=B v (fin.mem_toFinset.mpr hv)
    exact eu.trans ev.symm

#print axioms inertia_critical_fibre_account
#print axioms two_values_totally_ramified
#print axioms inertia_good
end
end KiwiLean.R405
