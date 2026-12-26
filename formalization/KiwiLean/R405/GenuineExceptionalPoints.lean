import KiwiLean.R405.OrbifoldDefect
import Mathlib.Tactic

/-! # The entire dynamical exceptional locus, from actual sphere fiber data
A backward-closed finite set is not merely permuted internally: every point
in it is totally ramified. The ordinary sphere Hurwitz total counts these
points, giving the sharp bound two. The orbit here includes all preimages at
unbounded times, not sample critical orbits. -/
namespace KiwiLean.R405
open Function Set
noncomputable section
variable {X:Type*} {g:X→X}

def fullBack (g:X→X) (y:X) : Set X:={x | ∃n:ℕ,g^[n] x=y}
def exceptionalSet (g:X→X) : Set X:={x | (fullBack g x).Finite}

theorem branch_surjective (H:SphereBranchData g) : Surjective g := by
  intro y
  have hn:(H.fiber y).Nonempty:=by
    by_contra nf
    have e:=H.fiber_degree y
    rw [Finset.not_nonempty_iff_eq_empty.mp nf,Finset.sum_empty] at e
    have d:=H.degree_ge
    omega
  obtain ⟨x,hx⟩:=hn
  exact ⟨x,(H.mem_fiber x y).mp hx⟩

theorem maximal_local_fiber (H:SphereBranchData g) (a:X) (ha:H.e a=H.degree) {z:X}
    (eq:g z=g a) : z=a := by
  classical
  by_contra diff
  have sub:({z,a}:Finset X)⊆H.fiber (g a):=by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl|hw
    · exact (H.mem_fiber _ _).mpr eq
    · have h: w=a:=Finset.mem_singleton.mp hw
      subst w
      exact (H.mem_fiber _ _).mpr rfl
  have le:∑w∈({z,a}:Finset X),H.e w≤∑w∈H.fiber (g a),H.e w:=
    Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _=>Nat.zero_le _)
  rw [H.fiber_degree] at le
  simp [diff,ha] at le
  have :=H.epos z
  omega

theorem finite_backward_closed (H:SphereBranchData g) (E:Finset X)
    (back:∀x,g x∈E→x∈E) :
    (∀x∈E,g x∈E) ∧ (∀y∈E,∃x∈E,g x=y) ∧ (∀x∈E,H.e x=H.degree) ∧ E.card≤2 := by
  classical
  have onto (y:X) (hy:y∈E):∃x∈E,g x=y:=by
    obtain ⟨x,e⟩:=branch_surjective H y
    exact ⟨x,back x (e ▸ hy),e⟩
  have inc:E⊆E.image g:=fun y hy=>Finset.mem_image.mpr (onto y hy)
  have same:E=E.image g:=Finset.eq_of_subset_of_card_le inc Finset.card_image_le
  have inj:InjOn g (E:Set X):=Finset.card_image_iff.mp (congrArg Finset.card same.symm)
  have fw (x:X) (hx:x∈E):g x∈E:=same.symm ▸ Finset.mem_image_of_mem g hx
  have wt (x:X) (hx:x∈E):H.e x=H.degree:=by
    have fiber:H.fiber (g x)={x}:=by
      ext t
      rw [H.mem_fiber,Finset.mem_singleton]
      exact ⟨fun eq=>inj (back t (eq ▸ fw x hx)) hx eq,fun eq=>congrArg g eq⟩
    simpa [fiber] using H.fiber_degree (g x)
  have d2:(2:ℝ)≤H.degree:=by exact_mod_cast H.degree_ge
  have sub:E⊆H.critical:=by
    intro x hx
    by_contra h
    have e:=H.unramified x h
    have f:=wt x hx
    have d:=H.degree_ge
    omega
  have lb:∑x∈E,((H.e x:ℝ)-1)≤∑x∈H.critical,((H.e x:ℝ)-1):=
    Finset.sum_le_sum_of_subset_of_nonneg sub (fun x _ _=>sub_nonneg.mpr (by exact_mod_cast H.epos x))
  have ev:(∑x∈E,((H.e x:ℝ)-1))=(E.card:ℝ)*(H.degree-1):=by
    calc _=∑_x∈E,((H.degree:ℝ)-1):=Finset.sum_congr rfl fun x hx=>by rw [wt x hx]
         _=_:=by simp;ring
  rw [ev,H.hurwitz] at lb
  refine ⟨fw,onto,wt,?_⟩
  by_contra! h
  have high:(2:ℝ)<E.card:=by exact_mod_cast h
  nlinarith [mul_pos (sub_pos.mpr high) (show 0<(H.degree:ℝ)-1 by linarith)]

theorem fullBack_closed (g:X→X) (y x:X) (hy:g x∈fullBack g y) : x∈fullBack g y := by
  obtain ⟨n,h⟩:=hy
  exact ⟨n+1,by simpa only [Function.iterate_succ_apply] using h⟩

theorem exceptional_of_finite_backward_set (E:Set X) (finite:E.Finite)
    (closed:∀x,g x∈E→x∈E) {x:X} (inE:x∈E) : x∈exceptionalSet g := by
  apply finite.subset
  rintro z ⟨n,eq⟩
  have pull (i:ℕ) (t:X) (h:g^[i] t∈E):t∈E:=by
    induction i generalizing t with
    | zero=>exact h
    | succ i ih=>exact closed t (ih (g t) h)
  exact pull n z (eq ▸ inE)

theorem exceptional_finite (H:SphereBranchData g) : (exceptionalSet g).Finite := by
  classical
  apply H.critical.finite_toSet.subset
  intro y hy
  have fB:(fullBack g y).Finite:=hy
  let S:Finset X:=fB.toFinset
  have closed (x:X) (h:g x∈S):x∈S:=by
    exact fB.mem_toFinset.mpr (fullBack_closed g y x (fB.mem_toFinset.mp h))
  have yS:y∈S:=fB.mem_toFinset.mpr ⟨0,rfl⟩
  have wh:=(finite_backward_closed H S closed).2.2.1 y yS
  by_contra h
  have e:=H.unramified y h
  have d:=H.degree_ge
  omega

theorem exceptional_back (g:X→X) (x:X) (hx:g x∈exceptionalSet g) : x∈exceptionalSet g := by
  apply (show (fullBack g (g x)).Finite from hx).subset
  rintro z ⟨n,h⟩
  exact ⟨n+1,by simpa only [Function.iterate_succ_apply'] using congrArg g h⟩

theorem genuine_exceptional_classification (H:SphereBranchData g) :
    (exceptionalSet g).ncard≤2 ∧
    (∀x∈exceptionalSet g,H.e x=H.degree) ∧
    (∀x∈exceptionalSet g,g x∈exceptionalSet g) ∧
    (∀y∈exceptionalSet g,∃x∈exceptionalSet g,g x=y) := by
  classical
  let S:Finset X:=(exceptional_finite H).toFinset
  have mem (x:X):x∈S ↔x∈exceptionalSet g:=(exceptional_finite H).mem_toFinset
  have c:=finite_backward_closed H S (fun x h=>(mem x).mpr (exceptional_back g x ((mem _).mp h)))
  refine ⟨?_,fun x h=>c.2.2.1 x ((mem _).mpr h),fun x h=>(mem _).mp (c.1 x ((mem _).mpr h)),?_⟩
  · simpa only [S,Set.ncard_eq_toFinset_card _ (exceptional_finite H)] using c.2.2.2
  · intro y hy
    obtain ⟨x,hx,eq⟩:=c.2.1 y ((mem y).mpr hy)
    exact ⟨x,(mem x).mp hx,eq⟩

#print axioms finite_backward_closed
#print axioms genuine_exceptional_classification
end
end KiwiLean.R405
