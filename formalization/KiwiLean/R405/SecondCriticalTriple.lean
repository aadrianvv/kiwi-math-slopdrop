import KiwiLean.R405.GenuineExceptionalPoints
/-! # Three genuine marks are already visible after two iterates
Ordinary RH forces two distinct true critical points. Unless a whole
finite backward orbit descends to the target, either there is a third
true critical point or a first preimage gives the third. The candidate
set is exactly Crit(L) ∪ L⁻¹ Crit(L), not a qualitatively unspecified
large iterate or three postulated marks. -/
namespace KiwiLean.R405
open Set Function
noncomputable section
namespace SphereBranchData
variable {X Y : Type*} {L:X→X}

def trueCritical (H:SphereBranchData L) : Finset X :=
  H.critical.filter (fun x=>1<H.e x)

theorem mem_trueCritical (H:SphereBranchData L) (x:X) : x∈H.trueCritical ↔ 1<H.e x := by
  constructor
  · intro hx;exact (Finset.mem_filter.mp hx).2
  · intro hx
    apply Finset.mem_filter.mpr
    refine ⟨?_,hx⟩
    by_contra no
    have :=H.unramified x no
    omega

theorem two_true_critical_points (H:SphereBranchData L) : 2≤H.trueCritical.card := by
  classical
  have le (x:X):H.e x≤H.degree:=by
    rw [←H.fiber_degree (L x)]
    exact Finset.single_le_sum (fun z _=>Nat.zero_le (H.e z)) ((H.mem_fiber x (L x)).mpr rfl)
  let c:=fun x:X=>(H.e x:ℝ)-1
  have total:(∑x∈H.trueCritical,c x)=2*H.degree-2:=by
    rw [←H.hurwitz]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro z _ miss
    have h:¬1<H.e z:=fun hz=>miss ((H.mem_trueCritical z).mpr hz)
    have one:H.e z=1:=by have :=H.epos z;omega
    simp [c,one]
  have dom:(∑x∈H.trueCritical,c x)≤∑_x∈H.trueCritical,((H.degree:ℝ)-1):=by
    apply Finset.sum_le_sum
    intro x _
    exact sub_le_sub_right (by exact_mod_cast le x) 1
  rw [total,Finset.sum_const,nsmul_eq_mul] at dom
  have d2:(2:ℝ)≤H.degree:=by exact_mod_cast H.degree_ge
  by_contra! h
  have small:(H.trueCritical.card:ℝ)≤1:=by exact_mod_cast (show H.trueCritical.card≤1 by omega)
  nlinarith [mul_le_mul_of_nonneg_right small (show 0≤(H.degree:ℝ)-1 by linarith)]

def secondCritical (H:SphereBranchData L) : Finset X := by
  classical exact H.trueCritical ∪ H.trueCritical.biUnion H.fiber

theorem mem_secondCritical (H:SphereBranchData L) (x:X) :
    x∈H.secondCritical ↔ 1<H.e x ∨ 1<H.e (L x) := by
  classical
  change x∈H.trueCritical ∪ H.trueCritical.biUnion H.fiber ↔ _
  rw [Finset.mem_union,Finset.mem_biUnion,H.mem_trueCritical]
  constructor
  · rintro (h|⟨y,hy,mem⟩)
    · exact Or.inl h
    · right;rw [(H.mem_fiber x y).mp mem];exact (H.mem_trueCritical _).mp hy
  · rintro (h|h)
    · exact Or.inl h
    · exact Or.inr ⟨L x,(H.mem_trueCritical _).mpr h,(H.mem_fiber _ _).mpr rfl⟩

/-- If the true critical locus is constant on q-fibres, two marks would
force the image of the whole locus to be a finite backward-closed set.
No hypothesis about the critical *values* or uniformity of q is needed. -/
theorem three_second_critical_points (H:SphereBranchData L) (q:X→Y) (g:Y→Y)
    (onto:Surjective q) (square:Semiconj q L g)
    (sat:∀x y,q x=q y→(1<H.e x ↔ 1<H.e y))
    (noexc:∀y,(fullBack g y).Infinite) : 3≤H.secondCritical.card := by
  classical
  by_contra! small
  have sub:H.trueCritical⊆H.secondCritical:=fun x hx=>(H.mem_secondCritical x).mpr
    (Or.inl ((H.mem_trueCritical x).mp hx))
  have same:H.trueCritical=H.secondCritical:=Finset.eq_of_subset_of_card_le sub (by
    have :=H.two_true_critical_points;omega)
  have back (x:X) (hx:L x∈H.trueCritical):x∈H.trueCritical:=by
    rw [same]
    exact (H.mem_secondCritical x).mpr (Or.inr ((H.mem_trueCritical _).mp hx))
  let C:=H.trueCritical.image q
  have cl (z:Y) (hz:g z∈C):z∈C:=by
    obtain ⟨u,eu⟩:=onto z
    obtain ⟨v,hv,ve⟩:=Finset.mem_image.mp hz
    have join:q (L u)=q v:=(square u).trans ((congrArg g eu).trans ve.symm)
    have hu:L u∈H.trueCritical:=(H.mem_trueCritical _).mpr ((sat _ _ join).mpr ((H.mem_trueCritical _).mp hv))
    exact Finset.mem_image.mpr ⟨u,back u hu,eu⟩
  have present:H.trueCritical.Nonempty:=Finset.card_pos.mp (by have :=H.two_true_critical_points;omega)
  obtain ⟨x,hx⟩:=present
  exact noexc (q x) (exceptional_of_finite_backward_set (C:Set Y) C.finite_toSet cl
    (Finset.mem_image_of_mem q hx))

#print axioms two_true_critical_points
#print axioms three_second_critical_points
end SphereBranchData
end
end KiwiLean.R405
