import KiwiLean.R398.KSStarSplit

/-! The finite star classification: if a branch pairs with another
branch, or only one branch is odd, the partner is constant throughout
the triple. The remaining case consists of three disjoint through
connections, with distinct anchors. Only their cyclic order is planar. -/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS

open Set
open scoped BigOperators Classical
noncomputable section

namespace Star

variable {V E : Type*} [Fintype V] [Fintype E] {g : HalfGraph V E}
    {v : V} {m : Fin 3 → V} (S : Star g v m)
    {u : Fin 3 → V} (G : ∀ i, MarkGeometry g u (m i)) (uv : ∀ j, v≠u j)
    (ξ : LoopFibre g (namedMarks u (m 0)))

omit [Fintype V] in
include G in
theorem erase_mark_supported (w : V) (odd : g.boundary (S.erase ξ.val) w=1) :
    w∈Set.range u ∨ ∃ i, w=m i ∧ g.boundary (S.erase ξ.val) (m i)=1 := by
  by_cases hv : w=v
  · rw [hv,S.erase_boundary_center] at odd
    exact (zero_ne_one odd).elim
  by_cases h : w∈Set.range m
  · obtain ⟨i,rfl⟩ := h
    exact Or.inr ⟨i,rfl,odd⟩
  have off (i : Fin 3) : w≠m i := fun eq => h ⟨i,eq.symm⟩
  rw [S.erase_boundary_off ξ.val hv off] at odd
  rcases ((G 0).mark_iff ξ w).mp odd with yes|no
  · exact Or.inl yes
  · exact (off 0 no).elim

omit [Fintype V] in
include G in
theorem erased_mark_deg (w : V) (odd : g.boundary (S.erase ξ.val) w=1) :
    g.selectedDegree (S.erase ξ.val) w≤1 := by
  rcases S.erase_mark_supported G ξ w odd with ⟨i,rfl⟩|⟨i,rfl,_⟩
  · exact (g.marked_degree ((G 0).anchor_degree i) odd).le
  · exact (g.marked_degree (G i).moving_degree odd).le

omit [Fintype V] in
include G in
theorem erased_deg (w : V) : g.selectedDegree (S.erase ξ.val) w≤2 := by
  rcases HalfGraph.bit_cases (g.boundary (S.erase ξ.val) w) with zero|one
  · exact g.unmarked_degree ((G 0).trivalent w) zero
  · exact (S.erased_mark_deg G ξ w one).trans (by decide)

omit [Fintype V] in
include G uv in
theorem erased_anchor_mark (j : Fin 3) : g.boundary (S.erase ξ.val) (u j)=1 := by
  rw [S.erase_boundary_off ξ.val (uv j).symm (fun i => ((G i).move_ne_anchor j).symm)]
  exact (G 0).anchor_marked ξ j

include G in
theorem erased_partner (w : V) (odd : g.boundary (S.erase ξ.val) w=1) :
    ∃! y, y≠w ∧ g.boundary (S.erase ξ.val) y=1 ∧ (g.selected (S.erase ξ.val)).Reachable w y :=
  g.unique_other_disorder (S.erased_deg G ξ) (S.erased_mark_deg G ξ) odd

theorem reached_anchor_after (i j k : Fin 3)
    (q : (g.selected (S.erase ξ.val)).Reachable (m j) (u k))
    (p : (g.selected (S.changeMark u 0 i ξ).val).Reachable (m i) (m j)) :
    (G i).label (S.changeMark u 0 i ξ)=k := by
  exact ((G i).label_eq_of_reach _ (p.trans (q.mono (S.erase_selected_le_switch u 0 i ξ)))).symm

omit [Fintype V] in
theorem center_link (i j k : Fin 3)
    (on₀ : (S.changeMark u 0 i ξ).val (S.wire j)=1)
    (on₁ : (S.changeMark u 0 i ξ).val (S.wire k)=1) :
    (g.selected (S.changeMark u 0 i ξ).val).Reachable (m j) (m k) := by
  have a : (g.selected (S.changeMark u 0 i ξ).val).Adj (m j) v :=
    ⟨_,g.joins_symm (S.joins j),on₀⟩
  have b : (g.selected (S.changeMark u 0 i ξ).val).Adj v (m k) :=
    ⟨_,S.joins k,on₁⟩
  exact a.reachable.trans b.reachable

include G in
theorem constant_of_single_branch {j : Fin 3}
    (one : g.boundary (S.erase ξ.val) (m j)=1)
    (off : ∀ i≠j, g.boundary (S.erase ξ.val) (m i)=0) :
    ∃ k, ∀ i, (G i).label (S.changeMark u 0 i ξ)=k := by
  obtain ⟨w,⟨ne,odd,reach⟩,_⟩ := S.erased_partner G ξ (m j) one
  rcases S.erase_mark_supported G ξ w odd with ⟨k,rfl⟩|⟨k,rfl,hk⟩
  · refine ⟨k,fun i => S.reached_anchor_after G ξ i j k reach ?_⟩
    by_cases ij : i=j
    · rw [ij]
    · apply S.center_link ξ i i j
      · simp [S.switched_local_bit G ξ,off i ij]
      · simp [S.switched_local_bit G ξ,one,ij]
  · have other : k≠j := fun eq => ne (congrArg m eq)
    exact (zero_ne_one ((off k other).symm.trans hk)).elim

theorem third_index {i j : Fin 3} (ij : i≠j) : ∃ k : Fin 3, k≠i ∧ k≠j := by
  fin_cases i <;> fin_cases j <;> first | exact (ij rfl).elim | decide

theorem eq_third_of_ne {i j k l : Fin 3} (ij : i≠j) (ki : k≠i) (kj : k≠j)
    (li : l≠i) (lj : l≠j) : l=k := by
  apply Fin.ext
  have a : i.val≠j.val := fun h => ij (Fin.ext h)
  have b : k.val≠i.val := fun h => ki (Fin.ext h)
  have c : k.val≠j.val := fun h => kj (Fin.ext h)
  have d : l.val≠i.val := fun h => li (Fin.ext h)
  have e : l.val≠j.val := fun h => lj (Fin.ext h)
  omega

include G in
theorem constant_of_paired_branches (odd : ∀ i,g.boundary (S.erase ξ.val) (m i)=1)
    {i j : Fin 3} (ij : i≠j) (ijPath : (g.selected (S.erase ξ.val)).Reachable (m i) (m j)) :
    ∃ k, ∀ l, (G l).label (S.changeMark u 0 l ξ)=k := by
  obtain ⟨n,ni,nj⟩ := third_index ij
  obtain ⟨w,⟨ne,h,reach⟩,_⟩ := S.erased_partner G ξ (m n) (odd n)
  have notI : w≠m i := by
    intro eq
    rw [eq] at reach
    have q := (S.erased_partner G ξ (m i) (odd i)).unique
      ⟨(S.midpoint_injective.ne ni),odd n,reach.symm⟩
      ⟨(S.midpoint_injective.ne ij.symm),odd j,ijPath⟩
    exact nj (S.midpoint_injective q)
  have notJ : w≠m j := by
    intro eq
    rw [eq] at reach
    have q := (S.erased_partner G ξ (m j) (odd j)).unique
      ⟨(S.midpoint_injective.ne nj),odd n,reach.symm⟩
      ⟨(S.midpoint_injective.ne ij),odd i,ijPath.symm⟩
    exact ni (S.midpoint_injective q)
  rcases S.erase_mark_supported G ξ w h with ⟨k,rfl⟩|⟨k,eq,_⟩
  · refine ⟨k,fun l => S.reached_anchor_after G ξ l n k reach ?_⟩
    have joinOn (a b : Fin 3) (ha : l≠a) (hb : l≠b) :=
      S.center_link ξ l a b (by simp [S.switched_local_bit G ξ,odd,ha])
        (by simp [S.switched_local_bit G ξ,odd,hb])
    by_cases li : l=i
    · subst l
      exact ((ijPath.mono (S.erase_selected_le_switch u 0 i ξ)).trans (joinOn j n ij ni.symm))
    by_cases lj : l=j
    · subst l
      exact ((ijPath.symm.mono (S.erase_selected_le_switch u 0 j ξ)).trans (joinOn i n ij.symm nj.symm))
    rw [eq_third_of_ne ij ni nj li lj]
  · by_cases ki : k=i
    · exact (notI (ki ▸ eq)).elim
    by_cases kj : k=j
    · exact (notJ (kj ▸ eq)).elim
    exact (ne ((eq_third_of_ne ij ni nj ki kj) ▸ eq)).elim

include uv in
theorem through_or_constant :
    (∃ k, ∀ i, (G i).label (S.changeMark u 0 i ξ)=k) ∨
      ∃ (π : Fin 3 → Fin 3), Function.Injective π ∧
        (∀ i, (g.selected (S.erase ξ.val)).Reachable (m i) (u (π i))) ∧
        ∀ i, (G i).label (S.changeMark u 0 i ξ)=π i := by
  rcases S.odd_exterior_branches G uv ξ with all|⟨j,one,off⟩
  · by_cases pair : ∃ i j : Fin 3, i≠j ∧ (g.selected (S.erase ξ.val)).Reachable (m i) (m j)
    · obtain ⟨i,j,ne,p⟩ := pair
      exact Or.inl (S.constant_of_paired_branches G ξ all ne p)
    · have choose (i : Fin 3) : ∃ k, (g.selected (S.erase ξ.val)).Reachable (m i) (u k) := by
        obtain ⟨w,⟨ne,h,reach⟩,_⟩ := S.erased_partner G ξ (m i) (all i)
        rcases S.erase_mark_supported G ξ w h with ⟨k,rfl⟩|⟨j,rfl,_⟩
        · exact ⟨k,reach⟩
        · exact (pair ⟨i,j,fun eq => ne (congrArg m eq.symm),reach⟩).elim
      choose π π_path using choose
      refine Or.inr ⟨π,?_,π_path,fun i => S.reached_anchor_after G ξ i i (π i) (π_path i)
        SimpleGraph.Reachable.rfl⟩
      intro i j eq
      have qi := π_path i
      have qj := π_path j
      rw [eq] at qi
      have anc := S.erased_anchor_mark G uv ξ (π j)
      apply S.midpoint_injective
      exact (S.erased_partner G ξ (u (π j)) anc).unique
        ⟨(G i).move_ne_anchor (π j),all i,qi.symm⟩
        ⟨(G j).move_ne_anchor (π j),all j,qj.symm⟩
  · exact Or.inl (S.constant_of_single_branch G ξ one off)

include uv in
/-- The only remaining input to the local algebra is the cyclic
order of three distinct exterior connections in the planar annulus. -/
theorem observable_cancel_of_through_order {τ : ℂ} (ht : τ^3=1) (hs : 1+τ+τ^2=0)
    (order : ∀ (ζ : LoopFibre g (namedMarks u (m 0))) (π : Fin 3 → Fin 3),
      Function.Injective π →
      (∀ i, (g.selected (S.erase ζ.val)).Reachable (m i) (u (π i))) →
      ∃ s : Fin 3, ∀ i, π i=i+s) :
    (∑ i : Fin 3, partnerWeight τ i * observable (G i) τ)=0 := by
  apply star_observable_cancel S G ht hs
  intro ζ
  rcases S.through_or_constant G uv ζ with h|⟨π,inj,paths,eq⟩
  · exact Or.inl h
  · obtain ⟨d,q⟩ := order ζ π inj paths
    exact Or.inr ⟨d,fun i => (eq i).trans (q i)⟩

end Star

#print axioms Star.through_or_constant
#print axioms Star.observable_cancel_of_through_order

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS
