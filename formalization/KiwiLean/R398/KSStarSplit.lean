import KiwiLean.R398.KSStar
import KiwiLean.R398.KSComponents

/-! # Exact star erasure and three/single branch alternatives
Removing all three center half-edges preserves the exterior
configuration under each triplet toggle. The odd exterior branch
sites are exactly where the remaining outside bits are nonzero. -/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS

open Set
open scoped BigOperators Classical
noncomputable section

namespace Star

variable {V E : Type*} [Fintype E] {g : HalfGraph V E}
    {v : V} {m : Fin 3 → V} (S : Star g v m)

def erase (σ : E → ZMod 2) (e : E) : ZMod 2 :=
  if e∈Set.range S.wire then 0 else σ e

def localBits (σ : E → ZMod 2) (e : E) : ZMod 2 :=
  if e∈Set.range S.wire then σ e else 0

omit [Fintype E] in
theorem erase_add_local (σ : E → ZMod 2) : S.erase σ+S.localBits σ=σ := by
  funext e
  by_cases h : e∈Set.range S.wire <;> simp [erase,localBits,h]

theorem erase_switch (u : Fin 3 → V) (i j : Fin 3)
    (ξ : LoopFibre g (namedMarks u (m i))) :
    S.erase (S.changeMark u i j ξ).val=S.erase ξ.val := by
  funext e
  by_cases h : e∈Set.range S.wire
  · simp [erase,h]
  · have off (k : Fin 3) : e≠S.wire k := fun eq => h ⟨k,eq.symm⟩
    simp [erase,h,S.changeMark_same_outside u i j ξ off]

theorem erase_selected_le_switch (u : Fin 3 → V) (i j : Fin 3)
    (ξ : LoopFibre g (namedMarks u (m i))) :
    g.selected (S.erase ξ.val) ≤ g.selected (S.changeMark u i j ξ).val := by
  rintro a b ⟨e,link,selected⟩
  have off : e∉Set.range S.wire := by
    intro inc
    have z := show S.erase ξ.val e=0 by simp [erase,inc]
    exact zero_ne_one (z.symm.trans selected)
  exact ⟨e,link,by
    rw [S.changeMark_same_outside u i j ξ (fun k eq => off ⟨k,eq.symm⟩)]
    simpa [erase,off] using selected⟩

omit [Fintype E] in
include S in
theorem mid_ne_center (i : Fin 3) : m i ≠ v :=
  (g.joins_ne (S.joins i)).symm

omit [Fintype E] in
theorem incident_mid_wire {i j : Fin 3} :
    g.Incident (m i) (S.wire j) ↔ i=j := by
  constructor
  · intro h
    rcases g.incident_at_one_endpoint (S.joins j) h with n|eq
    · exact (S.mid_ne_center i n).elim
    · exact S.midpoint_injective eq
  · rintro rfl
    exact (g.joins_incident (S.joins i)).2

theorem local_boundary_mid (σ : E → ZMod 2) (j : Fin 3) :
    g.boundary (S.localBits σ) (m j)=σ (S.wire j) := by
  unfold HalfGraph.boundary
  rw [Finset.sum_eq_single (S.wire j)]
  · simp [S.incident_mid_wire,localBits ]
  · intro e _ ne
    by_cases h : e∈Set.range S.wire
    · obtain ⟨i,rfl⟩ := h
      have off : j≠i := fun eq => ne (congrArg S.wire eq.symm)
      simp [S.incident_mid_wire,off]
    · simp [localBits,h]
  · simp

theorem erased_boundary_mid (σ : E → ZMod 2) (i : Fin 3) :
    g.boundary (S.erase σ) (m i)=g.boundary σ (m i)+σ (S.wire i) := by
  have id := congrFun (g.boundary_add (S.erase σ) (S.localBits σ)) (m i)
  rw [S.erase_add_local,Pi.add_apply,S.local_boundary_mid] at id
  rw [id,add_assoc,ZModModule.add_self,add_zero]

theorem erase_boundary_off (σ : E → ZMod 2) {x : V} (off : x≠v)
    (outer : ∀ i, x≠m i) : g.boundary (S.erase σ) x = g.boundary σ x := by
  unfold HalfGraph.boundary
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : e∈Set.range S.wire
  · obtain ⟨i,rfl⟩ := h
    have no : ¬g.Incident x (S.wire i) := fun h =>
      (g.incident_at_one_endpoint (S.joins i) h).elim off (outer i)
    simp [no]
  · simp [erase,h]

theorem erase_boundary_center (σ : E → ZMod 2) : g.boundary (S.erase σ) v=0 := by
  unfold HalfGraph.boundary
  apply Finset.sum_eq_zero
  intro e _
  by_cases h : g.Incident v e
  · obtain ⟨j,rfl⟩ := S.exhausted e h
    simp [h,erase ]
  · simp [h]

theorem star_sum (σ : E → ZMod 2) : (∑ i,σ (S.wire i)) = g.boundary σ v := by
  simp only [HalfGraph.boundary,← Finset.sum_filter]
  apply Finset.sum_nbij S.wire
  · intro i _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(g.joins_incident (S.joins i)).1⟩
  · intro i _ j _ eq
    exact S.wire_injective eq
  · intro e he
    obtain ⟨i,eq⟩ := S.exhausted e (Finset.mem_filter.mp he).2
    exact ⟨i,Finset.mem_univ _,eq.symm⟩
  · intro _ _;rfl

include S in
theorem marked_at_mid {u : Fin 3 → V} {i : Fin 3}
    (G : ∀ j, MarkGeometry g u (m j)) (η : LoopFibre g (namedMarks u (m i))) (j : Fin 3) :
    g.boundary η.val (m j)=if i=j then 1 else 0 := by
  have off (k : Fin 3) : m j≠u k := (G j).move_ne_anchor k
  rw [congrFun η.property (m j),namedMarks_sum]
  have z : (∑ k, pointBit (u k) (m j))=0 := by
    apply Finset.sum_eq_zero
    intro k _
    simp [pointBit,off k]
  rw [z,zero_add]
  by_cases eq : i=j
  · simp [pointBit,eq]
  · have ne : m j≠m i := fun e => eq (S.midpoint_injective e.symm)
    simp [pointBit,ne,eq]

theorem switched_local_bit {u : Fin 3 → V} (G : ∀ j, MarkGeometry g u (m j))
    (ξ : LoopFibre g (namedMarks u (m 0))) (i j : Fin 3) :
    (S.changeMark u 0 i ξ).val (S.wire j) =
       g.boundary (S.erase ξ.val) (m j)+(if i=j then 1 else 0) := by
  have eq := S.erased_boundary_mid (S.changeMark u 0 i ξ).val j
  rw [S.erase_switch u 0 i ξ,S.marked_at_mid G] at eq
  rw [eq,add_comm (if i=j then (1:ZMod 2) else 0),add_assoc,ZModModule.add_self,add_zero]

theorem odd_three_bits {f : Fin 3 → ZMod 2} (h : (∑ i,f i)=1) :
    (∀ i,f i=1) ∨ ∃ j, f j=1 ∧ ∀ i≠j, f i=0 := by
  rw [Fin.sum_univ_three] at h
  rcases HalfGraph.bit_cases (f 0) with a|a <;>
    rcases HalfGraph.bit_cases (f 1) with b|b <;>
    rcases HalfGraph.bit_cases (f 2) with c|c
  all_goals
    simp only [a,b,c] at h
    first
    | exact False.elim ((by decide : (0+0+0:ZMod 2)≠1) h)
    | refine Or.inl ?_; intro i; fin_cases i <;> assumption
    | refine Or.inr ⟨0,a,?_⟩; intro i ne; fin_cases i <;> first | assumption | exact (ne rfl).elim
    | refine Or.inr ⟨1,b,?_⟩; intro i ne; fin_cases i <;> first | assumption | exact (ne rfl).elim
    | refine Or.inr ⟨2,c,?_⟩; intro i ne; fin_cases i <;> first | assumption | exact (ne rfl).elim

theorem odd_exterior_branches {u : Fin 3 → V} (G : ∀ j, MarkGeometry g u (m j))
    (av : ∀ j, v≠u j) (ξ : LoopFibre g (namedMarks u (m 0))) :
    (∀ i, g.boundary (S.erase ξ.val) (m i)=1) ∨
      ∃ j, g.boundary (S.erase ξ.val) (m j)=1 ∧ ∀ i≠j, g.boundary (S.erase ξ.val) (m i)=0 := by
  apply odd_three_bits
  simp only [S.erased_boundary_mid ξ.val,S.marked_at_mid G ξ,Finset.sum_add_distrib,S.star_sum]
  have center : g.boundary ξ.val v=0 := by
    rw [congrFun ξ.property v,namedMarks_sum,pointBit,ite_eq_right (S.mid_ne_center 0).symm]
    have zero : ∑ i, pointBit (u i) v = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      simp [pointBit,av i]
    rw [zero,add_zero]
  rw [center,add_zero,Fin.sum_univ_three]
  decide

end Star

#print axioms Star.erased_boundary_mid
#print axioms Star.odd_exterior_branches
#print axioms Star.switched_local_bit

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS
