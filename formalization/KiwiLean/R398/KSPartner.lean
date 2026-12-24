import KiwiLean.R398.KSPrefixDisjoint

/-! The three exact partner labels of a four-disorder configuration.
The label is selected from the unique other marked vertex in the
component of the moving point, without any geometric assumptions. -/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS

open Set
open scoped BigOperators Classical
noncomputable section

def namedMarks {V : Type*} (u : Fin 3 → V) (x : V) : V → ZMod 2 :=
  fourMarks (u 0) (u 1) (u 2) x

theorem namedMarks_sum {V : Type*} (u : Fin 3 → V) (x w : V) :
    namedMarks u x w = (∑ i, pointBit (u i) w)+pointBit x w := by
  simp only [namedMarks,fourMarks,pairMarks,Pi.add_apply,Fin.sum_univ_three,add_assoc]

theorem namedMarks_eq_one {V : Type*} {u : Fin 3 → V} (inj : Function.Injective u)
    {x : V} (outside : x∉Set.range u) (w : V) :
    namedMarks u x w=1 ↔ w∈Set.range u ∪ {x} := by
  have sum (y : V) : (∑ i,pointBit (u i) y) = if y∈Set.range u then 1 else 0 := by
    by_cases h : y∈Set.range u
    · obtain ⟨i,rfl⟩ := h
      rw [ite_eq_left (Set.mem_range_self i),Finset.sum_eq_single i]
      · simp [pointBit]
      · intro j _ hj
        have hne : u i ≠ u j := fun eq => hj (inj eq).symm
        simp [pointBit,hne]
      · simp
    · rw [ite_eq_right h]
      apply Finset.sum_eq_zero
      intro i _
      have ne : y≠u i := fun eq => h ⟨i,eq.symm⟩
      simp [pointBit,ne]
  rw [namedMarks_sum,sum]
  by_cases wR : w∈Set.range u
  · have ne : w≠x := fun eq => outside (eq ▸ wR)
    simp [wR,pointBit,ne]
  · by_cases eq : w=x
    · subst w
      simp [pointBit,outside]
    · simp [wR,pointBit,eq]

structure MarkGeometry {V E : Type*} (g : HalfGraph V E) [Fintype E]
    (u : Fin 3 → V) (x : V) : Prop where
  injective : Function.Injective u
  outside : x∉Set.range u
  trivalent : ∀ w, g.hostDegree w≤3
  anchor_degree : ∀ i, g.hostDegree (u i)≤2
  moving_degree : g.hostDegree x≤2

namespace MarkGeometry

variable {V E : Type*} [Fintype E] {g : HalfGraph V E}
    {u : Fin 3 → V} {x : V} (D : MarkGeometry g u x) (ξ : LoopFibre g (namedMarks u x))

include D

theorem mark_iff (w : V) : g.boundary ξ.val w=1 ↔ w∈Set.range u ∪ {x} := by
  rw [congrFun ξ.property w,namedMarks_eq_one D.injective D.outside]

theorem anchor_marked (i : Fin 3) : g.boundary ξ.val (u i)=1 :=
  (D.mark_iff ξ _).mpr (Or.inl (Set.mem_range_self i))

theorem moving_marked : g.boundary ξ.val x=1 :=
  (D.mark_iff ξ _).mpr (Or.inr rfl)

theorem marked_deg (w : V) (mark : g.boundary ξ.val w=1) : g.selectedDegree ξ.val w≤1 := by
  have h := (D.mark_iff ξ w).mp mark
  rcases h with ⟨i,rfl⟩|rfl
  · exact (g.marked_degree (D.anchor_degree i) mark).le
  · exact (g.marked_degree D.moving_degree mark).le

theorem degrees (w : V) : g.selectedDegree ξ.val w≤2 := by
  rcases HalfGraph.bit_cases (g.boundary ξ.val w) with zero|one
  · exact g.unmarked_degree (D.trivalent w) zero
  · exact (D.marked_deg ξ w one).trans (by decide)

theorem move_ne_anchor (i : Fin 3) : x≠u i := fun h => D.outside ⟨i,h.symm⟩

theorem unique_partner [Fintype V] (w : V) (mark : g.boundary ξ.val w=1) :
    ∃! y, y≠w ∧ g.boundary ξ.val y=1 ∧ (g.selected ξ.val).Reachable w y :=
  g.unique_other_disorder (D.degrees ξ) (D.marked_deg ξ) mark

theorem exists_label [Fintype V] :
    ∃ i : Fin 3, (g.selected ξ.val).Reachable x (u i) := by
  obtain ⟨y,⟨ne,mark,reach⟩,_⟩ := D.unique_partner ξ x (D.moving_marked ξ)
  rcases (D.mark_iff ξ y).mp mark with ⟨i,rfl⟩|eq
  · exact ⟨i,reach⟩
  · exact (ne eq).elim

noncomputable def label [Fintype V] : Fin 3 := Classical.choose (D.exists_label ξ)

theorem label_reachable [Fintype V] : (g.selected ξ.val).Reachable x (u (D.label ξ)) :=
  Classical.choose_spec (D.exists_label ξ)

theorem label_eq_of_reach [Fintype V] {i : Fin 3} (h : (g.selected ξ.val).Reachable x (u i)) :
    i = D.label ξ := by
  apply D.injective
  exact (D.unique_partner ξ x (D.moving_marked ξ)).unique
    ⟨(D.move_ne_anchor i).symm,D.anchor_marked ξ i,h⟩
    ⟨(D.move_ne_anchor _).symm,D.anchor_marked ξ _,D.label_reachable ξ⟩

end MarkGeometry

/-- The geometric probe is a literal half-edge walk with an allowed
vertex set that can be followed from its start. The probe need not
be selected in the random configuration being toggled. -/
structure Probe {V E : Type*} (g : HalfGraph V E) (x y : V) where
  sites : Set V
  edges : List E
  route : Route g x y edges
  start : x∈sites
  stop : y∈sites
  inside : ∀ e ∈ edges, g.left e∈sites ∧ g.right e∈sites
  paths : ∀ t ∈ sites, ∃ q : List E, Route g x t q ∧ ∀ e ∈ q, g.left e∈sites ∧ g.right e∈sites

namespace Probe

variable {V E : Type*} {g : HalfGraph V E} {x y : V} (P : Probe g x y)

theorem preserved_component {σ : E → ZMod 2} {root : V}
    (off : ¬InterfaceHit g σ root P.sites) {w : V}
    (reach : (g.selected σ).Reachable root w) :
    (g.selected (σ+routeWire P.edges)).Reachable root w := by
  have go {a b : V} (p : (g.selected σ).Walk a b) (inRoot : (g.selected σ).Reachable root a) :
      (g.selected (σ+routeWire P.edges)).Reachable a b := by
    induction p with
    | nil => exact SimpleGraph.Reachable.rfl
    | @cons a v b ad p ih =>
      have iv := inRoot.trans ad.reachable
      obtain ⟨e,edge,on⟩ := ad
      have no : e ∉ P.edges := fun he => off ⟨a,(by
        obtain ⟨L,R⟩ := P.inside e he
        rcases edge with ⟨l,r⟩|⟨l,r⟩
        · exact l ▸ L
        · exact r ▸ R),inRoot⟩
      have ad' : (g.selected (σ+routeWire P.edges)).Adj a v :=
        ⟨e,edge,by simp only [Pi.add_apply,routeWire_zero_of_notMem no,add_zero,on]⟩
      exact ad'.reachable.trans (ih iv)
  cases reach with
  | intro p => exact go p SimpleGraph.Reachable.rfl

end Probe

theorem differing_label_hits_all {V E : Type*} [Fintype V] [Fintype E] {g : HalfGraph V E}
    {u : Fin 3 → V} {x y : V} (Dx : MarkGeometry g u x) (Dy : MarkGeometry g u y)
    (P : Probe g x y) (ξ : LoopFibre g (namedMarks u x)) :
    let η : LoopFibre g (namedMarks u y) := moveMarkEquiv P.route ξ
    Dx.label ξ ≠ Dy.label η → ∀ i, InterfaceHit g ξ.val (u i) P.sites := by
  intro η bad i
  by_contra off
  obtain ⟨w,⟨ne,mark,reach⟩,_⟩ := Dx.unique_partner ξ (u i) (Dx.anchor_marked ξ i)
  have oldR : w ∈ Set.range u := by
    rcases (Dx.mark_iff ξ w).mp mark with yes|no
    · exact yes
    · change w=x at no
      exact (off ⟨w,no.symm ▸ P.start,reach⟩).elim
  obtain ⟨j,rfl⟩ := oldR
  have ij : j≠i := fun h => ne (congrArg u h)
  have newReach : (g.selected η.val).Reachable (u i) (u j) :=
    P.preserved_component off reach
  have oldNotI : Dx.label ξ ≠ i := by
    intro eq
    apply off
    refine ⟨x,P.start,?_⟩
    rw [← eq]
    exact (Dx.label_reachable ξ).symm
  have oldNotJ : Dx.label ξ ≠ j := by
    intro eq
    apply off
    have old := (Dx.label_reachable ξ).symm
    rw [eq] at old
    exact ⟨x,P.start,reach.trans old⟩
  have newNotI : Dy.label η ≠ i := by
    intro eq
    have new := (Dy.label_reachable η).symm
    rw [eq] at new
    have one := Dy.unique_partner η (u i) (Dy.anchor_marked η i)
    have yes := one.unique ⟨Dy.move_ne_anchor i,Dy.moving_marked η,new⟩
      ⟨ne,Dy.anchor_marked η j,newReach⟩
    exact Dy.move_ne_anchor j yes
  have newNotJ : Dy.label η ≠ j := by
    intro eq
    have new := (Dy.label_reachable η).symm
    rw [eq] at new
    have one := Dy.unique_partner η (u j) (Dy.anchor_marked η j)
    have yes := one.unique ⟨Dy.move_ne_anchor j,Dy.moving_marked η,new⟩
      ⟨ne.symm,Dy.anchor_marked η i,newReach.symm⟩
    exact Dy.move_ne_anchor i yes
  apply bad
  apply Fin.ext
  have a : j.val ≠ i.val := fun h => ij (Fin.ext h)
  have b : (Dx.label ξ).val ≠ i.val := fun h => oldNotI (Fin.ext h)
  have c : (Dx.label ξ).val ≠ j.val := fun h => oldNotJ (Fin.ext h)
  have d : (Dy.label η).val ≠ i.val := fun h => newNotI (Fin.ext h)
  have e : (Dy.label η).val ≠ j.val := fun h => newNotJ (Fin.ext h)
  omega

/-- The finite KS four-to-two switch for the actual bad-partner event
of the probe coupling. Existence of protected prefixes and their
admissible switching path are conclusions, not hypotheses. -/
theorem encode_differing_label {V E : Type*} [Fintype V] [Fintype E] {g : HalfGraph V E}
    {u : Fin 3 → V} {x y : V} (Dx : MarkGeometry g u x) (Dy : MarkGeometry g u y) (P : Probe g x y) :
    let bad : Set (LoopFibre g (namedMarks u x)) :=
      {ξ | Dx.label ξ ≠ Dy.label (moveMarkEquiv P.route ξ)}
    ∃ encode : bad → LoopFibre g (pairMarks (u 0) (u 1)), Function.Injective encode ∧
      ∀ ξ, InterfaceHit g (encode ξ).val (u 0) P.sites ∧ InterfaceHit g (encode ξ).val (u 1) P.sites := by
  intro bad
  have h01 : u 0 ≠ u 1 := fun q => (by decide : (0:Fin 3) ≠ 1) (Dx.injective q)
  have h02 : u 0 ≠ u 2 := fun q => (by decide : (0:Fin 3) ≠ 2) (Dx.injective q)
  have h12 : u 1 ≠ u 2 := fun q => (by decide : (1:Fin 3) ≠ 2) (Dx.injective q)
  apply exists_switch_encode Dx.trivalent h01 (Dx.anchor_degree 0) (Dx.anchor_degree 1) P.sites bad
  intro ξ different
  have seen := differing_label_hits_all Dx Dy P ξ different
  exact switchData_of_three_reach h02 h12 (Dx.degrees ξ)
    (Dx.marked_deg ξ _ (Dx.anchor_marked ξ 0)) (Dx.marked_deg ξ _ (Dx.anchor_marked ξ 1))
    (Dx.marked_deg ξ _ (Dx.anchor_marked ξ 2)) (seen 0) (seen 1) (seen 2) P.paths

#print axioms MarkGeometry.label_reachable
#print axioms differing_label_hits_all
#print axioms encode_differing_label

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS

