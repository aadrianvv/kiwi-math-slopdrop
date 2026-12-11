import KiwiLean.ClumsyPacking.AuditA4ShapeTorus

namespace KiwiLean.AuditA4
open SimpleGraph

variable {V X : Type*} [Finite V] [AddCommGroup X]

noncomputable def directionInclusion {A B : SimpleGraph V} (h : A≤B) (f : V → X) (r : V → ℤ) (e : X) :
    {a : OrientedEdge A r // edgeStep f a=e} ↪ {a : OrientedEdge B r // edgeStep f a=e} :=
  ⟨fun a => ⟨⟨a.val.val,h a.val.prop.1,a.val.prop.2⟩,a.prop⟩,
    fun _ _ hab => Subtype.ext (Subtype.ext (congrArg (fun c => c.val.val) hab))⟩

omit [Finite V] in
theorem directionCount_mono {A B : SimpleGraph V} [Finite V] (h : A≤B) (f : V → X) (r : V → ℤ) (e : X) :
    directionCount A f r e ≤ directionCount B f r e :=
  Nat.card_le_card_of_injective _ (directionInclusion h f r e).injective

theorem directionCount_strict {A B : SimpleGraph V} (h : A≤B) (f : V → X) (r : V → ℤ)
    (b : OrientedEdge B r) (hb : ¬A.Adj b.val.1 b.val.2) :
    directionCount A f r (edgeStep f b) < directionCount B f r (edgeStep f b) := by
  classical
  let i := directionInclusion h f r (edgeStep f b)
  unfold directionCount
  let := Fintype.ofFinite {a : OrientedEdge A r // edgeStep f a=edgeStep f b}
  let := Fintype.ofFinite {a : OrientedEdge B r // edgeStep f a=edgeStep f b}
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_injective_not_surjective i i.injective
  intro hi
  obtain ⟨a,ha⟩ := hi ⟨b,rfl⟩
  have H := congrArg (fun c => c.val.val) ha
  change a.val.val=b.val at H
  exact hb (by rw [←H]; exact a.val.prop.1)

variable {k : ℕ}

theorem cell_edge_rank_ne (C : Shape k) {a b : ↥C.cells} (h : (cellGraph C.cells).Adj a b) :
    treeRank C a≠treeRank C b := by
  have H := unitStep_height_ne_zero h
  rw [map_sub] at H
  intro hab
  exact H (sub_eq_zero.mpr hab.symm)

theorem direction_sum (C : Shape k) : hCount C + vCount C + 1 = C.cells.card := by
  classical
  let E := OrientedEdge (shapeTree C) (treeRank C)
  let p : E → Prop := fun a => edgeStep (fun v : ↥C.cells => v.val) a = east
  have H := Nat.card_congr (Equiv.sumCompl p)
  rw [Nat.card_sum] at H
  have J : Nat.card {a : E // ¬p a} = vCount C := by
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro a
    constructor
    · exact (tree_edge_step C a).resolve_left
    · intro hn he
      have hh : east = north := he.symm.trans hn
      have hh' := congrArg Prod.fst hh
      norm_num [east,north] at hh'
  change hCount C + Nat.card {a : E // ¬p a} = Nat.card E at H
  rw [J, Nat.card_eq_fintype_card, oriented_card_eq_edges _ _ (tree_edge_rank_ne C)] at H
  rw [H]
  simpa only [Nat.card_eq_fintype_card, ←edgeFinset_card, Fintype.card_coe] using
    ((isTree_iff_connected_and_card (G:=shapeTree C)).mp (shapeTree_isTree C)).2

theorem walk_eq_of_adj_eq {U Y : Type*} {A : SimpleGraph U} (f : U → Y)
    (h : ∀ ⦃u v⦄, A.Adj u v → f u=f v) {a b : U} (p : A.Walk a b) : f a=f b := by
  induction p with
  | nil => rfl
  | cons h' _ ih => exact (h h').trans ih

theorem oriented_edge_of_adj (C : Shape k) {A : SimpleGraph ↥C.cells}
    (hA : A≤cellGraph C.cells) {a b : ↥C.cells} (h : A.Adj a b) :
    ∃ e : OrientedEdge A (treeRank C), e.val=(a,b) ∨ e.val=(b,a) := by
  rcases lt_or_gt_of_ne (cell_edge_rank_ne C (hA h)) with hl | hr
  · exact ⟨⟨(a,b),h,hl⟩,Or.inl rfl⟩
  · exact ⟨⟨(b,a),h.symm,hr⟩,Or.inr rfl⟩

theorem tree_edge_exists_of_coord (C : Shape k) (p : Point → ℤ) {a b : ↥C.cells}
    (hp : p a.val≠p b.val) :
    ∃ e : OrientedEdge (shapeTree C) (treeRank C), p e.val.1.val≠p e.val.2.val := by
  by_contra! h
  obtain ⟨walk⟩ := (shapeTree_isTree C).connected a b
  apply hp
  refine walk_eq_of_adj_eq (fun v : ↥C.cells => p v.val) ?_ walk
  intro u v huv
  obtain ⟨e,he|he⟩ := oriented_edge_of_adj C (shapeTree_le C) huv
  · simpa only [he] using h e
  · exact (by simpa only [he] using h e : p v.val=p u.val).symm

theorem hCount_pos_of_coord (C : Shape k) {a b : ↥C.cells} (h : a.val.1≠b.val.1) :
    0<hCount C := by
  obtain ⟨e,he⟩ := tree_edge_exists_of_coord C Prod.fst h
  have H := (tree_edge_step C e).resolve_right (fun hn => by
    apply he
    have H := congrArg Prod.fst hn
    change e.val.2.val.1-e.val.1.val.1=0 at H
    exact (sub_eq_zero.mp H).symm)
  unfold hCount directionCount
  let : Nonempty {u : OrientedEdge (shapeTree C) (treeRank C) //
    edgeStep (fun v : ↥C.cells => v.val) u=east} := ⟨⟨e,H⟩⟩
  exact Nat.card_pos

theorem vCount_pos_of_coord (C : Shape k) {a b : ↥C.cells} (h : a.val.2≠b.val.2) :
    0<vCount C := by
  obtain ⟨e,he⟩ := tree_edge_exists_of_coord C Prod.snd h
  have H := (tree_edge_step C e).resolve_left (fun hn => by
    apply he
    have H := congrArg Prod.snd hn
    change e.val.2.val.2-e.val.1.val.2=0 at H
    exact (sub_eq_zero.mp H).symm)
  unfold vCount directionCount
  let : Nonempty {u : OrientedEdge (shapeTree C) (treeRank C) //
    edgeStep (fun v : ↥C.cells => v.val) u=north} := ⟨⟨e,H⟩⟩
  exact Nat.card_pos

#print axioms direction_sum
#print axioms hCount_pos_of_coord
#print axioms vCount_pos_of_coord
end KiwiLean.AuditA4
