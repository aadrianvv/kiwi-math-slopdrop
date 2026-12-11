import KiwiLean.ClumsyPacking.AuditA4Forest

namespace KiwiLean.AuditA4
open SimpleGraph

abbrev OrientedEdge {V : Type*} (A : SimpleGraph V) (r : V → ℤ) :=
  {uv : V×V // A.Adj uv.1 uv.2 ∧ r uv.1<r uv.2}

noncomputable def orientedEdgeEquiv {V : Type*} (A : SimpleGraph V) (r : V → ℤ)
    (hRank : ∀ {u v}, A.Adj u v → r u≠r v) :
    OrientedEdge A r ≃ A.edgeSet := by
  let f : OrientedEdge A r → A.edgeSet :=
    fun e => ⟨Sym2.mk e.val.1 e.val.2, e.prop.1⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b h
    apply Subtype.ext
    have H := Sym2.mk_eq_mk_iff.mp (congrArg Subtype.val h)
    rcases H with H | H
    · exact H
    · have ha := a.prop.2
      have hb := b.prop.2
      change r a.val.1<r a.val.2 at ha
      rw [H] at ha
      exact False.elim ((not_lt_of_ge hb.le) ha)
  · intro e
    obtain ⟨⟨u,v⟩,he⟩ := Sym2.mk_surjective e.val
    have hAdj : A.Adj u v := by simpa [← he] using e.prop
    rcases lt_or_gt_of_ne (hRank hAdj) with hlt | hgt
    · exact ⟨⟨(u,v),hAdj,hlt⟩,Subtype.ext he⟩
    · exact ⟨⟨(v,u),hAdj.symm,hgt⟩,Subtype.ext (Sym2.eq_swap.trans he)⟩

theorem oriented_card_eq_edges {V : Type*} [Fintype V] (A : SimpleGraph V)
    [Fintype A.edgeSet] (r : V → ℤ) [Fintype (OrientedEdge A r)]
    (hRank : ∀ {u v}, A.Adj u v → r u≠r v) :
    Fintype.card (OrientedEdge A r)=A.edgeFinset.card := by
  rw [Fintype.card_congr (orientedEdgeEquiv A r hRank),edgeFinset_card]

#print axioms oriented_card_eq_edges
end KiwiLean.AuditA4
