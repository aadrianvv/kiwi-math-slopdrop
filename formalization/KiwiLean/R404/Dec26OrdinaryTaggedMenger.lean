import KiwiLean.R404.Dec23VertexMenger

/-! Menger with finite congestion tags. Paths need not be simple or vertex
disjoint. It suffices that each used site has at most one visiting route
of any fixed local type, even if that route visits the site repeatedly. -/
namespace KiwiLean.R404.VertexMenger
open Set Function
open scoped Classical

theorem packs_from_tagged_visits {V T I : Type*} [Fintype V] [Fintype T] [Nonempty T] [Fintype I]
    {E:V→V→Prop} {A B:Set V} {k:ℕ} (size:k*Fintype.card T≤Fintype.card I)
    (P:I→Track E A B) (tag:I→ℕ→T)
    (same:∀ i j m n,m≤(P i).len→n≤(P j).len→(P i).site m=(P j).site n→tag i m=tag j n→i=j):
    Packs k E A B := by
  classical
  by_contra fail
  obtain ⟨Z,small,meets⟩:=small_vertex_cut fail
  have meet(i:I):∃x:↥Z,∃n≤(P i).len,(P i).site n=x.val := by
    obtain ⟨x,hit,mem⟩:=meets (P i)
    exact ⟨⟨x,mem⟩,hit⟩
  choose x n bound at_x using meet
  let code(i:I):↥Z×T:=(x i,tag i (n i))
  have inj:Injective code:=by
    intro i j eqn
    have H:x i=x j:=congrArg Prod.fst eqn
    exact same i j _ _ (bound i) (bound j)
      ((at_x i).trans ((congrArg Subtype.val H).trans (at_x j).symm)) (congrArg Prod.snd eqn)
  have lower:=Fintype.card_le_of_injective code inj
  simp only [Fintype.card_prod,Fintype.card_coe] at lower
  exact (not_lt_of_ge (size.trans lower)) (Nat.mul_lt_mul_of_pos_right small Fintype.card_pos)

#print axioms packs_from_tagged_visits
end KiwiLean.R404.VertexMenger
