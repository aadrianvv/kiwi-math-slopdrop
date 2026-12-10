import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric

/-! Finite tree metrics satisfy the four-point inequality. Delete a leaf and
project it onto its neighbor. For four distinct labels, each pairing sum
loses the same number of pendant edges. This gives the two-sweep lemma. -/
namespace KiwiLean.Wave59_7Sweep
open SimpleGraph

theorem path_length {V : Type*} {G : SimpleGraph V} (h : G.IsTree)
    {x y : V} (p : G.Walk x y) (hp : p.IsPath) : p.length = G.dist x y := by
  obtain ⟨q,hq,hlen⟩ := h.connected.exists_path_of_dist x y
  have he := (h.isAcyclic.subsingleton_path x y).elim ⟨p,hp⟩ ⟨q,hq⟩
  exact (congrArg (fun w : G.Path x y => w.val.length) he).trans hlen

private theorem induced_dist {V : Type*} {G : SimpleGraph V} (h : G.IsTree)
    {S : Set V} (hc : (G.induce S).Connected) (x y : S) :
    (G.induce S).dist x y = G.dist x.val y.val := by
  let f : G.induce S →g G := ⟨Subtype.val, fun a => a⟩
  obtain ⟨p,hp,hlen⟩ := hc.exists_path_of_dist x y
  have hh := path_length h (p.map f) (hp.map (f := f) Subtype.val_injective)
  change (p.map f).length = G.dist x.val y.val at hh
  simpa [hlen] using hh

theorem closer_unique {V : Type*} {G : SimpleGraph V} (h : G.IsTree)
    {x t : V} (hne : x ≠ t) : ∃! b, G.Adj x b ∧ G.dist x t = G.dist b t + 1 := by
  obtain ⟨p,hp,hlen⟩ := h.connected.exists_path_of_dist x t
  have hn := p.not_nil_of_ne hne
  refine ⟨p.snd, ⟨p.adj_snd hn, ?_⟩, ?_⟩
  · have hh := path_length h p.tail hp.tail
    have := p.length_tail_add_one hn
    omega
  · rintro b ⟨hb,hd⟩
    obtain ⟨q,hq,hql⟩ := h.connected.exists_path_of_dist b t
    let w := q.cons hb
    have hw : w.length = G.dist x t := by simp [w,hql,hd]
    have he := (h.isAcyclic.subsingleton_path x t).elim
      ⟨w,w.isPath_of_length_eq_dist hw⟩ ⟨p,hp⟩
    have e := congrArg (fun a : G.Path x t => a.val.snd) he
    change (q.cons hb).snd = p.snd at e
    simpa using e

private theorem four_aux (n : ℕ) {V : Type*} [Fintype V] (hn : Fintype.card V = n)
    {G : SimpleGraph V} (h : G.IsTree) (a b c d : V) :
    G.dist a b + G.dist c d ≤
      max (G.dist a c + G.dist b d) (G.dist a d + G.dist b c) := by
  classical
  induction n using Nat.strong_induction_on generalizing V with
  | h n ih =>
    have tri (x y z : V) := h.connected.dist_triangle (u := x) (v := y) (w := z)
    have sym (x y : V) := G.dist_comm (u := x) (v := y)
    by_cases hab : a = b
    · subst b; have h₁ := tri c a d; have h₂ := sym c a; simp only [dist_self,zero_add]; omega
    by_cases hcd : c = d
    · subst d; have h₁ := tri a c b; have h₂ := sym c b; simp only [dist_self,add_zero]; omega
    by_cases hac : a = c
    · subst c; have := sym b a; omega
    by_cases had : a = d
    · subst d; have := sym c a; have := sym b a; omega
    by_cases hbc : b = c
    · subst c; omega
    by_cases hbd : b = d
    · subst d; have := sym c b; omega
    let _ : Nontrivial V := ⟨a,b,hab⟩
    obtain ⟨v,hv⟩ := h.exists_vert_degree_one_of_nontrivial
    obtain ⟨w,hw,unique⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
    let S : Set V := {v}ᶜ
    have hc : (G.induce S).Connected := h.connected.induce_compl_singleton_of_degree_eq_one hv
    have ht : (G.induce S).IsTree := ⟨hc,h.isAcyclic.induce S⟩
    let p (x : V) : S := if hx : x = v then ⟨w,hw.ne.symm⟩ else ⟨x,hx⟩
    let extra (x : V) : ℕ := if x = v then 1 else 0
    have lift (x y : V) (ne : x ≠ y) : G.dist x y =
        (G.induce S).dist (p x) (p y) + extra x + extra y := by
      rw [induced_dist h hc]
      by_cases hx : x = v
      · subst x
        obtain ⟨u,⟨hu,hh⟩,_⟩ := closer_unique h ne
        simpa [p,extra,ne.symm,unique u hu] using hh
      by_cases hy : y = v
      · subst y
        obtain ⟨u,⟨hu,hh⟩,_⟩ := closer_unique h ne.symm
        rw [sym v x,sym u x,unique u hu] at hh
        simpa [p,extra,hx] using hh
      simp [p,extra,hx,hy]
    have smaller : Fintype.card S < n := hn ▸ Fintype.card_subtype_lt (x := v) (by simp [S])
    have hi := ih _ smaller rfl ht (p a) (p b) (p c) (p d)
    rw [lift a b hab,lift c d hcd,lift a c hac,lift b d hbd,lift a d had,lift b c hbc]
    omega

theorem farthest_pair {V : Type*} [Fintype V] {G : SimpleGraph V} (h : G.IsTree)
    (u v w : V) (hv : ∀ t, G.dist u t ≤ G.dist u v)
    (hw : ∀ t, G.dist v t ≤ G.dist v w) (x y : V) : G.dist x y ≤ G.dist v w := by
  have h₄ := four_aux _ rfl h u v x y
  have := hv x
  have := hv y
  have := hw x
  have := hw y
  omega

#print axioms farthest_pair
end KiwiLean.Wave59_7Sweep
