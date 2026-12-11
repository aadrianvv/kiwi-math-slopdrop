import KiwiLean.Wave5_7.Active
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace KiwiLean.Wave5_7

open Relation Finset SimpleGraph
open scoped Classical
variable {T : Type*} (G : SimpleGraph T) (hG : G.IsTree) (root : T)

noncomputable def treePath (t : T) : G.Walk root t :=
  Classical.choose (hG.connected.exists_path_of_dist root t)

theorem treePath_isPath (t : T) : (treePath G hG root t).IsPath :=
  (Classical.choose_spec (hG.connected.exists_path_of_dist root t)).1

theorem treePath_length (t : T) : (treePath G hG root t).length = G.dist root t :=
  (Classical.choose_spec (hG.connected.exists_path_of_dist root t)).2

noncomputable def treeParent (t : T) : T := (treePath G hG root t).penultimate

theorem treeParent_adj {t : T} (ht : t ≠ root) : G.Adj (treeParent G hG root t) t :=
  (treePath G hG root t).adj_penultimate (SimpleGraph.Walk.not_nil_of_ne ht.symm)

theorem depth_treeParent {t : T} (ht : t ≠ root) :
    G.dist root (treeParent G hG root t) < G.dist root t := by
  let p := treePath G hG root t
  have hn := SimpleGraph.Walk.not_nil_of_ne (p:=p) ht.symm
  have he := p.length_dropLast_add_one hn
  have hh := G.dist_le p.dropLast
  have hL := treePath_length G hG root t
  change p.length = _ at hL
  change G.dist root p.penultimate < G.dist root t
  omega

theorem parent_eq_of_closer {u v : T} (h : G.Adj u v)
    (hd : G.dist root u = G.dist root v + 1) : treeParent G hG root u = v := by
  let p := treePath G hG root u
  let q := treePath G hG root v
  have hp := treePath_isPath G hG root u
  have hq := treePath_isPath G hG root v
  have H : v ∈ p.support := by
    by_contra hv
    have hu := hG.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hq hp h.symm hv
    have hh := hG.isAcyclic.path_concat hp hq h hu
    have hl := congrArg SimpleGraph.Walk.length hh
    rw [SimpleGraph.Walk.length_concat,treePath_length,treePath_length] at hl
    omega
  exact (hG.isAcyclic.eq_penultimate_of_adj_end hp h H).symm

noncomputable def rootIndex [Fintype T] : RootedIndex T where
  root := root
  parent := treeParent G hG root
  depth := G.dist root
  height := Finset.univ.sup (G.dist root)
  depth_le := fun t => Finset.le_sup (f := G.dist root) (Finset.mem_univ t)
  depth_parent := fun _ h => depth_treeParent G hG root h

theorem rootedAdj_of_treeAdj [Fintype T] {a b : T} (h : G.Adj a b) :
    RootedCore.rootedAdj (rootIndex G hG root) a b := by
  rcases hG.dist_eq_dist_add_one_of_adj root h with hd | hd
  · have hn : a ≠ root := by
      intro hh
      subst a
      simp at hd
    exact Or.inl ⟨hn,parent_eq_of_closer G hG root h hd⟩
  · have hn : b ≠ root := by
      intro hh
      subst b
      simp at hd
    exact Or.inr ⟨hn,parent_eq_of_closer G hG root h.symm hd⟩

theorem rootedBagPath [Fintype T] {V : Type*} (bag : T → Finset V)
    (occ : ∀ x : V, (G.induce {t | x ∈ bag t}).Preconnected)
    (x : V) {a b : T} (ha : x ∈ bag a) (hb : x ∈ bag b) :
    ReflTransGen (fun u v => RootedCore.rootedAdj (rootIndex G hG root) u v ∧
        x ∈ bag u ∧ x ∈ bag v) a b := by
  let H := G.induce {t | x ∈ bag t}
  have hh := (H.reachable_iff_reflTransGen _ _).mp (occ x ⟨a,ha⟩ ⟨b,hb⟩)
  exact ReflTransGen.lift (fun t : {t : T // x ∈ bag t} => t.val)
    (fun u v e => ⟨rootedAdj_of_treeAdj G hG root e,u.property,v.property⟩) _ _ hh

#print axioms rootedAdj_of_treeAdj
end KiwiLean.Wave5_7
