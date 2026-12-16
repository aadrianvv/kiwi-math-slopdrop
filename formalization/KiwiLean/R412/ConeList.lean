import KiwiLean.R412.ConeRounds

/-!
# R412: the solver from a Boolean adjacency matrix

Use one name for each oriented adjacent pair. The cone solver supports
such a repeated edge enumeration, whose size is at most n². A single
call creates the full tree list. No enumeration of edge subsets,
partition search or preselected trees occurs.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
open Finset SimpleGraph
namespace KiwiLean.R412.Stretch.Cone.Run
open Perturbation Routing

variable {X J : Type*} [Fintype X] [DecidableEq X] (g : Adj X) (v : List X) (o : X)

def arcs := (univ : Finset (X × X)).filter fun p => g p.1 p.2 = true

abbrev Arc := ↥(arcs g)

def forest :=
  (rounds g v (fun j : Arc g => j.val.1) (fun j => j.val.2) o (Fintype.card X^2)).out

def member (l : List (Result X)) (i : ℕ) := l[i]?.getD .leaf

variable {g v} {G : SimpleGraph X}

def names (H : Represents g G) : Edges G (Arc g) where
  src j := j.val.1
  dst j := j.val.2
  adj j := (H ..).mp (mem_filter.mp j.property).2
  covers x y ha := ⟨⟨(x,y),mem_filter.mpr ⟨mem_univ _,(H ..).mpr ha⟩⟩,.inl ⟨rfl,rfl⟩⟩

omit [DecidableEq X] in
lemma arc_card (g : Adj X) : Fintype.card (Arc g) ≤ Fintype.card X^2 := by
  change Fintype.card ↥(arcs g) ≤ _
  rw [Fintype.card_coe,pow_two,← Fintype.card_prod]
  exact card_le_univ _

omit [DecidableEq X] in
lemma active (H : Represents g G) (hg : G.Connected) (hn : 2 ≤ Fintype.card X) :
    Nonempty (Arc g) := by
  obtain ⟨x,y,hne⟩ := Fintype.one_lt_card_iff.mp hn
  obtain ⟨z,hz,_⟩ := walk_parent (hg x y) hne
  exact ⟨⟨(x,z),mem_filter.mpr ⟨mem_univ _,(H ..).mpr hz⟩⟩⟩

theorem forest_spec (H : Represents g G) (hv : ∀ i, i ∈ v) (hg : G.Connected)
    (hn : 2 ≤ Fintype.card X) :
    let l := forest g v o
    let n := Fintype.card X
    l.length = n^2 ∧
    TreeList G (fun i : Fin (n^2) => (member l i.val).graph) (allowance 55296 3 n) ∧
    ∀ i < n^2, (member l i).steps ≤ (2*(6*levels n)+2)*n := by
  intro l n
  let E := names H
  let _ := active H hg hn
  have he (i : ℕ) (hi : i < n^2) : member l i = resultAt g v o E i :=
    extract_eq g v o E hi
  refine ⟨?_,?_,?_⟩
  · change (rounds g v E.src E.dst o (n^2)).out.length = _
    rw [(rounds_spec g v o E _).2,List.length_map,List.length_range]
  · have hh : (fun i : Fin (n^2) => (member l i.val).graph) =
        trees E (fun w => (picker g v E.src E.dst o w).graph) (n^2) := by
      funext i
      rw [he i i.isLt]
      rfl
    rw [hh]
    exact oracle_list E H hv hg hn (arc_card g) o
  intro i hi
  rw [he i hi]
  have hw : ∀ j, 0 < demand g v o E i j := weight_pos _ (by omega) _
  exact (oracle_tree o E H hv hg hn (arc_card g) hw).2.2.1

theorem price_bits (H : Represents g G) (hv : ∀ i, i ∈ v) (hg : G.Connected)
    (hn : 2 ≤ Fintype.card X) (t : ℕ) (ht : t ≤ Fintype.card X^2) :
    let L := rounds g v (names H).src (names H).dst o t
    L.entries.card ≤ Fintype.card X^2 ∧
    ∀ p ∈ L.entries, 0 < p.2 ∧ p.2 ≤ (2*Fintype.card X)^(Fintype.card X^2) := by
  let E := names H
  let _ := active H hg hn
  dsimp only
  rw [(rounds_spec g v o (names H) t).1]
  refine ⟨card_image_le.trans (by rw [card_univ]; exact arc_card g),?_⟩
  intro p hp
  obtain ⟨j,_,rfl⟩ := mem_image.mp hp
  exact ⟨weight_pos _ (by omega) t j,((weighted E H hv hg hn (arc_card g) o).quadratic hg).2 t ht j⟩

#print axioms forest_spec
#print axioms price_bits
end KiwiLean.R412.Stretch.Cone.Run
