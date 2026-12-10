import Mathlib.Data.List.Sublists

/-! Wave 41.3, the extremality conjecture immediately before Theorem 3.8.
The graph is a pentagon with a five-edge pendant path at 0 and a leaf at 1. -/
namespace KiwiLean.Wave41_3

abbrev V := Fin 11

def edges : List (V × V) :=
  [(0,1),(1,2),(2,3),(3,4),(4,0),(0,5),(5,6),(6,7),(7,8),(8,9),(1,10)]

def adj (u v : V) := edges.contains (u,v) || edges.contains (v,u)

private def vertices := List.finRange 11

/-- Count the undirected edges once each. -/
def size := (vertices.flatMap (fun u => vertices.filter fun v => u < v && adj u v)).length

theorem simpleUndirected : (∀ u : V, adj u u = false) ∧
    ∀ u v : V, adj u v = adj v u := by decide +kernel

-- Generate possible tails after v. Prepending v is allowed precisely when
-- the shorter simple path avoids v.
private def tails (v : V) : ℕ → List (List V)
  | 0 => [[]]
  | k+1 => [] :: (vertices.filter (adj v)).flatMap (fun w =>
      ((tails w k).map (w :: ·)).filter (fun p => !p.contains v))

def follows (v : V) : List V → Prop
  | [] => True
  | w :: p => adj v w = true ∧ follows w p

private theorem mem_tails (v : V) (k : ℕ) (p : List V) :
    p ∈ tails v k ↔ p.length ≤ k ∧ (v :: p).Nodup ∧ follows v p := by
  induction k generalizing v p with
  | zero => cases p <;> simp [tails, follows]
  | succ k ih =>
    cases p with
    | nil => simp [tails, follows]
    | cons w p =>
      simp [tails, vertices, List.mem_flatMap, List.mem_map, ih,
        follows, List.nodup_cons, and_assoc, and_left_comm, and_comm]

def paths := vertices.flatMap fun v => (tails v 10).map (v :: ·)

theorem mem_paths (v : V) (p : List V) :
    v :: p ∈ paths ↔ (v :: p).Nodup ∧ follows v p := by
  have bound (h : (v :: p).Nodup) : p.length ≤ 10 := by
    have hl := h.length_le_of_subset (l₂ := List.finRange 11) (fun _ _ => List.mem_finRange _)
    simp at hl
    omega
  simp [paths, vertices, List.mem_flatMap, List.mem_map, mem_tails]
  intro hv hp _
  exact bound (List.nodup_cons.mpr ⟨hv,hp⟩)

private def chordless : List V → Bool
  | [] => true
  | v :: vs => (vs.drop 1).all (fun w => !(adj v w)) && chordless vs

private def shortest (p : List V) := paths.all fun q =>
  !(p.head? == q.head? && p.getLast? == q.getLast?) || p.length ≤ q.length

private def inducedPaths := paths.filter chordless
private def geodesics := paths.filter shortest

-- Each three-element subset is forbidden precisely when some path contains it.
private def forbidden (ps : List (List V)) :=
  (vertices.sublistsLen 3).filter fun t => ps.any fun p => t.all p.contains

private def positionNumber (ps : List (List V)) :=
  let triples := forbidden ps
  (vertices.sublists.filter (fun s => !(triples.any fun t => t.all s.contains))).foldl
    (fun n s => max n s.length) 0

def mp := positionNumber inducedPaths
def gp := positionNumber geodesics

def connected := ∀ u v : V, paths.any (fun p => p.head? == some u && p.getLast? == some v) = true

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem witness : connected ∧ size = 11 ∧ mp = 3 ∧ gp = 4 := by
  unfold connected
  decide +kernel

theorem beats_proposed_size : connected ∧ mp = 3 ∧ gp = 4 ∧
    5*gp-3*mp+11 ≤ 2*11 ∧ size < 11+(gp-mp+3)/2 := by
  obtain ⟨hc,he,hm,hg⟩ := witness
  refine ⟨hc,hm,hg,?_,?_⟩
  · simpa only [hm,hg] using (by decide : 5*4-3*3+11 ≤ 2*11)
  · simpa only [he,hm,hg] using (by decide : 11 < 11+(4-3+3)/2)

#print axioms mem_paths
#print axioms simpleUndirected
#print axioms witness
#print axioms beats_proposed_size
end KiwiLean.Wave41_3
