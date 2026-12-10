import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.IntervalCases

/-! Problem 4(ii) of Bacsó–Patkós–Tuza–Vizer. Represent a simple graph on
ordered vertex labels by its set of pairs with strictly increasing endpoints.
A selection is a function picking one vertex per vertex. Picking oneself or
a non-neighbor deletes nothing, so this implements "at most one incident edge".
For the line graph its vertices are the original graph's edges. -/

namespace KiwiLean.Wave51_5

abbrev Pair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

def incident {n} (e : Pair n) (v : Fin n) := e.val.1 = v ∨ e.val.2 = v

def meet {n} (e f : Pair n) :=
  e ≠ f ∧ (incident e f.val.1 ∨ incident e f.val.2)

def survives {n} (pick : Fin n → Fin n) (e : Pair n) :=
  pick e.val.1 ≠ e.val.2 ∧ pick e.val.2 ≠ e.val.1

private def IndexWitness {n} (G : Finset (Pair n)) (k : ℕ) := ∃ (pick : Fin n → Fin n)
    (color : Pair n → Fin k), ∀ e ∈ G, ∀ f ∈ G, meet e f → survives pick e →
      survives pick f → color e ≠ color f

/-- Color precisely the surviving edges, including the empty case at k=0. -/
def IndexAtMost {n} (G : Finset (Pair n)) (k : ℕ) :=
  ∃ pick : Fin n → Fin n,
    ∃ color : {e : Pair n // e ∈ G ∧ survives pick e} → Fin k,
      ∀ e f, meet e.val f.val → color e ≠ color f

private theorem extension {n k} (G : Finset (Pair n)) (hk : 0 < k) :
    IndexAtMost G k ↔ IndexWitness G k := by
  classical
  constructor
  · rintro ⟨pick,c,h⟩
    let extended (e : Pair n) := if he : e ∈ G ∧ survives pick e then c ⟨e,he⟩ else ⟨0,hk⟩
    refine ⟨pick,extended,?_⟩
    intro e eg f fg hm he hf
    simpa [extended,eg,fg,he,hf] using h ⟨e,eg,he⟩ ⟨f,fg,hf⟩ hm
  · rintro ⟨pick,c,h⟩
    exact ⟨pick,fun e => c e.val, fun e f hm => h _ e.property.1 _ f.property.1 hm
      e.property.2 f.property.2⟩

def LineAtMost {n} (G : Finset (Pair n)) (k : ℕ) := ∃ (pick : G → G)
    (color : G → Fin k), ∀ e f, meet e.val f.val → pick e ≠ f → pick f ≠ e → color e ≠ color f

private instance {n} (e : Pair n) (v : Fin n) : Decidable (incident e v) := by unfold incident; infer_instance
private instance {n} (e f : Pair n) : Decidable (meet e f) := by unfold meet; infer_instance
private instance {n} (p : Fin n → Fin n) (e : Pair n) : Decidable (survives p e) := by unfold survives; infer_instance

abbrev K5 : Finset (Pair 5) := Finset.univ

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem matchBound :
    ∀ s : Finset (Pair 5), (∀ e ∈ s, ∀ f ∈ s, ¬meet e f) → s.card ≤ 2 := by decide +kernel

private theorem deletionBound :
    ∀ p : Fin 5 → Fin 5, 5 ≤ (K5.filter (survives p)).card := by decide +kernel

private theorem indexLower : ¬IndexAtMost K5 2 := by
  rw [extension K5 (by decide)]
  rintro ⟨pick,color,h⟩
  let s := K5.filter (survives pick)
  let block (c : Fin 2) := s.filter (fun e => color e = c)
  have bound (c : Fin 2) : (block c).card ≤ 2 := by
    apply matchBound
    intro e he f hf m
    obtain ⟨es,ec⟩ := Finset.mem_filter.mp he
    obtain ⟨fs,fc⟩ := Finset.mem_filter.mp hf
    obtain ⟨eg,ep⟩ := Finset.mem_filter.mp es
    obtain ⟨fg,fp⟩ := Finset.mem_filter.mp fs
    exact h e eg f fg m ep fp (ec.trans fc.symm)
  have cover : s ⊆ block 0 ∪ block 1 := by
    intro e he
    have hc : color e = 0 ∨ color e = 1 := by have := (color e).isLt; omega
    simpa [block, he] using hc
  have b := (Finset.card_le_card cover).trans (Finset.card_union_le ..)
  have lo : 5 ≤ s.card := deletionBound pick
  have := bound 0
  have := bound 1
  omega

private def next {n : ℕ} (i : Fin n) : Fin n :=
  if h : i.val + 1 < n then ⟨i.val + 1,h⟩ else ⟨0, Nat.zero_lt_of_lt i.isLt⟩

private def edge (i j : Fin 5) (h : i < j) : K5 := ⟨⟨(i,j),h⟩,Finset.mem_univ _⟩

-- Orient each of the two Hamilton cycles cyclically in the line graph.
private def successor (e : K5) : K5 :=
  if e.val.val = (0,1) then edge 1 2 (by decide) else
  if e.val.val = (1,2) then edge 2 3 (by decide) else
  if e.val.val = (2,3) then edge 3 4 (by decide) else
  if e.val.val = (3,4) then edge 0 4 (by decide) else
  if e.val.val = (0,4) then edge 0 1 (by decide) else
  if e.val.val = (0,2) then edge 2 4 (by decide) else
  if e.val.val = (2,4) then edge 1 4 (by decide) else
  if e.val.val = (1,4) then edge 1 3 (by decide) else
  if e.val.val = (1,3) then edge 0 3 (by decide) else
  edge 0 2 (by decide)

private def cycleColor (e : K5) : Fin 2 :=
  if e.val.val.2 = next e.val.val.1 ∨ e.val.val.1 = next e.val.val.2 then 0 else 1

private theorem lineUpper : LineAtMost K5 2 :=
  ⟨successor, cycleColor, by decide +kernel⟩

-- The complement of the deleted perimeter is the cycle 0,2,4,1,3.
private def edgeColor (e : Pair 5) : Fin 3 :=
  if e.val = (0,2) ∨ e.val = (1,4) then 0 else
  if e.val = (2,4) ∨ e.val = (1,3) then 1 else 2

private theorem indexUpper : IndexAtMost K5 3 :=
  (extension K5 (by decide)).mpr ⟨next,edgeColor, by decide +kernel⟩

private def star (i : Fin 4) : K5 := edge 0 i.succ (by exact i.succ_pos)

private theorem lineLower : ¬LineAtMost K5 1 := by
  rintro ⟨pick,color,h⟩
  have same (i j : Fin 4) := Subsingleton.elim (color (star i)) (color (star j))
  have adj : ∀ i j : Fin 4, i ≠ j → meet (star i).val (star j).val := by decide +kernel
  have cover (i j : Fin 4) (hne : i ≠ j) :
      pick (star i) = star j ∨ pick (star j) = star i := by
    by_contra! hnone
    exact h _ _ (adj i j hne) hnone.1 hnone.2 (same i j)
  let target (i : Fin 4) : Fin 5 := (pick (star i)).val.val.2
  have impossible : ∀ a b c d : Fin 5, ¬((a = 2 ∨ b = 1) ∧ (a = 3 ∨ c = 1) ∧
      (a = 4 ∨ d = 1) ∧ (b = 3 ∨ c = 2) ∧ (b = 4 ∨ d = 2) ∧ (c = 4 ∨ d = 3)) := by decide
  have hc (i j : Fin 4) (hne : i ≠ j) :
      target i = j.succ ∨ target j = i.succ := (cover i j hne).imp
    (congrArg (fun e : K5 => e.val.val.2)) (congrArg (fun e : K5 => e.val.val.2))
  exact impossible (target 0) (target 1) (target 2) (target 3)
    ⟨hc 0 1 (by decide), hc 0 2 (by decide), hc 0 3 (by decide), hc 1 2 (by decide),
      hc 1 3 (by decide), hc 2 3 (by decide)⟩

/-- The robust chromatic index and the robust chromatic number of the line
graph of K₅ have distinct exact thresholds, 3 and 2 respectively. -/
theorem five_vertex_counterexample : IndexAtMost K5 3 ∧ ¬IndexAtMost K5 2 ∧
    LineAtMost K5 2 ∧ ¬LineAtMost K5 1 := ⟨indexUpper,indexLower,lineUpper,lineLower⟩

/-- The restriction of the cyclic deletion suffices for every graph on at most
four vertices. For a nonempty edge set its line graph needs at least one color. -/
theorem smaller_graphs {n : ℕ} (hn : n ≤ 4) (G : Finset (Pair n)) :
    IndexAtMost G 1 ∧ (G.Nonempty → ¬LineAtMost G 0) := by
  constructor
  · apply (extension G (by decide)).mpr
    refine ⟨next,fun _ => 0, ?_⟩
    have noConflict : ∀ e f : Pair n, meet e f → survives next e → ¬survives next f := by
      interval_cases n <;> decide +kernel
    intro e _ f _ m he hf
    exact (noConflict e f m he hf).elim
  · rintro ⟨e,he⟩ ⟨_,color,_⟩
    exact Fin.elim0 (color ⟨e,he⟩)

/-- For every palette size the proposed implication holds below five vertices. -/
theorem minimality {n k : ℕ} (hn : n ≤ 4) (G : Finset (Pair n))
    (line : LineAtMost G k) : IndexAtMost G k := by
  by_cases hk : 0 < k
  · obtain ⟨pick,c,h⟩ := (smaller_graphs hn G).1
    exact ⟨pick,fun e => ⟨(c e).val, lt_of_lt_of_le (c e).isLt hk⟩,
      fun e f hm _ => h e f hm (Subsingleton.elim _ _)⟩
  · have hz : k = 0 := by omega
    subst k
    obtain ⟨_,c,_⟩ := line
    refine ⟨id, fun e => c ⟨e.val,e.property.1⟩, fun e _ _ => ?_⟩
    exact Fin.elim0 (c ⟨e.val,e.property.1⟩)

#print axioms five_vertex_counterexample
#print axioms minimality

end KiwiLean.Wave51_5
