import Mathlib.Data.Fintype.BigOperators
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Pi

/-! Wave 59.7. A depth-two adversary for deterministic post-sweep queries.
The graph has a root, two hubs and r labelled tips. The query trace used
for the lower bound is the trace on the all-false assignment. -/
namespace KiwiLean.Wave59_7Sweep
open SimpleGraph

abbrev Vertex (r : ℕ) := Option (Bool ⊕ Fin r)
private abbrev root : Vertex r := none
private abbrev hub (b : Bool) : Vertex r := some (.inl b)
private abbrev tip (i : Fin r) : Vertex r := some (.inr i)

def parent (z : Fin r → Bool) : Bool ⊕ Fin r → Vertex r
  | .inl _ => root
  | .inr i => hub (z i)

def graph (z : Fin r → Bool) : SimpleGraph (Vertex r) :=
  SimpleGraph.fromEdgeSet (Set.range fun v => s(some v, parent z v))

private theorem child_adj (z : Fin r → Bool) (v : Bool ⊕ Fin r) :
    (graph z).Adj (some v) (parent z v) := by
  rw [graph, SimpleGraph.fromEdgeSet_adj]
  exact ⟨⟨v,rfl⟩, by cases v <;> simp [parent]⟩

private theorem toRoot (z : Fin r → Bool) (v : Vertex r) :
    (graph z).Reachable v root := by
  rcases v with _ | (b | i)
  · exact .refl _
  · exact (child_adj z (.inl b)).reachable
  · exact (child_adj z (.inr i)).reachable.trans (child_adj z (.inl (z i))).reachable

theorem graph_tree (z : Fin r → Bool) : (graph z).IsTree := by
  classical
  have hc : (graph z).Connected := ⟨fun x y => (toRoot z x).trans (toRoot z y).symm⟩
  apply isTree_iff_connected_and_card.mpr
  refine ⟨hc, Nat.le_antisymm ?_ hc.card_vert_le_card_edgeSet_add_one⟩
  have onto : Function.Surjective (fun v : Bool ⊕ Fin r =>
      (⟨s(some v, parent z v), child_adj z v⟩ : (graph z).edgeSet)) := by
    rintro ⟨e, he⟩
    rw [graph, edgeSet_fromEdgeSet] at he
    have hm := he.1
    obtain ⟨v, hv⟩ := hm
    exact ⟨v, Subtype.ext hv⟩
  have h := Nat.card_le_card_of_surjective _ onto
  simpa [Vertex, Nat.card_eq_fintype_card] using Nat.add_le_add_right h 1

/-- Distances on the depth-two family. -/
def D (z : Fin r → Bool) : Vertex r → Vertex r → ℕ
  | none, none => 0
  | none, some (.inl _) | some (.inl _), none => 1
  | none, some (.inr _) | some (.inr _), none => 2
  | some (.inl a), some (.inl b) => if a = b then 0 else 2
  | some (.inl b), some (.inr i) | some (.inr i), some (.inl b) =>
      if z i = b then 1 else 3
  | some (.inr i), some (.inr j) => if i = j then 0 else if z i = z j then 2 else 4

private theorem d_self (z : Fin r → Bool) (x : Vertex r) : D z x x = 0 := by
  rcases x with _ | (b | i) <;> simp [D]

private theorem edge_step (z : Fin r → Bool) {x y : Vertex r} (h : (graph z).Adj x y)
    (t : Vertex r) : D z x t ≤ D z y t + 1 := by
  rw [graph, fromEdgeSet_adj] at h
  obtain ⟨⟨v,hv⟩,_⟩ := h
  rcases Sym2.eq_iff.mp hv with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases v with b | i <;> rcases t with _ | (a | j) <;> simp [D,parent] <;> grind

private theorem lower_walk (z : Fin r → Bool) {x y : Vertex r} (w : (graph z).Walk x y) :
    D z x y ≤ w.length := by
  induction w with
  | nil => simp [d_self]
  | cons h w ih =>
    rename_i u v t
    have := edge_step z h t
    simp only [Walk.length_cons]
    omega

private theorem descent (z : Fin r → Bool) {x y : Vertex r} (h : x ≠ y) :
    ∃ v, (graph z).Adj x v ∧ D z v y < D z x y := by
  rcases x with _ | (a | i) <;> rcases y with _ | (b | j)
  · contradiction
  · exact ⟨_,(child_adj z (.inl b)).symm, by simp [D]⟩
  · exact ⟨_,(child_adj z (.inl (z j))).symm, by simp [D]⟩
  · exact ⟨_,child_adj z (.inl a), by simp [D,parent]⟩
  · exact ⟨_,child_adj z (.inl a), by simp [D,parent,show a ≠ b by grind]⟩
  · by_cases he : z j = a
    · subst a
      exact ⟨_,(child_adj z (.inr j)).symm, by simp [D]⟩
    · exact ⟨_,child_adj z (.inl a), by simp [D,parent,he]⟩
  · exact ⟨_,child_adj z (.inr i), by simp [D,parent]⟩
  · exact ⟨_,child_adj z (.inr i), by simp [D,parent]; grind⟩
  · exact ⟨_,child_adj z (.inr i), by simp [D,parent]; grind⟩

theorem graph_distance (z : Fin r → Bool) (x y : Vertex r) : (graph z).dist x y = D z x y := by
  have hc := (graph_tree z).connected
  apply Nat.le_antisymm
  · induction hd : D z x y using Nat.strong_induction_on generalizing x with
    | h n ih =>
      by_cases he : x = y
      · subst x; simp [← hd]
      obtain ⟨v, hv, hl⟩ := descent z he
      have hh := ih _ (hd ▸ hl) v rfl
      have ht := hc.dist_triangle (u := x) (v := v) (w := y)
      rw [dist_eq_one_iff_adj.mpr hv] at ht
      omega
  · obtain ⟨w, hw⟩ := hc.exists_walk_length_eq_dist x y
    simpa [← hw] using lower_walk z w

abbrev Query (V : Type*) := V × V

/-- A deterministic adaptive distance-query algorithm with at most k calls.
Its output may be an endpoint pair or a numerical diameter. -/
inductive Plan (V O : Type*) : ℕ → Type _
  | done {k} (out : O) : Plan V O k
  | ask {k} (q : Query V) (next : ℕ → Plan V O k) : Plan V O (k+1)

def Plan.run {V O} (read : Query V → ℕ) : Plan V O k → O
  | .done out => out
  | .ask q next => (next (read q)).run read

private def Plan.trace {V O} (pad : Query V) (read : Query V → ℕ) :
    {k : ℕ} → Plan V O k → Fin k → Query V
  | _, .done _ => fun _ => pad
  | _, .ask q next => Fin.cons q ((next (read q)).trace pad read)

private theorem Plan.same_run {V O} (pad : Query V) (f g : Query V → ℕ) (s : Plan V O k)
    (h : ∀ i, g (s.trace pad f i) = f (s.trace pad f i)) : s.run g = s.run f := by
  induction s with
  | done => rfl
  | ask q next ih =>
    have hq : g q = f q := h 0
    simp only [run,hq]
    exact ih _ (fun i => h i.succ)

private def zeroBits : Fin r → Bool := fun _ => false
private def readD (z : Fin r → Bool) (q : Query (Vertex r)) := D z q.1 q.2
private def bit (z : Fin r → Bool) : Vertex r → Bool
  | some (.inr i) => z i
  | _ => false
private def obs (z : Fin r → Bool) (q : Query (Vertex r)) := xor (bit z q.1) (bit z q.2)

private theorem xor_rectangle (a b c d : Bool) (h : xor a b = xor c d) : xor a c = xor b d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private theorem equal_obs (z w : Fin r → Bool) (q : Query (Vertex r)) (h : obs z q = obs w q) :
    readD (fun i => xor (z i) (w i)) q = readD zeroBits q := by
  rcases q with ⟨x,y⟩
  rcases x with _ | (a | i) <;> rcases y with _ | (b | j) <;>
    simp_all [obs,bit,readD,D,zeroBits]; first | grind | simp [xor_rectangle _ _ _ _ h]

private theorem collision {m k : ℕ} (hk : k < m)
    (f : (Fin m → Bool) → (Fin k → Bool)) : ∃ a b, a ≠ b ∧ f a = f b := by
  by_contra! h
  have inj : Function.Injective f := fun a b eq => by
    by_contra ne
    exact h a b ne eq
  have hc := Fintype.card_le_of_injective f inj
  simp at hc
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) hk).not_ge hc

def IsDiametral {V : Type*} (G : SimpleGraph V) (q : Query V) :=
  ∀ x y, G.dist x y ≤ G.dist q.1 q.2

private theorem incompatible {z : Fin r → Bool} {i} (hi : z i = true)
    (q : Query (Vertex r)) (h₀ : IsDiametral (graph zeroBits) q) :
    ¬ IsDiametral (graph z) q := by
  intro hz
  have ha := h₀ (hub true) (tip i)
  have hb := hz (hub false) (tip i)
  simp only [graph_distance] at ha hb
  rcases q with ⟨x,y⟩
  rcases x with _ | (a | j) <;> rcases y with _ | (b | k) <;>
    simp_all [D,zeroBits] <;> try grind
  all_goals
    first | have hc := hz (tip i) (tip j) | have hc := hz (tip i) (tip k)
    simp_all [graph_distance,D]; grind

/-- r further queries are necessary after the complete sweep. The adversarial
label type has r+3 vertices and the root transcript is independent of z. -/
theorem sweep_lower {r k : ℕ} (hk : k < r)
    (after : (Vertex r → ℕ) → Plan (Vertex r) (Query (Vertex r)) k) :
    ∃ G : SimpleGraph (Vertex r), G.IsTree ∧
      ¬ IsDiametral G ((after (G.dist root)).run (fun q => G.dist q.1 q.2)) := by
  classical
  let s := after ((graph (zeroBits (r := r))).dist root)
  let tape := s.trace (root,root) (readD zeroBits)
  obtain ⟨a,b,hab,he⟩ := collision hk (fun z i => obs z (tape i))
  let z i := xor (a i) (b i)
  have nz : ∃ i, z i = true := by
    by_contra! h
    apply hab
    funext i
    have := h i
    cases ha : a i <;> cases hb : b i <;> simp_all [z]
  obtain ⟨i,hi⟩ := nz
  have eqrun := s.same_run (root,root) (readD zeroBits) (readD z)
    (fun j => equal_obs a b (tape j) (congrFun he j))
  have sw : (graph z).dist root = (graph zeroBits).dist root := by
    funext v
    rcases v with _ | (u | j) <;> simp [graph_distance,D]
  by_contra! h
  have h₀ := h (graph zeroBits) (graph_tree _)
  have h₁ := h (graph z) (graph_tree _)
  rw [sw] at h₁
  change IsDiametral _ (s.run _) at h₀ h₁
  simp only [graph_distance] at h₀ h₁
  change IsDiametral _ (s.run (readD z)) at h₁
  rw [eqrun] at h₁
  exact incompatible hi _ h₀ h₁

def IsDiameter {V : Type*} (G : SimpleGraph V) (m : ℕ) :=
  (∃ x y, G.dist x y = m) ∧ ∀ x y, G.dist x y ≤ m

/-- On r+1 tips, fewer than r post-sweep queries cannot distinguish a
monochromatic tree of diameter 3 from a mixed tree of diameter 4. -/
theorem numeric_lower {r k : ℕ} (hk : k < r) (s : Plan (Vertex (r+1)) ℕ k) :
    ∃ z : Fin (r+1) → Bool, ¬ IsDiameter (graph z) (s.run (fun q => (graph z).dist q.1 q.2)) := by
  classical
  let tape := s.trace (root,root) (readD zeroBits)
  obtain ⟨a,b,hab,he⟩ := collision hk (fun z i => obs (Fin.cons false z) (tape i))
  let extend (c : Fin r → Bool) : Fin (r+1) → Bool := Fin.cons false c
  let z (i : Fin (r+1)) := xor (extend a i) (extend b i)
  have hz0 : z 0 = false := rfl
  have nz : ∃ i : Fin r, z i.succ = true := by
    by_contra! h
    apply hab
    funext i
    have := h i
    cases ha : a i <;> cases hb : b i <;> simp_all [z,extend]
  obtain ⟨i,hi⟩ := nz
  have eqrun := s.same_run (root,root) (readD zeroBits) (readD z)
    (fun j => equal_obs _ _ (tape j) (congrFun he j))
  by_contra! h
  obtain ⟨⟨x,y,hxy⟩,_⟩ := h zeroBits
  have h₁ := (h z).2 (tip 0) (tip i.succ)
  simp only [graph_distance] at hxy h₁
  change _ ≤ s.run (readD z) at h₁
  rw [eqrun] at h₁
  change D zeroBits x y = s.run (readD zeroBits) at hxy
  rw [← hxy] at h₁
  rcases x with _ | (u | j) <;> rcases y with _ | (v | l) <;>
    simp_all [D,zeroBits,Ne.symm (Fin.succ_ne_zero i)] <;> grind

/-- For the fixed depth-two family, mixed bits give diameter 4, and a
monochromatic assignment gives diameter 3. -/
theorem numeric_value (z : Fin (r+1) → Bool) :
    IsDiameter (graph z) (if ∃ i, z i ≠ z 0 then 4 else 3) := by
  classical
  simp only [IsDiameter, graph_distance]
  split_ifs with he
  · obtain ⟨i,hi⟩ := he
    refine ⟨⟨tip i,tip 0, by simp [D,hi,show i ≠ 0 by grind]⟩, ?_⟩
    intro x y
    rcases x with _ | (u | j) <;> rcases y with _ | (v | l) <;> simp [D] <;> grind
  · push Not at he
    refine ⟨⟨hub (!(z 0)),tip 0, by cases h : z 0 <;> simp [D,h]⟩, ?_⟩
    intro x y
    rcases x with _ | (u | j) <;> rcases y with _ | (v | l) <;> simp [D] <;> grind

#print axioms graph_tree
#print axioms graph_distance
#print axioms sweep_lower
#print axioms numeric_lower
#print axioms numeric_value
end KiwiLean.Wave59_7Sweep
