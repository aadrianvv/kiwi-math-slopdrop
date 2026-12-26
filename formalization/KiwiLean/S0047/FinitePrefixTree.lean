import KiwiLean.S0047.FinitePrefixRank
import KiwiLean.S0047.FinitePrefixRoute
import KiwiLean.S0047.FinitePieceTree
import KiwiLean.S0047.FiniteUniversalPeel

/-! A prefix tree for families of partitions. A leaf may certify a whole
subtree by a donor rule or a cut bound. Individual signed packet proofs
are needed only at the remaining leaves. -/
namespace KiwiLean.S0047.FiniteCore.Prefix
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive YoungDiagram Shape Twist Pieces
set_option maxHeartbeats 1500000
set_option maxRecDepth 35000

structure Book where
  scheme : Scheme
  library : List Tile
  routes : List (List ℕ)

structure Book.Valid (b : Book) : Prop where
  scheme : b.scheme.Valid
  library : ∀ a ∈ b.library, Tile.Valid a
  routes : ∀ w ∈ b.routes, ∀ {μ : YoungDiagram}, Tableau (b.scheme.index.val+10) μ →
      Removable (columnShape w) μ → Both (finiteSource b.scheme.index) μ

/-- A proof-carrying test can close a prefix with a different lower band. -/
structure Rule where
  index : Fin 55
  check : List ℕ → ℕ → ℕ → Bool
  sound : ∀ {n cap : ℕ} {r ys : List ℕ} {μ : YoungDiagram},
    μ.card = index.val+10 → μ.rowLens = r++ys → ys.sum = n → (∀ j ∈ ys, j ≤ cap) →
    check r cap n = true → Both (finiteSource index) μ

inductive Plan where
  | short
  | rank
  | rule (proof : Rule)
  | route (i : ℕ)
  | unit (proof : Recipe)
  | fork (children : List Plan)

def branches (f : ℕ → Plan → Bool) : ℕ → List Plan → Bool
  | 0,_ => true
  | _+1,[] => false
  | k+1,p::ps => f (k+1) p && branches f k ps

theorem branches_ok {f : ℕ → Plan → Bool} {k : ℕ} {ps : List Plan}
    (pass : branches f k ps = true) {j : ℕ} (pos : 0 < j) (le : j ≤ k) :
    ∃ p, f j p = true := by
  induction k generalizing ps with
  | zero => omega
  | succ k ih =>
    cases ps with
    | nil => contradiction
    | cons p ps =>
      rw [branches,Bool.and_eq_true] at pass
      by_cases eq : j = k+1
      · exact ⟨p,eq.symm ▸ pass.1⟩
      exact ih pass.2 (by omega)

def verify (b : Book) : ℕ → List ℕ → ℕ → ℕ → Plan → Bool
  | 0,_,_,_,_ => false
  | _+1,v,_,n,.short => decide (v.length+n < 7)
  | _+1,v,cap,n,.rank => rankCheck b.scheme.split.ds b.scheme.split.extra.sum n cap v
  | _+1,v,cap,n,.rule q => decide (q.index = b.scheme.index) && q.check v cap n
  | _+1,v,_,n,.route i => routeCheck b.routes i n v
  | _+1,v,_,n,.unit p => decide (n=0) && p.verify b.library (finiteSourceRows b.scheme.index) v
  | k+1,v,cap,n,.fork ps =>
      decide (0 < n) && branches (fun j => verify b k (v++[j]) j (n-j)) (min cap n) ps

private theorem length_le {l : List ℕ} (pos : ∀ i ∈ l, 0 < i) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.forall_mem_cons] at pos
    simp only [List.length_cons,List.sum_cons]
    have := ih pos.2
    omega

attribute [local irreducible] finiteSource signedMultiplicity in
theorem sound {b : Book} (valid : b.Valid) {μ : YoungDiagram}
    (t : Tableau (b.scheme.index.val+10) μ) (height : 7 ≤ μ.colLen 0) (wide : 3 ≤ μ.rowLen 0)
    {k n cap : ℕ} {v ys : List ℕ} {p : Plan}
    (rows : μ.rowLens = v++ys) (size : ys.sum = n) (bound : ∀ i ∈ ys, i ≤ cap)
    (pass : verify b k v cap n p = true) : Both (finiteSource b.scheme.index) μ := by
  induction k generalizing n cap v ys p with
  | zero => contradiction
  | succ k ih =>
    have pos : ∀ i ∈ ys, 0 < i := fun i hi => μ.pos_of_mem_rowLens i (by simp [rows,hi])
    have len := length_le pos
    cases p with
    | short =>
      have e := congrArg List.length rows
      rw [List.length_append,length_rowLens] at e
      rw [verify,decide_eq_true_eq] at pass
      omega
    | rank =>
      exact rank_sound valid.scheme (by simpa using (Fintype.card_congr t).symm)
        height wide rows size bound pass
    | rule q =>
      rw [verify,Bool.and_eq_true,decide_eq_true_eq] at pass
      rw [←pass.1]
      exact q.sound (by rw [pass.1];simpa using (Fintype.card_congr t).symm)
        rows size bound pass.2
    | route i => exact route_sound valid.routes t rows size pass
    | unit p =>
      rw [verify,Bool.and_eq_true,decide_eq_true_eq] at pass
      have empty : ys = [] := List.length_eq_zero_iff.mp (by omega)
      rw [empty,List.append_nil] at rows
      rw [←source_as_rows]
      exact Recipe.sound valid.library (by rw [rows];exact pass.2)
    | fork ps =>
      rw [verify,Bool.and_eq_true,decide_eq_true_eq] at pass
      cases ys with
      | nil => simp only [List.sum_nil] at size;omega
      | cons j ys =>
        rw [List.sum_cons] at size
        have order := μ.rowLens_sorted.pairwise
        rw [rows,List.pairwise_append,List.pairwise_cons] at order
        have fit : j ≤ min cap n := le_min (bound j List.mem_cons_self) (by omega)
        obtain ⟨p,hp⟩ := branches_ok pass.2 (pos j List.mem_cons_self) fit
        exact ih (v:=v++[j]) (ys:=ys) (by simpa using rows) (by omega) order.2.1.1 hp

#print axioms sound
end
end KiwiLean.S0047.FiniteCore.Prefix
