import Mathlib.Tactic.Eval
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

/-! Hartnell–Rall Problem 6.4. Exact unrestricted play on labelled vertices.
A base-(k+1) digit is zero for a free vertex, or one plus its assigned color. -/
namespace KiwiLean.Wave54_5

structure Board where
  order : ℕ
  adj : ℕ → ℕ → Bool

def clique (n : ℕ) : Board := ⟨n, fun x y => x != y⟩
def bipartite (n : ℕ) : Board :=
  ⟨2*n, fun x y => decide (x<n) != decide (y<n)⟩

def union (G H : Board) : Board := ⟨G.order+H.order, fun x y =>
  if x < G.order then y < G.order && G.adj x y
  else G.order ≤ y && H.adj (x-G.order) (y-G.order)⟩

private def digit (k board v : ℕ) := board / (k+1)^v % (k+1)

/-- Every color must dominate: every closed neighborhood sees each color. -/
private def dominates (G : Board) (k board : ℕ) :=
  (List.range G.order).all fun v => (List.range k).all fun c =>
    (List.range G.order).any fun w =>
      (v == w || G.adj v w) && digit k board w == c+1

-- Both players choose any blank vertex and any color. Alice needs one winning
-- continuation; Bob must have no move to a losing one. There are n plies.
private def moves (G : Board) (k board : ℕ) :=
  ((List.range G.order).filter fun v => digit k board v == 0).flatMap fun v =>
    (List.range k).map fun c => board+(c+1)*(k+1)^v

private def play (G : Board) (k : ℕ) : ℕ → Bool → ℕ → Bool
  | 0, _, board => dominates G k board
  | n+1, alice, board =>
    let step := play G k n (!alice)
    if alice then (moves G k board).any step else (moves G k board).all step

private def closedAtZero (G : Board) :=
  (Finset.range G.order).filter fun w => w = 0 ∨ G.adj 0 w = true

theorem palette_bound {G : Board} (hn : 0 < G.order) {k board : ℕ}
    (win : dominates G k board = true) : k ≤ (closedAtZero G).card := by
  have h := List.all_eq_true.mp win 0 (List.mem_range.mpr hn)
  have incl : (Finset.range k).image (·+1) ⊆
      (closedAtZero G).image (digit k board) := by
    intro c hc
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨w,hw,hh⟩ := List.any_eq_true.mp (List.all_eq_true.mp h i
      (List.mem_range.mpr (Finset.mem_range.mp hi)))
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hh
    exact Finset.mem_image.mpr ⟨w,Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (List.mem_range.mp hw), hh.1.imp Eq.symm id⟩,hh.2⟩
  have sz := (Finset.card_le_card incl).trans Finset.card_image_le
  simpa [Finset.card_image_of_injective _ (show Function.Injective (fun i : ℕ => i+1) from Nat.succ_injective)] using sz

/-- Maximum winning palette size. For every nonempty board the closed
neighborhood of vertex zero bounds every possible winning final coloring. -/
def number (G : Board) (alice : Bool) :=
  ((List.range (closedAtZero G).card).map (·+1)).foldl (fun best k =>
    if play G k G.order alice 0 then max best k else best) 0

private def C := clique 2
private def U := clique 3
private def V := bipartite 3

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Simple undirected positive-order graphs, with connectivity expressed by cuts. -/
def eligible (G : Board) := 0 < G.order ∧
  (∀ v : Fin G.order, G.adj v v = false) ∧
  (∀ u v : Fin G.order, G.adj u v = G.adj v u) ∧
  ∀ S : Finset (Fin G.order), S.Nonempty → S ≠ Finset.univ →
    ∃ u ∈ S, ∃ v ∉ S, G.adj u v = true

instance (G : Board) : Decidable (eligible G) := by unfold eligible; infer_instance

private theorem input_graphs : eligible C ∧ eligible U ∧ eligible V := by
  decide +kernel

-- A certificate layer lists positions from which the specified winner can
-- force the result. Binary search is used only for positive membership proofs.
private inductive Tree where
  | empty
  | node (left : Tree) (key : ℕ) (right : Tree)
deriving Inhabited, Lean.ToExpr

private def Tree.has : Tree → ℕ → Bool
  | .empty, _ => false
  | .node l x r, y => if y = x then true else if y < x then l.has y else r.has y

private def Tree.every (p : ℕ → Bool) : Tree → Bool
  | .empty => true
  | .node l x r => p x && l.every p && r.every p

private theorem Tree.sound {p : ℕ → Bool} {x : ℕ} (t : Tree)
    (h : t.every p = true) (hx : t.has x = true) : p x = true := by
  induction t with
  | empty => simp [Tree.has] at hx
  | node l y r il ir =>
    simp only [Tree.every, Bool.and_eq_true] at h
    simp only [Tree.has] at hx
    split at hx
    · subst x; exact h.1.1
    · split at hx
      · exact il h.1.2 hx
      · exact ir h.2 hx

private def sortedTree (xs : List ℕ) : ℕ → Tree
  | 0 => .empty
  | n+1 => match xs with
    | [] => .empty
    | _ :: _ =>
      let m := xs.length/2
      .node (sortedTree (xs.take m) n) xs[m]! (sortedTree (xs.drop (m+1)) n)

private def layer (xs : List ℕ) := sortedTree xs (xs.length.log2+1)

private def check (G : Board) (k : ℕ) (win : Bool) : List Tree → Bool → Tree → Bool
  | [], _, t => t.every fun x => dominates G k x == win
  | u :: us, alice, t =>
    t.every (fun x => if alice == win then (moves G k x).any u.has
      else (moves G k x).all u.has) && check G k win us (!alice) u

private theorem check_sound (G : Board) (k : ℕ) (win : Bool) (us : List Tree)
    (alice : Bool) (t : Tree) (x : ℕ) (hx : t.has x = true)
    (hc : check G k win us alice t = true) : play G k us.length alice x = win := by
  induction us generalizing alice t x with
  | nil => exact beq_iff_eq.mp (t.sound hc hx)
  | cons u us ih =>
    simp only [check, Bool.and_eq_true] at hc
    have hh := hc
    have step := t.sound hh.1 hx
    have next (y : ℕ) (hy : u.has y = true) := ih (!alice) u y hy hh.2
    cases alice <;> cases win
    · obtain ⟨y,hy,hw⟩ := List.any_eq_true.mp step
      exact List.all_eq_false.mpr ⟨y,hy,Bool.eq_false_iff.mp (next y hw)⟩
    · exact List.all_eq_true.mpr fun y hy => next y (List.all_eq_true.mp step y hy)
    · exact List.any_eq_false.mpr fun y hy => Bool.eq_false_iff.mp (next y (List.all_eq_true.mp step y hy))
    · obtain ⟨y,hy,hw⟩ := List.any_eq_true.mp step
      exact List.any_eq_true.mpr ⟨y,hy,next y hw⟩

-- Search proposes positions. Only the quoted finite search trees enter
-- the proof, where check_sound and kernel reduction verify them.
private def discover (G : Board) (k : ℕ) (win : Bool) : ℕ → Bool → List ℕ → List (List ℕ)
  | 0, _, _ => []
  | n+1, alice, xs =>
    let ys := ((xs.flatMap fun x =>
      let ms := moves G k x
      if alice == win then (ms.find? fun y => play G k n (!alice) y == win).toList
      else ms).eraseDups).mergeSort
    ys :: discover G k win n (!alice) ys

private def root : Tree := .node .empty 0 .empty

local macro "certify " g:term:arg k:term:arg a:term:arg w:term:arg : tactic => `(tactic|
  (let ls : List Tree := eval% (discover $g $k $w (Board.order $g) $a [0]).map layer
   have h := check_sound $g $k $w ls $a root 0 (by decide)
   exact h (by dsimp only [ls]; decide +kernel)))

private theorem c1A : play C 1 (Board.order C) true 0 = true := by
  certify C 1 true true
private theorem c1B : play C 1 (Board.order C) false 0 = true := by
  certify C 1 false true
private theorem c2A : play C 2 (Board.order C) true 0 = false := by
  certify C 2 true false
private theorem c2B : play C 2 (Board.order C) false 0 = true := by
  certify C 2 false true

private theorem c_numbers : number C true = 1 ∧ number C false = 2 := by
  simp [number, show (closedAtZero C).card = 2 by decide +kernel,
    show List.range 2 = [0, 1] by rfl, c1A, c1B, c2A, c2B]

private theorem u1A : play U 1 (Board.order U) true 0 = true := by
  certify U 1 true true
private theorem u1B : play U 1 (Board.order U) false 0 = true := by
  certify U 1 false true
private theorem u2A : play U 2 (Board.order U) true 0 = true := by
  certify U 2 true true
private theorem u2B : play U 2 (Board.order U) false 0 = true := by
  certify U 2 false true
private theorem u3A : play U 3 (Board.order U) true 0 = false := by
  certify U 3 true false
private theorem u3B : play U 3 (Board.order U) false 0 = false := by
  certify U 3 false false

private theorem u_numbers : number U true = 2 ∧ number U false = 2 := by
  simp [number, show (closedAtZero U).card = 3 by decide +kernel,
    show List.range 3 = [0, 1, 2] by rfl, u1A, u1B, u2A, u2B, u3A, u3B]

private theorem v1A : play V 1 (Board.order V) true 0 = true := by
  certify V 1 true true
private theorem v1B : play V 1 (Board.order V) false 0 = true := by
  certify V 1 false true
private theorem v2A : play V 2 (Board.order V) true 0 = true := by
  certify V 2 true true
private theorem v2B : play V 2 (Board.order V) false 0 = true := by
  certify V 2 false true
private theorem v3A : play V 3 (Board.order V) true 0 = false := by
  certify V 3 true false
private theorem v3B : play V 3 (Board.order V) false 0 = false := by
  certify V 3 false false
private theorem v4A : play V 4 (Board.order V) true 0 = false := by
  certify V 4 true false
private theorem v4B : play V 4 (Board.order V) false 0 = false := by
  certify V 4 false false

private theorem v_numbers : number V true = 2 ∧ number V false = 2 := by
  simp [number, show (closedAtZero V).card = 4 by decide +kernel,
    show List.range 4 = [0, 1, 2, 3] by rfl, v1A, v1B, v2A, v2B, v3A, v3B, v4A, v4B]

private theorem cu1A : play (union C U) 1 (Board.order (union C U)) true 0 = true := by
  certify (union C U) 1 true true
private theorem cu1B : play (union C U) 1 (Board.order (union C U)) false 0 = true := by
  certify (union C U) 1 false true
private theorem cu2A : play (union C U) 2 (Board.order (union C U)) true 0 = true := by
  certify (union C U) 2 true true
private theorem cu2B : play (union C U) 2 (Board.order (union C U)) false 0 = false := by
  certify (union C U) 2 false false

private theorem cu_numbers : number (union C U) true = 2 ∧ number (union C U) false = 1 := by
  simp [number, show (closedAtZero (union C U)).card = 2 by decide +kernel,
    show List.range 2 = [0, 1] by rfl, cu1A, cu1B, cu2A, cu2B]

private theorem cv1A : play (union C V) 1 (Board.order (union C V)) true 0 = true := by
  certify (union C V) 1 true true
private theorem cv1B : play (union C V) 1 (Board.order (union C V)) false 0 = true := by
  certify (union C V) 1 false true
private theorem cv2A : play (union C V) 2 (Board.order (union C V)) true 0 = false := by
  certify (union C V) 2 true false
private theorem cv2B : play (union C V) 2 (Board.order (union C V)) false 0 = true := by
  certify (union C V) 2 false true

private theorem cv_numbers : number (union C V) true = 1 ∧ number (union C V) false = 2 := by
  simp [number, show (closedAtZero (union C V)).card = 2 by decide +kernel,
    show List.range 2 = [0, 1] by rfl, cv1A, cv1B, cv2A, cv2B]

/-- Neither starter admits a function of the four component invariants,
even when both components are required to be connected. -/
theorem union_not_determined (starter : Bool) :
    ¬ ∃ f : ℕ → ℕ → ℕ → ℕ → ℕ, ∀ G H : Board, eligible G → eligible H →
      number (union G H) starter = f (number G true) (number G false)
        (number H true) (number H false) := by
  rintro ⟨f,h⟩
  obtain ⟨hc,hu,hv⟩ := input_graphs
  have h₁ := h C U hc hu
  have h₂ := h C V hc hv
  simp only [c_numbers.1,c_numbers.2,u_numbers.1,u_numbers.2] at h₁
  simp only [c_numbers.1,c_numbers.2,v_numbers.1,v_numbers.2] at h₂
  have he := h₁.trans h₂.symm
  cases starter
  · exact (by decide : (1 : ℕ) ≠ 2) (cu_numbers.2.symm.trans (he.trans cv_numbers.2))
  · exact (by decide : (2 : ℕ) ≠ 1) (cu_numbers.1.symm.trans (he.trans cv_numbers.1))

#print axioms palette_bound
#print axioms union_not_determined
end KiwiLean.Wave54_5
