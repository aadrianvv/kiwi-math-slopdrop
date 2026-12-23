import KiwiLean.R412.TagScan
import KiwiLean.R412.ConeDistance

/-! # Exact reconstruction of passing seam tags from Boolean adjacency

`TagScan.scan_exhaustive` chooses a shortest walk as a theorem witness. Here the
walk is not an input: `readTag` uses one deterministic predecessor rule and the
actual finite breadth-first distance table. It returns a result even on a bad
row. The returned counter counts all vertex and seam probes made after the
distance table has been filled. No trial over maps from source vertices to tags.
-/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.Recovery
open Markers Stretch.Cone Stretch.Cone.Run

variable {X E B : Type*}

/-- `find?` with the number of tested entries. -/
def seek (f : X → Bool) : List X → Option X × ℕ
  | [] => (none,0)
  | x :: xs => if f x then (some x,1) else
      let a := seek f xs
      (a.1,a.2+1)

theorem seek_value (f : X → Bool) (l : List X) : (seek f l).1 = l.find? f := by
  induction l with
  | nil => rfl
  | cons x l ih => cases h : f x <;> simp [seek,List.find?,h,ih]

theorem seek_bound (f : X → Bool) (l : List X) : (seek f l).2 ≤ l.length := by
  induction l with
  | nil => exact le_rfl
  | cons x l ih =>
    cases h : f x <;> simp [seek,h]
    omega

variable (M : Measurements X E B) (dist : X → X → ℕ) (D : ℕ)

def signAt (e : E) (x : X) := decide (dist x (M.probe e) < dist (M.mark e) (M.probe e))

def flagged (x y : X) (e : E) := decide (dist (M.mark e) x ≤ 100*D ∧
  dist (M.mark e) y ≤ 100*D ∧ signAt M dist e x ≠ signAt M dist e y)

def crossed (x y : X) (b : B) (l : List E) : B × ℕ :=
  let a := seek (flagged M dist D x y) l
  ((a.1.map fun e => M.sides e (signAt M dist e y)).getD b,a.2)

theorem crossed_value (x y : X) (b : B) (l : List E) :
    (crossed M dist D x y b l).1 = M.scan dist D x y b l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    change (crossed M dist D x y b (e::l)).1 =
      if dist (M.mark e) x ≤ 100*D ∧ dist (M.mark e) y ≤ 100*D ∧
          signAt M dist e x ≠ signAt M dist e y then M.sides e (signAt M dist e y)
      else M.scan dist D x y b l
    by_cases h : dist (M.mark e) x ≤ 100*D ∧ dist (M.mark e) y ≤ 100*D ∧
        signAt M dist e x ≠ signAt M dist e y
    · simp [crossed,seek,flagged,h]
    · simpa [crossed,seek,flagged,h] using ih

theorem crossed_bound (x y : X) (b : B) (l : List E) :
    (crossed M dist D x y b l).2 ≤ l.length := seek_bound _ _

variable [DecidableEq X] (g : Adj X) (vertices : List X) (base : X) (seams : List E)

def predecessor (x : X) := seek (fun y => g x y && decide (dist y base+1 = dist x base)) vertices

/-- Labels are evaluated on the way *out* of the recursion, so a marked
edge changes to its child's side, not its parent's side. -/
def climb (seed : B) : ℕ → X → B × ℕ
  | 0, _ => (seed,0)
  | t+1, x => if x = base then (seed,0) else
      let a := predecessor dist g vertices base x
      let y := a.1.getD x
      let z := climb seed t y
      let s := crossed M dist D y x z.1 seams
      (s.1, a.2 + z.2 + s.2)

theorem climb_bound (seed : B) (t : ℕ) (x : X) :
    (climb M dist D g vertices base seams seed t x).2 ≤ t * (vertices.length + seams.length) := by
  induction t generalizing x with
  | zero => simp [climb]
  | succ t ih =>
    by_cases hx : x = base
    · simp [climb,hx]
    let a := predecessor dist g vertices base x
    let y := a.1.getD x
    let z := climb M dist D g vertices base seams seed t y
    have ha : a.2 ≤ vertices.length := seek_bound _ _
    have hz : z.2 ≤ t * (vertices.length + seams.length) := ih y
    have hs := crossed_bound M dist D y x z.1 seams
    rw [climb,ite_eq_right hx,Nat.succ_mul]
    change a.2 + z.2 + (crossed M dist D y x z.1 seams).2 ≤ _
    omega

variable {g vertices dist} {G : SimpleGraph X}

omit [DecidableEq X] in
theorem predecessor_found (hg : Represents g G) (hl : ∀ x, x ∈ vertices)
    {x : X} (reach : G.Reachable x base) (hx : x ≠ base) :
    let y := (predecessor G.dist g vertices base x).1.getD x
    G.Adj x y ∧ G.dist y base+1 = G.dist x base := by
  let f (y : X) := g x y && decide (G.dist y base+1 = G.dist x base)
  obtain ⟨y,hy,_,hdy⟩ := walk_parent reach hx
  have hy' : f y = true := by simp [f,(hg x y).mpr hy,hdy]
  have hs : vertices.find? f ≠ none := fun h => (List.find?_eq_none.mp h y (hl y)) hy'
  cases he : vertices.find? f with
  | none => exact (hs he).elim
  | some z =>
    have hz : f z = true := List.find?_some he
    obtain ⟨ha,hd⟩ := Bool.and_eq_true_iff.mp hz
    have hpar : (predecessor G.dist g vertices base x).1 = some z :=
      (seek_value f vertices).trans he
    simpa [hpar] using (show G.Adj x z ∧ G.dist z base+1 = G.dist x base from
      ⟨(hg _ _).mp ha,of_decide_eq_true hd⟩)

/-- Every passing true tag is reproduced, without choosing walks or inspecting
any geometric interpolation. Wrong inputs need not pass. -/
theorem climb_exact (hg : Represents g G) (hc : G.Connected) (hl : ∀ x, x ∈ vertices)
    (he : ∀ e, e ∈ seams) {tag : X → B} (ht : M.Passes G D tag) (t : ℕ) (x : X)
    (htr : G.dist x base ≤ t) :
    (climb M G.dist D g vertices base seams (tag base) t x).1 = tag x := by
  induction t generalizing x with
  | zero =>
    by_cases hx : x = base
    · subst x
      rfl
    obtain ⟨_,_,_,hh⟩ := walk_parent (hc x base) hx
    omega
  | succ t ih =>
    by_cases hx : x = base
    · subst x
      simp [climb]
    let y := (predecessor G.dist g vertices base x).1.getD x
    obtain ⟨ha,hd⟩ := predecessor_found base hg hl (hc x base) hx
    change G.Adj x y at ha
    change G.dist y base+1 = G.dist x base at hd
    have hz := ih y (by omega)
    have hstep : M.scan G.dist D y x (tag y) seams = tag x :=
      M.label_correct ht he (.cons ha.symm .nil)
    rw [climb,ite_eq_right hx]
    change (crossed M G.dist D y x _ seams).1 = _
    rw [crossed_value,hz]
    exact hstep

/-- Concrete BFS distance table; the argument order of `rank` is root, point. -/
def distances [Fintype X] (g : Adj X) (x y : X) : ℕ := rank g y x

/-- This program accepts no hidden paths, distances, or per-vertex colours. -/
def readTag [Fintype X] (g : Adj X) (vertices : List X) (o : X) (seed : B)
    (M : Measurements X E B) (D : ℕ) (seams : List E) (x : X) :=
  climb M (distances g) D g vertices o seams seed (Fintype.card X) x

theorem readTag_exact [Fintype X] (hg : Represents g G) (hc : G.Connected)
    (hl : ∀ x, x ∈ vertices) (he : ∀ e, e ∈ seams) {tag : X → B} (ht : M.Passes G D tag)
    (x : X) : (readTag g vertices base (tag base) M D seams x).1 = tag x := by
  have hh : distances g = G.dist := funext fun _ => funext fun _ => hg.dist_eq _ _
  rw [readTag,hh]
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist x base
  exact climb_exact M D base seams hg hc hl he ht _ _
    (hp ▸ (p.isPath_of_length_eq_dist hp).length_lt.le)

theorem readTag_probes [Fintype X] (g : Adj X) (vertices : List X) (o : X)
    (seed : B) (x : X) : (readTag g vertices o seed M D seams x).2 ≤
    Fintype.card X * (vertices.length + seams.length) := climb_bound ..

#print axioms readTag_exact
#print axioms readTag_probes
end KiwiLean.R412.Routing.Diagram.Search.Recovery
