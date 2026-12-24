import Init

/-!
For the direct band in §4 of the large-index proof, assign the path and the
paired arm cells on the *same* columns, after making the staircase reserves.
The order of the columns is arbitrary, so an input may already have been
reordered by free height. The last theorem uses the original order and the
first-eight test in `ShortTail.Greedy.bigPairRoom`.

This is the integer allocation step. Realizing the complement in the marked
orbit and inducing the two signed constituents are separate steps.
-/
namespace KiwiLean.S0047.DirectBand

structure Column where
  free : Nat
  reserve : Nat

def Column.height (c : Column) := c.free + c.reserve

structure Load where
  column : Column
  path : Nat
  pairs : Nat
  triangle : Nat

def Load.band (x : Load) := x.path + 2 * x.pairs

def Load.Valid (d : Nat) (x : Load) : Prop :=
  x.path ≤ d ∧ (0 < x.pairs → x.path = d) ∧
  x.column.reserve ≤ x.triangle ∧ x.band + x.triangle = x.column.height

/-- All assignments are exact, including the attachment window and individual
column heights. A pair always sits on a full path column. -/
structure Schedule (d q K r N : Nat) (cs : List Column) (xs : List Load) : Prop where
  columns : xs.map Load.column = cs
  valid : ∀ x ∈ xs, x.Valid d
  window : ∀ x ∈ xs.drop q, x.pairs = 0
  path : (xs.map Load.path).sum = K
  pairs : (xs.map Load.pairs).sum = r
  band : (xs.map Load.band).sum = K + 2 * r
  triangle : (xs.map Load.triangle).sum = N

def pathRoom (d : Nat) (cs : List Column) :=
  (cs.map fun c => min d c.free).sum

def pairRoom (d q : Nat) (cs : List Column) :=
  ((cs.take q).map fun c => (c.free - d) / 2).sum

private theorem room_bound (d j : Nat) (cs : List Column) :
    pathRoom d cs + 2 * pairRoom d j cs ≤ (cs.map Column.height).sum := by
  induction cs generalizing j with
  | nil => simp [pathRoom, pairRoom]
  | cons a as hi =>
    have ub := hi (j-1)
    change min d a.free + pathRoom d as + 2 * pairRoom d j (a :: as) ≤
      a.free + a.reserve + (as.map Column.height).sum
    cases j with
    | zero => simp [pairRoom] at ub ⊢; omega
    | succ j =>
      change min d a.free + pathRoom d as + 2 * ((a.free-d)/2 + pairRoom d j as) ≤ _
      simp only [Nat.succ_sub_one] at ub
      omega

/-- Saturating the path greedily works even if the free heights are unsorted.
The budget d*q guarantees that no attachment column can be starved. -/
theorem allocate {d q K r N : Nat} {cs : List Column}
    (area : (cs.map Column.height).sum = N + K + 2*r)
    (budget : d*q ≤ K) (hp : K ≤ pathRoom d cs) (ha : r ≤ pairRoom d q cs) :
    ∃ xs, Schedule d q K r N cs xs := by
  induction cs generalizing q K r N with
  | nil =>
    simp [pathRoom] at hp
    simp [pairRoom] at ha
    simp at area
    have hn : N = 0 := by omega
    exact ⟨[], by constructor <;> simp [hp, ha, hn]⟩
  | cons c cs ih =>
    let p := min K (min d c.free)
    let b := if q = 0 then 0 else min r ((c.free - d) / 2)
    have ps : p ≤ d ∧ p ≤ K ∧ p ≤ c.free := by unfold p; omega
    have bs : b ≤ r ∧ b ≤ (c.free - d) / 2 := by unfold b; split <;> omega
    have fits : p + 2*b ≤ c.free := by omega
    have full : 0 < b → p = d := by
      intro h
      cases q with
      | zero => simp [b] at h
      | succ q =>
        rw [Nat.mul_succ] at budget
        unfold p
        omega
    have budget' : d*(q-1) ≤ K-p := by
      cases q with
      | zero => simp
      | succ q => rw [Nat.mul_succ] at budget; simp only [Nat.succ_sub_one]; omega
    have hp' : K-p ≤ pathRoom d cs := by
      change K ≤ min d c.free + pathRoom d cs at hp
      unfold p
      omega
    have ha' : r-b ≤ pairRoom d (q-1) cs := by
      cases q with
      | zero => simp [pairRoom] at ha; omega
      | succ q =>
        change r ≤ (c.free - d) / 2 + pairRoom d q cs at ha
        simp only [b, Nat.succ_ne_zero, ite_false, Nat.succ_sub_one]
        omega
    let t := c.height - (p + 2*b)
    have ht : c.reserve ≤ t ∧ p + 2*b + t = c.height := by
      unfold t Column.height
      omega
    have enough := room_bound d (q-1) cs
    simp only [List.map_cons, List.sum_cons] at area
    have area' : (cs.map Column.height).sum = N-t + (K-p) + 2*(r-b) := by omega
    obtain ⟨xs, s⟩ := ih area' budget' hp' ha'
    let x : Load := ⟨c,p,b,t⟩
    refine ⟨x :: xs, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [x, s.columns]
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨ps.1, full, ht.1, ht.2⟩
      · exact s.valid y hy
    · cases q with
      | zero =>
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · simp [x,b]
        · exact s.window y hy
      | succ q => exact s.window
    · change p + (xs.map Load.path).sum = K
      rw [s.path]; omega
    · change b + (xs.map Load.pairs).sum = r
      rw [s.pairs]; omega
    · change p + 2*b + (xs.map Load.band).sum = K + 2*r
      rw [s.band]; omega
    · change t + (xs.map Load.triangle).sum = N
      rw [s.triangle]; omega

/-- Row lengths of the diagram obtained by sorting and dropping zeros. -/
def row (i : Nat) (hs : List Nat) := hs.countP fun h => decide (i < h)

/-- The three row tests of `Cut.RegularCyclicShape` on column lists. -/
def Regular (k : Nat) (hs : List Nat) : Prop :=
  1 ≤ row 2 hs ∧ 2 ≤ row 0 hs ∧ (2 ≤ row 1 hs ∨ row 0 hs ≠ k)

private theorem row_le {α : Type} {xs : List α} {f g : α → Nat} {i j : Nat}
    (h : ∀ x ∈ xs, i < f x → j < g x) :
    row i (xs.map f) ≤ row j (xs.map g) := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have e := h x (by simp)
    have b := ih (fun y hy => h y (by simp [hy]))
    simp only [row, List.map_cons, List.countP_cons, decide_eq_true_eq] at b ⊢
    split <;> split <;> omega

private theorem tall_of_area {hs : List Nat} (h : 2 * hs.length < hs.sum) :
    1 ≤ row 2 hs := by
  suffices ∃ x ∈ hs, 2 < x by
    simpa [row, List.countP_pos_iff] using this
  apply Classical.byContradiction
  intro no
  have ub : hs.sum ≤ 2 * hs.length := by
    clear h
    induction hs with
    | nil => simp
    | cons x xs ih =>
      have xle : x ≤ 2 := Nat.le_of_not_gt (fun e => no ⟨x, by simp, e⟩)
      have := ih (fun ⟨y,hy,ey⟩ => no ⟨y, by simp [hy], ey⟩)
      simp only [List.sum_cons, List.length_cons]
      omega
  omega

private theorem hook_bound (H : Nat) (hs : List Nat) (ub : ∀ h ∈ hs, h ≤ H) :
    hs.sum ≤ row 0 hs + (H-1) * row 1 hs := by
  induction hs with
  | nil => simp [row]
  | cons x xs ih =>
    have hx := ub x (by simp)
    have hi := ih (fun y hy => ub y (by simp [hy]))
    simp only [row, List.sum_cons, List.countP_cons, decide_eq_true_eq, Nat.mul_add] at hi ⊢
    split <;> split <;> simp only [Nat.mul_zero, Nat.mul_one] <;> omega

/-- The flexible-reserve tests give a regular triangle, including when
the height cap is used to rule out both exceptional hooks. -/
theorem Schedule.regular {d q K r N k : Nat} {cs : List Column} {xs : List Load}
    (s : Schedule d q K r N cs xs) (hk : 1 ≤ k) (hn : k < N)
    (tall : 2 * cs.length < N ∨ 1 ≤ row 2 (cs.map Column.reserve))
    (wide : 2 ≤ row 1 (cs.map Column.reserve) ∨ ∀ c ∈ cs, c.height ≤ N-k) :
    Regular k (xs.map Load.triangle) := by
  have res (i) : row i (cs.map Column.reserve) ≤ row i (xs.map Load.triangle) := by
    rw [← s.columns, List.map_map]
    exact row_le fun x hx h => Nat.lt_of_lt_of_le h (s.valid _ hx).2.2.1
  constructor
  · rcases tall with h | h
    · apply tall_of_area
      rw [← s.columns, List.length_map] at h
      rw [List.length_map, s.triangle]
      exact h
    · exact Nat.le_trans h (res 2)
  have imp : 2 ≤ row 1 (xs.map Load.triangle) ∨ k < row 0 (xs.map Load.triangle) := by
    rcases wide with h | h
    · exact Or.inl (Nat.le_trans h (res 1))
    by_cases sq : 2 ≤ row 1 (xs.map Load.triangle)
    · exact Or.inl sq
    right
    have H := hook_bound (N-k) (xs.map Load.triangle) (by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
      have e := (s.valid x hx).2.2.2
      have z := h x.column (by rw [← s.columns]; exact List.mem_map.mpr ⟨x,hx,rfl⟩)
      omega)
    rw [s.triangle] at H
    have hm := Nat.mul_le_mul_left (N-k-1)
      (show row 1 (xs.map Load.triangle) ≤ 1 by omega)
    rw [Nat.mul_one] at hm
    omega
  have mono : row 1 (xs.map Load.triangle) ≤ row 0 (xs.map Load.triangle) :=
    row_le fun _ _ h => by omega
  omega

def reserved (h₁ h₂ : Nat) (tail : List Nat) : List Column :=
  ⟨h₁-3,3⟩ :: ⟨h₂-2,2⟩ :: tail.map (fun h => ⟨h,0⟩)

def triangular (m : Nat) := m * (m+1) / 2

private theorem next (m : Nat) : triangular (m+1) = triangular m + (m+1) := by
  unfold triangular
  rw [Nat.succ_mul, Nat.mul_succ]
  omega

/-- At every large index, the complementary eight-column test suffices to
charge the entire band while leaving a regular staircase target. -/
theorem eight_columns {m r h₁ h₂ : Nat} {tail : List Nat} (hm : 22 ≤ m)
    (one : 3 ≤ h₁) (two : 2 ≤ h₂)
    (area : (h₁ :: h₂ :: tail).sum = triangular m + 2*r)
    (four : 2*m+4 ≤ ((h₁ :: h₂ :: tail).map (min 4)).sum)
    (room : r ≤ (((h₁-3) :: (h₂-2) :: tail.take 6).map fun h => (h-4)/2).sum) :
    ∃ xs, Schedule 4 8 (2*m-1) r (triangular (m-2)) (reserved h₁ h₂ tail) xs ∧
      (xs.map fun x => x.band + x.triangle) = h₁ :: h₂ :: tail ∧
      Regular (m-2) (xs.map Load.triangle) := by
  let cs := reserved h₁ h₂ tail
  have E : cs.map Column.height = h₁ :: h₂ :: tail := by
    simp [cs, reserved, List.map_map, Function.comp_def, Column.height,
      Nat.sub_add_cancel one, Nat.sub_add_cancel two]
  have A : (cs.map Column.height).sum = triangular (m-2) + (2*m-1) + 2*r := by
    rw [E, area]
    have x := next (m-2)
    have y := next (m-1)
    rw [show m-2+1=m-1 by omega] at x
    rw [show m-1+1=m by omega] at y
    omega
  have P : 2*m-1 ≤ pathRoom 4 cs := by
    simp only [pathRoom, cs, reserved, List.map_cons, List.map_map, Function.comp_def,
      List.sum_cons] at four ⊢
    change 2*m-1 ≤ min 4 (h₁-3) + (min 4 (h₂-2) + (tail.map (min 4)).sum)
    omega
  have R : r ≤ pairRoom 4 8 cs := by
    simpa only [pairRoom, cs, reserved, List.take_succ_cons, ← List.map_take,
      List.map_cons, List.map_map, Function.comp_def] using room
  obtain ⟨xs,s⟩ := allocate A (by omega : 4*8 ≤ 2*m-1) P R
  refine ⟨xs,s,?_,?_⟩
  · rw [← E, ← s.columns, List.map_map]
    exact List.map_congr_left fun x hx => (s.valid x hx).2.2.2
  · apply s.regular (by omega)
    · unfold triangular
      have hb := Nat.mul_le_mul_left (m-2) (show 4 ≤ m-2+1 by omega)
      omega
    · right
      simp [cs, reserved, row]
    · left
      simp [cs, reserved, row]

#print axioms eight_columns

end KiwiLean.S0047.DirectBand
