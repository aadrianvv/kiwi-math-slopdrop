import KiwiLean.R412.SeamTags

/-!
# R412 §2: finite recovery from the observable data

Given a table of unweighted graph distances and a seam list, scan it
on each step of any path from a common seed. Each scan stops at the
first flag. Trying the possible labels at the seed captures every
passing labeling. Shortest paths require fewer than n scans per vertex.
-/

set_option autoImplicit false

namespace KiwiLean.R412.Markers.Measurements

variable {X E B : Type*} {G : SimpleGraph X} {D : ℕ} {x y : X}
    (M : Measurements X E B)

def scan (d : X → X → ℕ) (D : ℕ) (x y : X) (b : B) : List E → B
  | [] => b
  | e :: l =>
    let s (u : X) := decide (d u (M.probe e) < d (M.mark e) (M.probe e))
    if d (M.mark e) x ≤ 100*D ∧ d (M.mark e) y ≤ 100*D ∧ s x ≠ s y
    then M.sides e (s y) else scan d D x y b l

def label (d : X → X → ℕ) (D : ℕ) (l : List E) :
    {x y : X} → G.Walk x y → B → B
  | _, _, .nil, b => b
  | x, _, .cons (v := v) _ w, b => label d D l w (M.scan d D x v b l)

private theorem scan_cases (G : SimpleGraph X) (D : ℕ) (x y : X) (b : B) (l : List E) :
    (M.scan G.dist D x y b l = b ∧ ∀ e ∈ l, ¬M.flag G D e x y) ∨
    ∃ e, M.flag G D e x y ∧ M.scan G.dist D x y b l = M.sides e (M.sign G e y) := by
  induction l with
  | nil => exact .inl ⟨rfl,by simp⟩
  | cons e l ih =>
    have hflag : M.flag G (D : ℝ) e x y ↔
        G.dist (M.mark e) x ≤ 100*D ∧ G.dist (M.mark e) y ≤ 100*D ∧
          M.sign G e x ≠ M.sign G e y := by
      unfold flag collar gd
      norm_cast
    rw [scan]
    by_cases h : M.flag G D e x y
    · exact .inr ⟨e,h,ite_eq_left (hflag.mp h)⟩
    have hno := mt hflag.mpr h
    unfold sign at hno
    simp only [hno,↓reduceIte]
    rcases ih with ⟨h₁,h₂⟩|hh
    · exact .inl ⟨h₁,by simpa using And.intro h h₂⟩
    · exact .inr hh

theorem label_correct {tag : X → B} (ht : M.Passes G D tag) {l : List E}
    (hl : ∀ e, e ∈ l) (w : G.Walk x y) : M.label G.dist D l w (tag x) = tag y := by
  induction w with
  | nil => rfl
  | @cons u v z huv _ ih =>
    have hh : M.scan G.dist D u v (tag u) l = tag v := by
      rcases M.scan_cases G D u v (tag u) l with ⟨he,hf⟩|⟨e,hf,he⟩
      · exact he.trans ((ht _ _ huv).1 fun ⟨e,he'⟩ => hf e (hl e) he')
      · exact he.trans ((ht _ _ huv).2 e hf).2.symm
    rw [label,hh]
    exact ih

/-- Try one label per cluster at the seed, rejecting failed tests. The
resulting family contains every geometrically valid modified labeling. -/
theorem scan_exhaustive [Fintype X] (h : G.Connected) (D : ℕ) {l : List E}
    (hl : ∀ e, e ∈ l) (x : X) :
    ∃ w : ∀ y, G.Walk x y,
      (∀ y, (w y).length < Fintype.card X) ∧
      ∀ tag, M.Passes G D tag → ∃ b, tag = fun y => M.label G.dist D l (w y) b := by
  choose w hw using h.exists_walk_length_eq_dist x
  exact ⟨w,fun y => ((w y).isPath_of_length_eq_dist (hw y)).length_lt,
    fun tag ht => ⟨tag x,funext fun y => (M.label_correct ht hl (w y)).symm⟩⟩

end KiwiLean.R412.Markers.Measurements
