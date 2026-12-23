module

public import KiwiLean.S0410.Masks

@[expose] public section

namespace KiwiLean.S0410

def quartetDivides (a b c d : ℕ) (t : Triple) : Bool :=
  [facet a, facet b, facet c, facet d].any (fun s => t.leq s)

def quartetCovers (q a b c d : ℕ) : Bool :=
  (triples q).all (quartetDivides a b c d)

theorem quartetCovers_iff (q a b c d : ℕ) :
    quartetCovers q a b c d = true ↔
      quartetProfile (facet a) (facet b) (facet c) (facet d) q = (triples q).length := by
  rw [quartetProfile, listProfile_eq_countP, List.countP_eq_length]
  exact List.all_eq_true

def midpointBad (a b c d : ℕ) : Bool :=
  quartetCovers 5 a b c d &&
  fastProfile4 a b c d 7 == 18 &&
  fastProfile4 a b c d 8 == 10 &&
  fastProfile4 a b c d 6 == 23

def censusD (a b c : ℕ) : Bool :=
  (List.range (54-c)).all (fun dd => !midpointBad a b c (c+1+dd))

def censusC (a b : ℕ) : Bool :=
  (List.range (53-b)).all (fun dc => censusD a b (b+1+dc))

def censusCRange (a lo hi : ℕ) : Bool :=
  (List.range (hi-lo)).all (fun db => censusC a (lo+db))

def censusB (a : ℕ) : Bool :=
  censusCRange a (a+1) 53

def census : Bool := (List.range 52).all censusB

theorem censusD_eq_true_iff (a b c : ℕ) :
    censusD a b c = true ↔ ∀ d, c < d → d < 55 → midpointBad a b c d = false := by
  simp only [censusD, List.all_eq_true, List.mem_range, Bool.not_eq_true']
  constructor
  · intro h d hcd hd
    have h' := h (d - (c + 1)) (by omega)
    rwa [show c + 1 + (d - (c + 1)) = d by omega] at h'
  · intro h dd hdd
    rw [h (c + 1 + dd) (by omega) (by omega)]

theorem censusC_eq_true_iff (a b : ℕ) :
    censusC a b = true ↔ ∀ c, b < c → c < 54 → censusD a b c = true := by
  simp only [censusC, List.all_eq_true, List.mem_range]
  constructor
  · intro h c hbc hc
    have h' := h (c - (b + 1)) (by omega)
    rwa [show b + 1 + (c - (b + 1)) = c by omega] at h'
  · intro h dc hdc
    exact h (b + 1 + dc) (by omega) (by omega)

theorem censusCRange_eq_true_iff (a lo hi : ℕ) :
    censusCRange a lo hi = true ↔ ∀ b, lo ≤ b → b < hi → censusC a b = true := by
  simp only [censusCRange, List.all_eq_true, List.mem_range]
  constructor
  · intro h b hlo bhi
    have h' := h (b - lo) (by omega)
    rwa [show lo + (b - lo) = b by omega] at h'
  · intro h db hdb
    exact h (lo + db) (by omega) (by omega)

theorem midpointBad_correct (a b c d : ℕ)
    (ha : a < 55) (hb : b < 55) (hc : c < 55) (hd : d < 55)
    (h : midpointBad a b c d = true) :
    quartetProfile (facet a) (facet b) (facet c) (facet d) 5 = 21 ∧
    quartetProfile (facet a) (facet b) (facet c) (facet d) 7 = 18 ∧
    quartetProfile (facet a) (facet b) (facet c) (facet d) 8 = 10 ∧
    quartetProfile (facet a) (facet b) (facet c) (facet d) 6 = 23 := by
  simp only [midpointBad, Bool.and_eq_true, beq_iff_eq] at h
  have h₅ := (quartetCovers_iff 5 a b c d).mp h.1.1.1
  have h₇ := h.1.1.2
  have h₈ := h.1.2
  have h₆ := h.2
  rw [show (triples 5).length = 21 by decide +kernel] at h₅
  rw [fastProfile4_eq a b c d 7 (by decide) (by decide) ha hb hc hd] at h₇
  rw [fastProfile4_eq a b c d 8 (by decide) (by decide) ha hb hc hd] at h₈
  rw [fastProfile4_eq a b c d 6 (by decide) (by decide) ha hb hc hd] at h₆
  exact ⟨h₅, h₇, h₈, h₆⟩

end KiwiLean.S0410
