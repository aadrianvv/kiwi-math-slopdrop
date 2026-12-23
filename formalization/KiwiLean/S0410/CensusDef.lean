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

def censusB (a : ℕ) : Bool :=
  (List.range (52-a)).all (fun db => censusC a (a+1+db))

def census : Bool := (List.range 52).all censusB

end KiwiLean.S0410
