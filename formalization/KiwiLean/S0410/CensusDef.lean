module

public import KiwiLean.S0410.Masks

@[expose] public section

namespace KiwiLean.S0410

def midpointBad (a b c d : ℕ) : Bool :=
  fastProfile4 a b c d 8 == 10 &&
  fastProfile4 a b c d 6 == 23 &&
  fastProfile4 a b c d 5 == 21 &&
  fastProfile4 a b c d 7 == 18

def censusD (a b c : ℕ) : Bool :=
  (List.range (54-c)).all (fun dd => !midpointBad a b c (c+1+dd))

def censusC (a b : ℕ) : Bool :=
  (List.range (53-b)).all (fun dc => censusD a b (b+1+dc))

def censusB (a : ℕ) : Bool :=
  (List.range (52-a)).all (fun db => censusC a (a+1+db))

def census : Bool := (List.range 52).all censusB

end KiwiLean.S0410
