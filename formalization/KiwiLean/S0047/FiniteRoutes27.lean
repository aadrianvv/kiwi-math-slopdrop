import KiwiLean.S0047.FiniteRouteAtoms27

/-! Column patterns restored from earlier source degrees at degree 27. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem routeMove27x0 : ([5,4,3,2,1]++[3,2,1]).Perm [8,6,4,2,1] ∨ ShortTurn ([5,4,3,2,1]++[3,2,1]) [8,6,4,2,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove27x1 : ([8,6,4,2,1]++[3,2,1]).Perm [8,6,4,3,2,2,1,1] ∨ ShortTurn ([8,6,4,2,1]++[3,2,1]) [8,6,4,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route27x0 : Reach 17 [6,6] := by
  have H0 := Route.step (v:=[8,6,4,2,1]) (y:=[6]) (Route.start 5)
    routeAtom321x6 routeMove27x0 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,4,3,2,2,1,1]) (y:=[6,6]) H0
    routeAtom321x6 routeMove27x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove27x2 : ([6,4,3,2,1,1]++[4,2]).Perm [8,6,4,3,1,1] ∨ ShortTurn ([6,4,3,2,1,1]++[4,2]) [8,6,4,3,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove27x3 : ([8,6,4,3,1,1]++[2,2]).Perm [8,6,4,3,2,2,1,1] ∨ ShortTurn ([8,6,4,3,1,1]++[2,2]) [8,6,4,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route27x1 : Reach 17 [4,3,3] := by
  have H0 := Route.step (v:=[8,6,4,3,1,1]) (y:=[3,3]) (Route.start 7)
    routeAtom42x33 routeMove27x2 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,4,3,2,2,1,1]) (y:=[4,3,3]) H0
    routeAtom22x4 routeMove27x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove27x4 : ([6,4,2,2,1,1]++[4,3]).Perm [8,6,4,3,1,1] ∨ ShortTurn ([6,4,2,2,1,1]++[4,3]) [8,6,4,3,1,1] :=
  Or.inr (by decide +kernel)

private theorem route27x2 : Reach 17 [4,4,3] := by
  have H0 := Route.step (v:=[8,6,4,3,1,1]) (y:=[4,3]) (Route.start 6)
    routeAtom43x43 routeMove27x4 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,4,3,2,2,1,1]) (y:=[4,4,3]) H0
    routeAtom22x4 routeMove27x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route27x3 : Reach 17 [6,3,3] := by
  have H0 := Route.step (v:=[8,6,4,2,1]) (y:=[6]) (Route.start 5)
    routeAtom321x6 routeMove27x0 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,4,3,2,2,1,1]) (y:=[6,3,3]) H0
    routeAtom321x33 routeMove27x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route27x4 : Reach 17 [6,4,2] := by
  have H0 := Route.step (v:=[8,6,4,2,1]) (y:=[6]) (Route.start 5)
    routeAtom321x6 routeMove27x0 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,4,3,2,2,1,1]) (y:=[6,4,2]) H0
    routeAtom321x42 routeMove27x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route27x5 : Reach 17 [6,5,1] := by
  have H0 := Route.step (v:=[8,6,4,2,1]) (y:=[6]) (Route.start 5)
    routeAtom321x6 routeMove27x0 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,4,3,2,2,1,1]) (y:=[6,5,1]) H0
    routeAtom321x51 routeMove27x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove27x5 : ([7,5,4,3,2,1,1]++[2]).Perm [8,6,4,3,2,1,1] ∨ ShortTurn ([7,5,4,3,2,1,1]++[2]) [8,6,4,3,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove27x6 : ([8,6,4,3,2,1,1]++[2]).Perm [8,6,4,3,2,2,1,1] ∨ ShortTurn ([8,6,4,3,2,1,1]++[2]) [8,6,4,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route27x6 : Reach 17 [1,1,1,1] := by
  have H0 := Route.step (v:=[8,6,4,3,2,1,1]) (y:=[1,1]) (Route.start 13)
    routeAtom2x11 routeMove27x5 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,4,3,2,2,1,1]) (y:=[1,1,1,1]) H0
    routeAtom2x11 routeMove27x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove27x7 : ([6,5,3,2,2,1]++[3,1]).Perm [8,6,4,2,2,1] ∨ ShortTurn ([6,5,3,2,2,1]++[3,1]) [8,6,4,2,2,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove27x8 : ([8,6,4,2,2,1]++[3,1]).Perm [8,6,4,3,2,2,1,1] ∨ ShortTurn ([8,6,4,2,2,1]++[3,1]) [8,6,4,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route27x7 : Reach 17 [2,2,2,2] := by
  have H0 := Route.step (v:=[8,6,4,2,2,1]) (y:=[2,2]) (Route.start 9)
    routeAtom31x22 routeMove27x7 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,4,3,2,2,1,1]) (y:=[2,2,2,2]) H0
    routeAtom31x22 routeMove27x8 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route27x8 : Reach 17 [3,2,2,1] := by
  have H0 := Route.step (v:=[8,6,4,2,2,1]) (y:=[2,2]) (Route.start 9)
    routeAtom31x22 routeMove27x7 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,4,3,2,2,1,1]) (y:=[3,2,2,1]) H0
    routeAtom31x31 routeMove27x8 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route27x9 : Reach 17 [3,3,1,1] := by
  have H0 := Route.step (v:=[8,6,4,2,2,1]) (y:=[3,1]) (Route.start 9)
    routeAtom31x31 routeMove27x7 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,4,3,2,2,1,1]) (y:=[3,3,1,1]) H0
    routeAtom31x31 routeMove27x8 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove27x9 : ([6,4,3,2,1,1]++[3,2]).Perm [8,6,4,2,1,1] ∨ ShortTurn ([6,4,3,2,1,1]++[3,2]) [8,6,4,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove27x10 : ([8,6,4,2,1,1]++[3,2]).Perm [8,6,4,3,2,2,1,1] ∨ ShortTurn ([8,6,4,2,1,1]++[3,2]) [8,6,4,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route27x10 : Reach 17 [3,3,2,2] := by
  have H0 := Route.step (v:=[8,6,4,2,1,1]) (y:=[3,2]) (Route.start 7)
    routeAtom32x32 routeMove27x9 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,4,3,2,2,1,1]) (y:=[3,3,2,2]) H0
    routeAtom32x32 routeMove27x10 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove27x11 : ([6,4,3,2,1,1]++[5,2]).Perm [8,6,4,3,2,1] ∨ ShortTurn ([6,4,3,2,1,1]++[5,2]) [8,6,4,3,2,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove27x12 : ([8,6,4,3,2,1]++[2,1]).Perm [8,6,4,3,2,2,1,1] ∨ ShortTurn ([8,6,4,3,2,1]++[2,1]) [8,6,4,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route27x11 : Reach 17 [3,3,3,1] := by
  have H0 := Route.step (v:=[8,6,4,3,2,1]) (y:=[3,3,1]) (Route.start 7)
    routeAtom52x331 routeMove27x11 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,4,3,2,2,1,1]) (y:=[3,3,3,1]) H0
    routeAtom21x3 routeMove27x12 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route27x12 : Reach 17 [4,3,2,1] := by
  have H0 := Route.step (v:=[8,6,4,2,1,1]) (y:=[3,2]) (Route.start 7)
    routeAtom32x32 routeMove27x9 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,4,3,2,2,1,1]) (y:=[4,3,2,1]) H0
    routeAtom32x41 routeMove27x10 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route27x13 : Reach 17 [4,4,1,1] := by
  have H0 := Route.step (v:=[8,6,4,2,1,1]) (y:=[4,1]) (Route.start 7)
    routeAtom32x41 routeMove27x9 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,4,3,2,2,1,1]) (y:=[4,4,1,1]) H0
    routeAtom32x41 routeMove27x10 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove27x13 : ([6,4,2,2,1,1]++[3,3]).Perm [8,6,4,2,1,1] ∨ ShortTurn ([6,4,2,2,1,1]++[3,3]) [8,6,4,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem route27x14 : Reach 17 [3,3,3,2] := by
  have H0 := Route.step (v:=[8,6,4,2,1,1]) (y:=[3,3]) (Route.start 6)
    routeAtom33x33 routeMove27x13 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,4,3,2,2,1,1]) (y:=[3,3,3,2]) H0
    routeAtom32x32 routeMove27x10 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route27x15 : Reach 17 [4,3,2,2] := by
  have H0 := Route.step (v:=[8,6,4,3,1,1]) (y:=[4,3]) (Route.start 6)
    routeAtom43x43 routeMove27x4 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,4,3,2,2,1,1]) (y:=[4,3,2,2]) H0
    routeAtom22x22 routeMove27x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route27x16 : Reach 17 [4,4,2,1] := by
  have H0 := Route.step (v:=[8,6,4,3,1,1]) (y:=[4,2,1]) (Route.start 6)
    routeAtom43x421 routeMove27x4 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,4,3,2,2,1,1]) (y:=[4,4,2,1]) H0
    routeAtom22x4 routeMove27x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route27x17 : Reach 17 [3,3,3,3] := by
  have H0 := Route.step (v:=[8,6,4,2,1]) (y:=[3,3]) (Route.start 5)
    routeAtom321x33 routeMove27x0 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,4,3,2,2,1,1]) (y:=[3,3,3,3]) H0
    routeAtom321x33 routeMove27x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route27x18 : Reach 17 [4,4,2,2] := by
  have H0 := Route.step (v:=[8,6,4,2,1]) (y:=[4,2]) (Route.start 5)
    routeAtom321x42 routeMove27x0 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,4,3,2,2,1,1]) (y:=[4,4,2,2]) H0
    routeAtom321x42 routeMove27x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove27x14 : ([5,4,3,2,1]++[4,2,1]).Perm [8,6,4,3,1] ∨ ShortTurn ([5,4,3,2,1]++[4,2,1]) [8,6,4,3,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove27x15 : ([8,6,4,3,1]++[2,2,1]).Perm [8,6,4,3,2,2,1,1] ∨ ShortTurn ([8,6,4,3,1]++[2,2,1]) [8,6,4,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route27x19 : Reach 17 [5,3,2,2] := by
  have H0 := Route.step (v:=[8,6,4,3,1]) (y:=[5,2]) (Route.start 5)
    routeAtom421x52 routeMove27x14 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,4,3,2,2,1,1]) (y:=[5,3,2,2]) H0
    routeAtom221x32 routeMove27x15 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route27x20 : Reach 17 [5,3,3,1] := by
  have H0 := Route.step (v:=[8,6,4,2,1]) (y:=[3,3]) (Route.start 5)
    routeAtom321x33 routeMove27x0 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,4,3,2,2,1,1]) (y:=[5,3,3,1]) H0
    routeAtom321x51 routeMove27x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route27x21 : Reach 17 [5,4,2,1] := by
  have H0 := Route.step (v:=[8,6,4,2,1]) (y:=[4,2]) (Route.start 5)
    routeAtom321x42 routeMove27x0 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,4,3,2,2,1,1]) (y:=[5,4,2,1]) H0
    routeAtom321x51 routeMove27x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route27x22 : Reach 17 [5,5,1,1] := by
  have H0 := Route.step (v:=[8,6,4,2,1]) (y:=[5,1]) (Route.start 5)
    routeAtom321x51 routeMove27x0 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,4,3,2,2,1,1]) (y:=[5,5,1,1]) H0
    routeAtom321x51 routeMove27x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route27x23 : Reach 17 [6,2,2,2] := by
  have H0 := Route.step (v:=[8,6,4,2,1]) (y:=[6]) (Route.start 5)
    routeAtom321x6 routeMove27x0 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,4,3,2,2,1,1]) (y:=[6,2,2,2]) H0
    routeAtom321x222 routeMove27x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route27x24 : Reach 17 [6,3,2,1] := by
  have H0 := Route.step (v:=[8,6,4,2,1]) (y:=[6]) (Route.start 5)
    routeAtom321x6 routeMove27x0 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,4,3,2,2,1,1]) (y:=[6,3,2,1]) H0
    routeAtom321x321 routeMove27x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route27x25 : Reach 17 [6,4,1,1] := by
  have H0 := Route.step (v:=[8,6,4,2,1]) (y:=[6]) (Route.start 5)
    routeAtom321x6 routeMove27x0 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,4,3,2,2,1,1]) (y:=[6,4,1,1]) H0
    routeAtom321x411 routeMove27x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route27x26 : Reach 17 [2,2,2,1,1] := by
  have H0 := Route.step (v:=[8,6,4,2,2,1]) (y:=[2,2]) (Route.start 9)
    routeAtom31x22 routeMove27x7 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,4,3,2,2,1,1]) (y:=[2,2,2,1,1]) H0
    routeAtom31x211 routeMove27x8 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route27x27 : Reach 17 [3,2,1,1,1] := by
  have H0 := Route.step (v:=[8,6,4,2,2,1]) (y:=[3,1]) (Route.start 9)
    routeAtom31x31 routeMove27x7 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,4,3,2,2,1,1]) (y:=[3,2,1,1,1]) H0
    routeAtom31x211 routeMove27x8 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route27x28 : Reach 17 [4,2,2,1,1] := by
  have H0 := Route.step (v:=[8,6,4,2,1,1]) (y:=[4,1]) (Route.start 7)
    routeAtom32x41 routeMove27x9 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,4,3,2,2,1,1]) (y:=[4,2,2,1,1]) H0
    routeAtom32x221 routeMove27x10 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route27x29 : Reach 17 [4,3,1,1,1] := by
  have H0 := Route.step (v:=[8,6,4,2,1,1]) (y:=[4,1]) (Route.start 7)
    routeAtom32x41 routeMove27x9 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,4,3,2,2,1,1]) (y:=[4,3,1,1,1]) H0
    routeAtom32x311 routeMove27x10 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route27x30 : Reach 17 [4,2,2,2,1] := by
  have H0 := Route.step (v:=[8,6,4,3,1,1]) (y:=[4,2,1]) (Route.start 6)
    routeAtom43x421 routeMove27x4 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,4,3,2,2,1,1]) (y:=[4,2,2,2,1]) H0
    routeAtom22x22 routeMove27x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route27x31 : Reach 17 [5,2,2,2,1] := by
  have H0 := Route.step (v:=[8,6,4,2,1]) (y:=[5,1]) (Route.start 5)
    routeAtom321x51 routeMove27x0 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,4,3,2,2,1,1]) (y:=[5,2,2,2,1]) H0
    routeAtom321x222 routeMove27x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route27x32 : Reach 17 [5,3,2,1,1] := by
  have H0 := Route.step (v:=[8,6,4,2,1]) (y:=[5,1]) (Route.start 5)
    routeAtom321x51 routeMove27x0 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,4,3,2,2,1,1]) (y:=[5,3,2,1,1]) H0
    routeAtom321x321 routeMove27x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route27x33 : Reach 17 [5,4,1,1,1] := by
  have H0 := Route.step (v:=[8,6,4,2,1]) (y:=[5,1]) (Route.start 5)
    routeAtom321x51 routeMove27x0 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,4,3,2,2,1,1]) (y:=[5,4,1,1,1]) H0
    routeAtom321x411 routeMove27x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route27x34 : Reach 17 [6,2,2,1,1] := by
  have H0 := Route.step (v:=[8,6,4,2,1]) (y:=[6]) (Route.start 5)
    routeAtom321x6 routeMove27x0 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,4,3,2,2,1,1]) (y:=[6,2,2,1,1]) H0
    routeAtom321x2211 routeMove27x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route27x35 : Reach 17 [6,3,1,1,1] := by
  have H0 := Route.step (v:=[8,6,4,2,1]) (y:=[6]) (Route.start 5)
    routeAtom321x6 routeMove27x0 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,4,3,2,2,1,1]) (y:=[6,3,1,1,1]) H0
    routeAtom321x3111 routeMove27x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route27x36 : Reach 17 [5,2,2,1,1,1] := by
  have H0 := Route.step (v:=[8,6,4,2,1]) (y:=[5,1]) (Route.start 5)
    routeAtom321x51 routeMove27x0 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,4,3,2,2,1,1]) (y:=[5,2,2,1,1,1]) H0
    routeAtom321x2211 routeMove27x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

def routeTable27 : List (List ℕ) := [
  [6,6],
  [4,3,3],
  [4,4,3],
  [6,3,3],
  [6,4,2],
  [6,5,1],
  [1,1,1,1],
  [2,2,2,2],
  [3,2,2,1],
  [3,3,1,1],
  [3,3,2,2],
  [3,3,3,1],
  [4,3,2,1],
  [4,4,1,1],
  [3,3,3,2],
  [4,3,2,2],
  [4,4,2,1],
  [3,3,3,3],
  [4,4,2,2],
  [5,3,2,2],
  [5,3,3,1],
  [5,4,2,1],
  [5,5,1,1],
  [6,2,2,2],
  [6,3,2,1],
  [6,4,1,1],
  [2,2,2,1,1],
  [3,2,1,1,1],
  [4,2,2,1,1],
  [4,3,1,1,1],
  [4,2,2,2,1],
  [5,2,2,2,1],
  [5,3,2,1,1],
  [5,4,1,1,1],
  [6,2,2,1,1],
  [6,3,1,1,1],
  [5,2,2,1,1,1]]

theorem routeTable27_valid : ∀ w ∈ routeTable27, Reach 17 w := by
  simp only [routeTable27,List.forall_mem_cons]
  exact ⟨route27x0,
    route27x1,
    route27x2,
    route27x3,
    route27x4,
    route27x5,
    route27x6,
    route27x7,
    route27x8,
    route27x9,
    route27x10,
    route27x11,
    route27x12,
    route27x13,
    route27x14,
    route27x15,
    route27x16,
    route27x17,
    route27x18,
    route27x19,
    route27x20,
    route27x21,
    route27x22,
    route27x23,
    route27x24,
    route27x25,
    route27x26,
    route27x27,
    route27x28,
    route27x29,
    route27x30,
    route27x31,
    route27x32,
    route27x33,
    route27x34,
    route27x35,
    route27x36,by simp⟩

#print axioms routeTable27_valid
end
end KiwiLean.S0047.FiniteCore
