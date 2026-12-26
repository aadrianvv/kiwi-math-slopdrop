import KiwiLean.S0047.FiniteRouteAtoms27
import KiwiLean.S0047.FiniteRouteAtoms30
import KiwiLean.S0047.FiniteRouteAtoms37

/-! Column patterns restored from earlier source degrees at degree 38. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem routeMove38x0 : ([7,5,4,4,2,1,1]++[4,3]).Perm [9,7,6,5,2,1,1] ∨ ShortTurn ([7,5,4,4,2,1,1]++[4,3]) [9,7,6,5,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove38x1 : ([9,7,6,5,2,1,1]++[4,3]).Perm [9,7,6,5,4,3,2,1,1] ∨ ShortTurn ([9,7,6,5,2,1,1]++[4,3]) [9,7,6,5,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route38x0 : Reach 28 [4,4,3,3] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1,1]) (y:=[4,3]) (Route.start 14)
    routeAtom43x43 routeMove38x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[4,4,3,3]) H0
    routeAtom43x43 routeMove38x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove38x2 : ([7,5,4,3,2,1,1]++[4,4]).Perm [9,7,6,5,2,1,1] ∨ ShortTurn ([7,5,4,3,2,1,1]++[4,4]) [9,7,6,5,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem route38x1 : Reach 28 [4,4,4,3] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1,1]) (y:=[4,4]) (Route.start 13)
    routeAtom44x44 routeMove38x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[4,4,4,3]) H0
    routeAtom43x43 routeMove38x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove38x3 : ([6,5,4,4,2,1]++[4,3,1]).Perm [9,7,6,5,2,1] ∨ ShortTurn ([6,5,4,4,2,1]++[4,3,1]) [9,7,6,5,2,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove38x4 : ([9,7,6,5,2,1]++[4,3,1]).Perm [9,7,6,5,4,3,2,1,1] ∨ ShortTurn ([9,7,6,5,2,1]++[4,3,1]) [9,7,6,5,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route38x2 : Reach 28 [4,4,4,4] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[4,4]) (Route.start 12)
    routeAtom431x44 routeMove38x3 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[4,4,4,4]) H0
    routeAtom431x44 routeMove38x4 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x3 : Reach 28 [5,4,4,3] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[4,4]) (Route.start 12)
    routeAtom431x44 routeMove38x3 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[5,4,4,3]) H0
    routeAtom431x53 routeMove38x4 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x4 : Reach 28 [5,5,3,3] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[5,3]) (Route.start 12)
    routeAtom431x53 routeMove38x3 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[5,5,3,3]) H0
    routeAtom431x53 routeMove38x4 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove38x5 : ([6,5,4,4,2,1]++[5,3,1]).Perm [9,7,6,5,3,1] ∨ ShortTurn ([6,5,4,4,2,1]++[5,3,1]) [9,7,6,5,3,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove38x6 : ([9,7,6,5,3,1]++[4,2,1]).Perm [9,7,6,5,4,3,2,1,1] ∨ ShortTurn ([9,7,6,5,3,1]++[4,2,1]) [9,7,6,5,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route38x5 : Reach 28 [5,5,4,2] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1]) (y:=[5,4]) (Route.start 12)
    routeAtom531x54 routeMove38x5 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[5,5,4,2]) H0
    routeAtom421x52 routeMove38x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x6 : Reach 28 [6,4,3,3] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1]) (y:=[6,3]) (Route.start 12)
    routeAtom531x63 routeMove38x5 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[6,4,3,3]) H0
    routeAtom421x43 routeMove38x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x7 : Reach 28 [6,4,4,2] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[4,4]) (Route.start 12)
    routeAtom431x44 routeMove38x3 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[6,4,4,2]) H0
    routeAtom431x62 routeMove38x4 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x8 : Reach 28 [6,5,3,2] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[5,3]) (Route.start 12)
    routeAtom431x53 routeMove38x3 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[6,5,3,2]) H0
    routeAtom431x62 routeMove38x4 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x9 : Reach 28 [6,5,4,1] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1]) (y:=[5,4]) (Route.start 12)
    routeAtom531x54 routeMove38x5 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[6,5,4,1]) H0
    routeAtom421x61 routeMove38x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x10 : Reach 28 [6,6,2,2] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[6,2]) (Route.start 12)
    routeAtom431x62 routeMove38x3 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[6,6,2,2]) H0
    routeAtom431x62 routeMove38x4 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x11 : Reach 28 [6,6,3,1] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1]) (y:=[6,3]) (Route.start 12)
    routeAtom531x63 routeMove38x5 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[6,6,3,1]) H0
    routeAtom421x61 routeMove38x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove38x7 : ([7,5,4,4,2,1,1]++[5,3]).Perm [9,7,6,5,3,1,1] ∨ ShortTurn ([7,5,4,4,2,1,1]++[5,3]) [9,7,6,5,3,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove38x8 : ([9,7,6,5,3,1,1]++[4,2]).Perm [9,7,6,5,4,3,2,1,1] ∨ ShortTurn ([9,7,6,5,3,1,1]++[4,2]) [9,7,6,5,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route38x12 : Reach 28 [3,3,3,3,2] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1,1]) (y:=[3,3,2]) (Route.start 14)
    routeAtom53x332 routeMove38x7 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[3,3,3,3,2]) H0
    routeAtom42x33 routeMove38x8 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x13 : Reach 28 [4,3,3,2,2] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1,1]) (y:=[4,3]) (Route.start 14)
    routeAtom43x43 routeMove38x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[4,3,3,2,2]) H0
    routeAtom43x322 routeMove38x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x14 : Reach 28 [4,3,3,3,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1,1]) (y:=[4,3]) (Route.start 14)
    routeAtom43x43 routeMove38x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[4,3,3,3,1]) H0
    routeAtom43x331 routeMove38x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x15 : Reach 28 [4,4,3,2,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1,1]) (y:=[4,3]) (Route.start 14)
    routeAtom43x43 routeMove38x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[4,4,3,2,1]) H0
    routeAtom43x421 routeMove38x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove38x9 : ([7,5,4,3,2,1,1]++[5,4]).Perm [9,7,6,5,3,1,1] ∨ ShortTurn ([7,5,4,3,2,1,1]++[5,4]) [9,7,6,5,3,1,1] :=
  Or.inr (by decide +kernel)

private theorem route38x16 : Reach 28 [3,3,3,3,3] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1,1]) (y:=[3,3,3]) (Route.start 13)
    routeAtom54x333 routeMove38x9 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[3,3,3,3,3]) H0
    routeAtom42x33 routeMove38x8 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove38x10 : ([7,5,4,3,2,1,1]++[4,3]).Perm [9,7,6,4,2,1,1] ∨ ShortTurn ([7,5,4,3,2,1,1]++[4,3]) [9,7,6,4,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove38x11 : ([9,7,6,4,2,1,1]++[5,3]).Perm [9,7,6,5,4,3,2,1,1] ∨ ShortTurn ([9,7,6,4,2,1,1]++[5,3]) [9,7,6,5,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route38x17 : Reach 28 [4,3,3,3,2] := by
  have H0 := Route.step (v:=[9,7,6,4,2,1,1]) (y:=[4,3]) (Route.start 13)
    routeAtom43x43 routeMove38x10 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[4,3,3,3,2]) H0
    routeAtom53x332 routeMove38x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x18 : Reach 28 [4,4,3,2,2] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1,1]) (y:=[4,4]) (Route.start 13)
    routeAtom44x44 routeMove38x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[4,4,3,2,2]) H0
    routeAtom43x322 routeMove38x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x19 : Reach 28 [4,4,4,2,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1,1]) (y:=[4,4]) (Route.start 13)
    routeAtom44x44 routeMove38x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[4,4,4,2,1]) H0
    routeAtom43x421 routeMove38x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x20 : Reach 28 [4,3,3,3,3] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1]) (y:=[3,3,3]) (Route.start 12)
    routeAtom531x333 routeMove38x5 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[4,3,3,3,3]) H0
    routeAtom421x43 routeMove38x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x21 : Reach 28 [4,4,4,2,2] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[4,4]) (Route.start 12)
    routeAtom431x44 routeMove38x3 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[4,4,4,2,2]) H0
    routeAtom431x422 routeMove38x4 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x22 : Reach 28 [5,3,3,3,2] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[5,3]) (Route.start 12)
    routeAtom431x53 routeMove38x3 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[5,3,3,3,2]) H0
    routeAtom431x332 routeMove38x4 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x23 : Reach 28 [5,4,3,2,2] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[5,3]) (Route.start 12)
    routeAtom431x53 routeMove38x3 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[5,4,3,2,2]) H0
    routeAtom431x422 routeMove38x4 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x24 : Reach 28 [5,4,3,3,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[5,3]) (Route.start 12)
    routeAtom431x53 routeMove38x3 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[5,4,3,3,1]) H0
    routeAtom431x431 routeMove38x4 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x25 : Reach 28 [5,4,4,2,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[4,4]) (Route.start 12)
    routeAtom431x44 routeMove38x3 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[5,4,4,2,1]) H0
    routeAtom431x521 routeMove38x4 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x26 : Reach 28 [5,5,2,2,2] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1]) (y:=[5,2,2]) (Route.start 12)
    routeAtom531x522 routeMove38x5 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[5,5,2,2,2]) H0
    routeAtom421x52 routeMove38x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x27 : Reach 28 [5,5,3,2,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[5,3]) (Route.start 12)
    routeAtom431x53 routeMove38x3 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[5,5,3,2,1]) H0
    routeAtom431x521 routeMove38x4 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x28 : Reach 28 [5,5,4,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1]) (y:=[5,4]) (Route.start 12)
    routeAtom531x54 routeMove38x5 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[5,5,4,1,1]) H0
    routeAtom421x511 routeMove38x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x29 : Reach 28 [6,3,3,2,2] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[6,2]) (Route.start 12)
    routeAtom431x62 routeMove38x3 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[6,3,3,2,2]) H0
    routeAtom431x332 routeMove38x4 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x30 : Reach 28 [6,3,3,3,1] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1]) (y:=[6,3]) (Route.start 12)
    routeAtom531x63 routeMove38x5 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[6,3,3,3,1]) H0
    routeAtom421x331 routeMove38x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x31 : Reach 28 [6,4,2,2,2] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[6,2]) (Route.start 12)
    routeAtom431x62 routeMove38x3 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[6,4,2,2,2]) H0
    routeAtom431x422 routeMove38x4 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x32 : Reach 28 [6,4,3,2,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[6,2]) (Route.start 12)
    routeAtom431x62 routeMove38x3 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[6,4,3,2,1]) H0
    routeAtom431x431 routeMove38x4 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x33 : Reach 28 [6,4,4,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[4,4]) (Route.start 12)
    routeAtom431x44 routeMove38x3 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[6,4,4,1,1]) H0
    routeAtom431x611 routeMove38x4 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x34 : Reach 28 [6,5,2,2,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[6,2]) (Route.start 12)
    routeAtom431x62 routeMove38x3 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[6,5,2,2,1]) H0
    routeAtom431x521 routeMove38x4 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x35 : Reach 28 [6,5,3,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[5,3]) (Route.start 12)
    routeAtom431x53 routeMove38x3 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[6,5,3,1,1]) H0
    routeAtom431x611 routeMove38x4 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x36 : Reach 28 [6,6,2,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[6,2]) (Route.start 12)
    routeAtom431x62 routeMove38x3 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[6,6,2,1,1]) H0
    routeAtom431x611 routeMove38x4 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove38x12 : ([7,6,5,4,3,2,1]++[4,1]).Perm [9,7,6,5,3,2,1] ∨ ShortTurn ([7,6,5,4,3,2,1]++[4,1]) [9,7,6,5,3,2,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove38x13 : ([9,7,6,5,3,2,1]++[4,1]).Perm [9,7,6,5,4,3,2,1,1] ∨ ShortTurn ([9,7,6,5,3,2,1]++[4,1]) [9,7,6,5,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route38x37 : Reach 28 [2,2,2,2,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,3,2,1]) (y:=[2,2,1]) (Route.start 18)
    routeAtom41x221 routeMove38x12 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[2,2,2,2,1,1]) H0
    routeAtom41x221 routeMove38x13 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x38 : Reach 28 [3,2,2,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,3,2,1]) (y:=[2,2,1]) (Route.start 18)
    routeAtom41x221 routeMove38x12 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[3,2,2,1,1,1]) H0
    routeAtom41x311 routeMove38x13 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x39 : Reach 28 [3,3,1,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,3,2,1]) (y:=[3,1,1]) (Route.start 18)
    routeAtom41x311 routeMove38x12 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[3,3,1,1,1,1]) H0
    routeAtom41x311 routeMove38x13 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x40 : Reach 28 [3,3,2,2,2,2] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1,1]) (y:=[3,2,2]) (Route.start 14)
    routeAtom43x322 routeMove38x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[3,3,2,2,2,2]) H0
    routeAtom43x322 routeMove38x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x41 : Reach 28 [3,3,3,2,2,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1,1]) (y:=[3,2,2]) (Route.start 14)
    routeAtom43x322 routeMove38x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[3,3,3,2,2,1]) H0
    routeAtom43x331 routeMove38x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x42 : Reach 28 [3,3,3,3,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1,1]) (y:=[3,3,1]) (Route.start 14)
    routeAtom43x331 routeMove38x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[3,3,3,3,1,1]) H0
    routeAtom43x331 routeMove38x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x43 : Reach 28 [4,3,2,2,2,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1,1]) (y:=[4,3]) (Route.start 14)
    routeAtom43x43 routeMove38x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[4,3,2,2,2,1]) H0
    routeAtom43x2221 routeMove38x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x44 : Reach 28 [4,3,3,2,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1,1]) (y:=[4,3]) (Route.start 14)
    routeAtom43x43 routeMove38x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[4,3,3,2,1,1]) H0
    routeAtom43x3211 routeMove38x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x45 : Reach 28 [4,4,2,2,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1,1]) (y:=[4,2,1]) (Route.start 14)
    routeAtom43x421 routeMove38x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[4,4,2,2,1,1]) H0
    routeAtom43x421 routeMove38x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x46 : Reach 28 [4,4,3,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1,1]) (y:=[4,3]) (Route.start 14)
    routeAtom43x43 routeMove38x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[4,4,3,1,1,1]) H0
    routeAtom43x4111 routeMove38x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove38x14 : ([7,5,4,3,2,1,1]++[5,3]).Perm [9,7,6,4,3,1,1] ∨ ShortTurn ([7,5,4,3,2,1,1]++[5,3]) [9,7,6,4,3,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove38x15 : ([9,7,6,4,3,1,1]++[5,2]).Perm [9,7,6,5,4,3,2,1,1] ∨ ShortTurn ([9,7,6,4,3,1,1]++[5,2]) [9,7,6,5,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route38x47 : Reach 28 [3,3,3,2,2,2] := by
  have H0 := Route.step (v:=[9,7,6,4,3,1,1]) (y:=[3,3,2]) (Route.start 13)
    routeAtom53x332 routeMove38x14 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[3,3,3,2,2,2]) H0
    routeAtom52x322 routeMove38x15 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x48 : Reach 28 [4,3,2,2,2,2] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1,1]) (y:=[4,2,2]) (Route.start 13)
    routeAtom44x422 routeMove38x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[4,3,2,2,2,2]) H0
    routeAtom43x322 routeMove38x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x49 : Reach 28 [4,4,2,2,2,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1,1]) (y:=[4,4]) (Route.start 13)
    routeAtom44x44 routeMove38x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[4,4,2,2,2,1]) H0
    routeAtom43x2221 routeMove38x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x50 : Reach 28 [4,4,4,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1,1]) (y:=[4,4]) (Route.start 13)
    routeAtom44x44 routeMove38x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[4,4,4,1,1,1]) H0
    routeAtom43x4111 routeMove38x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x51 : Reach 28 [4,4,2,2,2,2] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[4,4]) (Route.start 12)
    routeAtom431x44 routeMove38x3 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[4,4,2,2,2,2]) H0
    routeAtom431x2222 routeMove38x4 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x52 : Reach 28 [5,3,2,2,2,2] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[5,3]) (Route.start 12)
    routeAtom431x53 routeMove38x3 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[5,3,2,2,2,2]) H0
    routeAtom431x2222 routeMove38x4 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x53 : Reach 28 [5,3,3,2,2,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[5,3]) (Route.start 12)
    routeAtom431x53 routeMove38x3 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[5,3,3,2,2,1]) H0
    routeAtom431x3221 routeMove38x4 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x54 : Reach 28 [5,3,3,3,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[5,3]) (Route.start 12)
    routeAtom431x53 routeMove38x3 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[5,3,3,3,1,1]) H0
    routeAtom431x3311 routeMove38x4 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x55 : Reach 28 [5,4,2,2,2,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[4,2,2]) (Route.start 12)
    routeAtom431x422 routeMove38x3 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[5,4,2,2,2,1]) H0
    routeAtom431x521 routeMove38x4 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x56 : Reach 28 [5,4,3,2,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[5,3]) (Route.start 12)
    routeAtom431x53 routeMove38x3 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[5,4,3,2,1,1]) H0
    routeAtom431x4211 routeMove38x4 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x57 : Reach 28 [5,4,4,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[4,4]) (Route.start 12)
    routeAtom431x44 routeMove38x3 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[5,4,4,1,1,1]) H0
    routeAtom431x5111 routeMove38x4 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x58 : Reach 28 [5,5,2,2,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[5,2,1]) (Route.start 12)
    routeAtom431x521 routeMove38x3 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[5,5,2,2,1,1]) H0
    routeAtom431x521 routeMove38x4 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x59 : Reach 28 [5,5,3,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[5,3]) (Route.start 12)
    routeAtom431x53 routeMove38x3 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[5,5,3,1,1,1]) H0
    routeAtom431x5111 routeMove38x4 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x60 : Reach 28 [6,2,2,2,2,2] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[6,2]) (Route.start 12)
    routeAtom431x62 routeMove38x3 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[6,2,2,2,2,2]) H0
    routeAtom431x2222 routeMove38x4 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x61 : Reach 28 [6,3,2,2,2,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[6,2]) (Route.start 12)
    routeAtom431x62 routeMove38x3 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[6,3,2,2,2,1]) H0
    routeAtom431x3221 routeMove38x4 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x62 : Reach 28 [6,3,3,2,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[6,2]) (Route.start 12)
    routeAtom431x62 routeMove38x3 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[6,3,3,2,1,1]) H0
    routeAtom431x3311 routeMove38x4 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x63 : Reach 28 [6,4,2,2,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[6,2]) (Route.start 12)
    routeAtom431x62 routeMove38x3 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[6,4,2,2,1,1]) H0
    routeAtom431x4211 routeMove38x4 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x64 : Reach 28 [6,4,3,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[6,1,1]) (Route.start 12)
    routeAtom431x611 routeMove38x3 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[6,4,3,1,1,1]) H0
    routeAtom431x431 routeMove38x4 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x65 : Reach 28 [6,5,2,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[6,2]) (Route.start 12)
    routeAtom431x62 routeMove38x3 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[6,5,2,1,1,1]) H0
    routeAtom431x5111 routeMove38x4 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x66 : Reach 28 [6,6,1,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[6,1,1]) (Route.start 12)
    routeAtom431x611 routeMove38x3 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[6,6,1,1,1,1]) H0
    routeAtom431x611 routeMove38x4 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x67 : Reach 28 [2,2,2,1,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,3,2,1]) (y:=[2,2,1]) (Route.start 18)
    routeAtom41x221 routeMove38x12 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[2,2,2,1,1,1,1]) H0
    routeAtom41x2111 routeMove38x13 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x68 : Reach 28 [3,2,1,1,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,3,2,1]) (y:=[3,1,1]) (Route.start 18)
    routeAtom41x311 routeMove38x12 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[3,2,1,1,1,1,1]) H0
    routeAtom41x2111 routeMove38x13 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x69 : Reach 28 [3,2,2,2,2,2,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1,1]) (y:=[3,2,2]) (Route.start 14)
    routeAtom43x322 routeMove38x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[3,2,2,2,2,2,1]) H0
    routeAtom43x2221 routeMove38x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x70 : Reach 28 [3,3,2,2,2,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1,1]) (y:=[3,2,2]) (Route.start 14)
    routeAtom43x322 routeMove38x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[3,3,2,2,2,1,1]) H0
    routeAtom43x3211 routeMove38x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x71 : Reach 28 [3,3,3,2,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1,1]) (y:=[3,3,1]) (Route.start 14)
    routeAtom43x331 routeMove38x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[3,3,3,2,1,1,1]) H0
    routeAtom43x3211 routeMove38x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x72 : Reach 28 [4,4,2,1,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1,1]) (y:=[4,2,1]) (Route.start 14)
    routeAtom43x421 routeMove38x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[4,4,2,1,1,1,1]) H0
    routeAtom43x4111 routeMove38x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x73 : Reach 28 [3,2,2,2,2,2,2] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1,1]) (y:=[2,2,2,2]) (Route.start 13)
    routeAtom44x2222 routeMove38x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[3,2,2,2,2,2,2]) H0
    routeAtom43x322 routeMove38x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x74 : Reach 28 [4,2,2,2,2,2,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1,1]) (y:=[4,2,2]) (Route.start 13)
    routeAtom44x422 routeMove38x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[4,2,2,2,2,2,1]) H0
    routeAtom43x2221 routeMove38x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x75 : Reach 28 [4,2,2,2,2,2,2] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[4,2,2]) (Route.start 12)
    routeAtom431x422 routeMove38x3 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[4,2,2,2,2,2,2]) H0
    routeAtom431x2222 routeMove38x4 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x76 : Reach 28 [5,2,2,2,2,2,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[5,2,1]) (Route.start 12)
    routeAtom431x521 routeMove38x3 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[5,2,2,2,2,2,1]) H0
    routeAtom431x2222 routeMove38x4 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x77 : Reach 28 [5,3,2,2,2,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[5,3]) (Route.start 12)
    routeAtom431x53 routeMove38x3 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[5,3,2,2,2,1,1]) H0
    routeAtom431x22211 routeMove38x4 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x78 : Reach 28 [5,3,3,2,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[5,3]) (Route.start 12)
    routeAtom431x53 routeMove38x3 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[5,3,3,2,1,1,1]) H0
    routeAtom431x32111 routeMove38x4 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x79 : Reach 28 [5,4,2,2,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[4,2,2]) (Route.start 12)
    routeAtom431x422 routeMove38x3 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[5,4,2,2,1,1,1]) H0
    routeAtom431x5111 routeMove38x4 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x80 : Reach 28 [5,4,3,1,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[5,3]) (Route.start 12)
    routeAtom431x53 routeMove38x3 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[5,4,3,1,1,1,1]) H0
    routeAtom431x41111 routeMove38x4 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x81 : Reach 28 [5,5,2,1,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[5,2,1]) (Route.start 12)
    routeAtom431x521 routeMove38x3 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[5,5,2,1,1,1,1]) H0
    routeAtom431x5111 routeMove38x4 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x82 : Reach 28 [6,4,2,1,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[6,2]) (Route.start 12)
    routeAtom431x62 routeMove38x3 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[6,4,2,1,1,1,1]) H0
    routeAtom431x41111 routeMove38x4 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x83 : Reach 28 [6,5,1,1,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[6,1,1]) (Route.start 12)
    routeAtom431x611 routeMove38x3 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[6,5,1,1,1,1,1]) H0
    routeAtom431x5111 routeMove38x4 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove38x16 : ([6,4,3,2,1,1]++[3,3,3]).Perm [9,7,6,2,1,1] ∨ ShortTurn ([6,4,3,2,1,1]++[3,3,3]) [9,7,6,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove38x17 : ([9,7,6,2,1,1]++[5,4]).Perm [9,7,6,5,4,2,1,1] ∨ ShortTurn ([9,7,6,2,1,1]++[5,4]) [9,7,6,5,4,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem routeMove38x18 : ([9,7,6,5,4,2,1,1]++[3]).Perm [9,7,6,5,4,3,2,1,1] ∨ ShortTurn ([9,7,6,5,4,2,1,1]++[3]) [9,7,6,5,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route38x84 : Reach 28 [9,3,3,3,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,2,1,1]) (y:=[9]) (Route.start 7)
    routeAtom333x9 routeMove38x16 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,2,1,1]) (y:=[9,3,3,3]) H0
    routeAtom54x333 routeMove38x17 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[9,3,3,3,1,1,1]) H1
    routeAtom3x111 routeMove38x18 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route38x85 : Reach 28 [9,4,3,2,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,2,1,1]) (y:=[9]) (Route.start 7)
    routeAtom333x9 routeMove38x16 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,2,1,1]) (y:=[9,4,3,2]) H0
    routeAtom54x432 routeMove38x17 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[9,4,3,2,1,1,1]) H1
    routeAtom3x111 routeMove38x18 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route38x86 : Reach 28 [9,4,4,1,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,2,1,1]) (y:=[9]) (Route.start 7)
    routeAtom333x9 routeMove38x16 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,2,1,1]) (y:=[9,4,4,1]) H0
    routeAtom54x441 routeMove38x17 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[9,4,4,1,1,1,1]) H1
    routeAtom3x111 routeMove38x18 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem routeMove38x19 : ([8,6,5,4,3,2,1,1]++[4]).Perm [9,7,6,5,3,2,1,1] ∨ ShortTurn ([8,6,5,4,3,2,1,1]++[4]) [9,7,6,5,3,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove38x20 : ([9,7,6,5,3,2,1,1]++[4]).Perm [9,7,6,5,4,3,2,1,1] ∨ ShortTurn ([9,7,6,5,3,2,1,1]++[4]) [9,7,6,5,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route38x87 : Reach 28 [1,1,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,3,2,1,1]) (y:=[1,1,1,1]) (Route.start 20)
    routeAtom4x1111 routeMove38x19 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[1,1,1,1,1,1,1,1]) H0
    routeAtom4x1111 routeMove38x20 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x88 : Reach 28 [2,2,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,3,2,1]) (y:=[2,2,1]) (Route.start 18)
    routeAtom41x221 routeMove38x12 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[2,2,1,1,1,1,1,1]) H0
    routeAtom41x11111 routeMove38x13 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x89 : Reach 28 [3,1,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,3,2,1]) (y:=[3,1,1]) (Route.start 18)
    routeAtom41x311 routeMove38x12 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[3,1,1,1,1,1,1,1]) H0
    routeAtom41x11111 routeMove38x13 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x90 : Reach 28 [4,4,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1,1]) (y:=[4,1,1,1]) (Route.start 14)
    routeAtom43x4111 routeMove38x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[4,4,1,1,1,1,1,1]) H0
    routeAtom43x4111 routeMove38x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x91 : Reach 28 [2,2,2,2,2,2,2,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1,1]) (y:=[2,2,2,2]) (Route.start 13)
    routeAtom44x2222 routeMove38x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[2,2,2,2,2,2,2,1]) H0
    routeAtom43x2221 routeMove38x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x92 : Reach 28 [2,2,2,2,2,2,2,2] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[2,2,2,2]) (Route.start 12)
    routeAtom431x2222 routeMove38x3 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[2,2,2,2,2,2,2,2]) H0
    routeAtom431x2222 routeMove38x4 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x93 : Reach 28 [5,4,2,1,1,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[5,2,1]) (Route.start 12)
    routeAtom431x521 routeMove38x3 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[5,4,2,1,1,1,1,1]) H0
    routeAtom431x41111 routeMove38x4 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x94 : Reach 28 [5,5,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[5,1,1,1]) (Route.start 12)
    routeAtom431x5111 routeMove38x3 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[5,5,1,1,1,1,1,1]) H0
    routeAtom431x5111 routeMove38x4 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x95 : Reach 28 [6,4,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[6,1,1]) (Route.start 12)
    routeAtom431x611 routeMove38x3 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[6,4,1,1,1,1,1,1]) H0
    routeAtom431x41111 routeMove38x4 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove38x21 : ([6,4,3,2,1,1]++[4]).Perm [7,5,4,3,1,1] ∨ ShortTurn ([6,4,3,2,1,1]++[4]) [7,5,4,3,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove38x22 : ([7,5,4,3,1,1]++[3,3,2]).Perm [9,7,6,3,2,1,1] ∨ ShortTurn ([7,5,4,3,1,1]++[3,3,2]) [9,7,6,3,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove38x23 : ([9,7,6,3,2,1,1]++[5,4]).Perm [9,7,6,5,4,3,2,1,1] ∨ ShortTurn ([9,7,6,3,2,1,1]++[5,4]) [9,7,6,5,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route38x96 : Reach 28 [8,4,3,2,1,1,1,1] := by
  have H0 := Route.step (v:=[7,5,4,3,1,1]) (y:=[1,1,1,1]) (Route.start 7)
    routeAtom4x1111 routeMove38x21 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,3,2,1,1]) (y:=[8,1,1,1,1]) H0
    routeAtom332x8 routeMove38x22 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[8,4,3,2,1,1,1,1]) H1
    routeAtom54x432 routeMove38x23 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem routeMove38x24 : ([6,4,3,2,1,1]++[4,4]).Perm [8,6,5,4,1,1] ∨ ShortTurn ([6,4,3,2,1,1]++[4,4]) [8,6,5,4,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove38x25 : ([8,6,5,4,1,1]++[3,3,2]).Perm [9,7,6,4,3,2,1,1] ∨ ShortTurn ([8,6,5,4,1,1]++[3,3,2]) [9,7,6,4,3,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove38x26 : ([9,7,6,4,3,2,1,1]++[5]).Perm [9,7,6,5,4,3,2,1,1] ∨ ShortTurn ([9,7,6,4,3,2,1,1]++[5]) [9,7,6,5,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route38x97 : Reach 28 [8,4,4,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1,1]) (y:=[4,4]) (Route.start 7)
    routeAtom44x44 routeMove38x24 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,4,3,2,1,1]) (y:=[8,4,4]) H0
    routeAtom332x8 routeMove38x25 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[8,4,4,1,1,1,1,1]) H1
    routeAtom5x11111 routeMove38x26 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route38x98 : Reach 28 [9,4,2,2,1,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,2,1,1]) (y:=[9]) (Route.start 7)
    routeAtom333x9 routeMove38x16 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,2,1,1]) (y:=[9,4,2,2,1]) H0
    routeAtom54x4221 routeMove38x17 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[9,4,2,2,1,1,1,1]) H1
    routeAtom3x111 routeMove38x18 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route38x99 : Reach 28 [9,4,3,1,1,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,2,1,1]) (y:=[9]) (Route.start 7)
    routeAtom333x9 routeMove38x16 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,2,1,1]) (y:=[9,4,3,1,1]) H0
    routeAtom54x4311 routeMove38x17 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[9,4,3,1,1,1,1,1]) H1
    routeAtom3x111 routeMove38x18 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem routeMove38x27 : ([5,4,3,2,1]++[3,3,3]).Perm [8,7,6,2,1] ∨ ShortTurn ([5,4,3,2,1]++[3,3,3]) [8,7,6,2,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove38x28 : ([8,7,6,2,1]++[5,3,1]).Perm [8,7,6,5,3,2,1,1] ∨ ShortTurn ([8,7,6,2,1]++[5,3,1]) [8,7,6,5,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem routeMove38x29 : ([8,7,6,5,3,2,1,1]++[4]).Perm [9,7,6,5,4,3,2,1] ∨ ShortTurn ([8,7,6,5,3,2,1,1]++[4]) [9,7,6,5,4,3,2,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove38x30 : ([9,7,6,5,4,3,2,1]++[1]).Perm [9,7,6,5,4,3,2,1,1] ∨ ShortTurn ([9,7,6,5,4,3,2,1]++[1]) [9,7,6,5,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route38x100 : Reach 28 [9,5,4,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove38x27 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,5,3,2,1,1]) (y:=[9,5,4]) H0
    routeAtom531x54 routeMove38x28 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,6,5,4,3,2,1]) (y:=[9,5,4,1,1,1,1]) H1
    routeAtom4x1111 routeMove38x29 (by decide +kernel)
  have H3 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[9,5,4,1,1,1,1,1]) H2
    routeAtom1x1 routeMove38x30 (by decide +kernel)
  exact Route.reach H3 (by decide)

private theorem route38x101 : Reach 28 [9,6,3,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove38x27 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,5,3,2,1,1]) (y:=[9,6,3]) H0
    routeAtom531x63 routeMove38x28 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,6,5,4,3,2,1]) (y:=[9,6,3,1,1,1,1]) H1
    routeAtom4x1111 routeMove38x29 (by decide +kernel)
  have H3 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[9,6,3,1,1,1,1,1]) H2
    routeAtom1x1 routeMove38x30 (by decide +kernel)
  exact Route.reach H3 (by decide)

private theorem route38x102 : Reach 28 [5,4,1,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[5,1,1,1]) (Route.start 12)
    routeAtom431x5111 routeMove38x3 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[5,4,1,1,1,1,1,1,1]) H0
    routeAtom431x41111 routeMove38x4 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route38x103 : Reach 28 [8,4,2,2,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1,1]) (y:=[4,2,2]) (Route.start 7)
    routeAtom44x422 routeMove38x24 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,4,3,2,1,1]) (y:=[8,4,2,2]) H0
    routeAtom332x8 routeMove38x25 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[8,4,2,2,1,1,1,1,1]) H1
    routeAtom5x11111 routeMove38x26 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem routeMove38x31 : ([6,4,3,2,1,1]++[3,3,2]).Perm [9,7,5,2,1,1] ∨ ShortTurn ([6,4,3,2,1,1]++[3,3,2]) [9,7,5,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove38x32 : ([9,7,5,2,1,1]++[4,3]).Perm [9,7,5,4,3,2,1,1] ∨ ShortTurn ([9,7,5,2,1,1]++[4,3]) [9,7,5,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem routeMove38x33 : ([9,7,5,4,3,2,1,1]++[6]).Perm [9,7,6,5,4,3,2,1,1] ∨ ShortTurn ([9,7,5,4,3,2,1,1]++[6]) [9,7,6,5,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route38x104 : Reach 28 [8,4,3,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[8]) (Route.start 7)
    routeAtom332x8 routeMove38x31 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,1,1]) (y:=[8,4,3]) H0
    routeAtom43x43 routeMove38x32 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[8,4,3,1,1,1,1,1,1]) H1
    routeAtom6x111111 routeMove38x33 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route38x105 : Reach 28 [9,4,2,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,2,1,1]) (y:=[9]) (Route.start 7)
    routeAtom333x9 routeMove38x16 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,4,2,1,1]) (y:=[9,4,2,1,1,1]) H0
    routeAtom54x42111 routeMove38x17 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[9,4,2,1,1,1,1,1,1]) H1
    routeAtom3x111 routeMove38x18 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem routeMove38x34 : ([5,4,3,2,1]++[5,3,1]).Perm [8,6,5,3,2] ∨ ShortTurn ([5,4,3,2,1]++[5,3,1]) [8,6,5,3,2] :=
  Or.inr (by decide +kernel)

private theorem routeMove38x35 : ([8,6,5,3,2]++[4,3,1,1]).Perm [9,7,6,4,3,2,1,1] ∨ ShortTurn ([8,6,5,3,2]++[4,3,1,1]) [9,7,6,4,3,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem route38x106 : Reach 28 [8,5,4,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,6,5,3,2]) (y:=[5,4]) (Route.start 5)
    routeAtom531x54 routeMove38x34 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,4,3,2,1,1]) (y:=[8,5,4,1]) H0
    routeAtom4311x81 routeMove38x35 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[8,5,4,1,1,1,1,1,1]) H1
    routeAtom5x11111 routeMove38x26 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route38x107 : Reach 28 [8,6,3,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,6,5,3,2]) (y:=[6,3]) (Route.start 5)
    routeAtom531x63 routeMove38x34 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,4,3,2,1,1]) (y:=[8,6,3,1]) H0
    routeAtom4311x81 routeMove38x35 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[8,6,3,1,1,1,1,1,1]) H1
    routeAtom5x11111 routeMove38x26 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route38x108 : Reach 28 [9,5,2,2,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove38x27 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,5,3,2,1,1]) (y:=[9,5,2,2]) H0
    routeAtom531x522 routeMove38x28 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,6,5,4,3,2,1]) (y:=[9,5,2,2,1,1,1,1]) H1
    routeAtom4x1111 routeMove38x29 (by decide +kernel)
  have H3 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[9,5,2,2,1,1,1,1,1]) H2
    routeAtom1x1 routeMove38x30 (by decide +kernel)
  exact Route.reach H3 (by decide)

private theorem route38x109 : Reach 28 [9,5,3,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove38x27 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,5,3,2,1,1]) (y:=[9,5,3,1]) H0
    routeAtom531x531 routeMove38x28 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,6,5,4,3,2,1]) (y:=[9,5,3,1,1,1,1,1]) H1
    routeAtom4x1111 routeMove38x29 (by decide +kernel)
  have H3 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[9,5,3,1,1,1,1,1,1]) H2
    routeAtom1x1 routeMove38x30 (by decide +kernel)
  exact Route.reach H3 (by decide)

private theorem route38x110 : Reach 28 [9,6,2,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove38x27 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,5,3,2,1,1]) (y:=[9,6,2,1]) H0
    routeAtom531x621 routeMove38x28 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,6,5,4,3,2,1]) (y:=[9,6,2,1,1,1,1,1]) H1
    routeAtom4x1111 routeMove38x29 (by decide +kernel)
  have H3 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[9,6,2,1,1,1,1,1,1]) H2
    routeAtom1x1 routeMove38x30 (by decide +kernel)
  exact Route.reach H3 (by decide)

private theorem route38x111 : Reach 28 [8,4,2,1,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[8]) (Route.start 7)
    routeAtom332x8 routeMove38x31 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,1,1]) (y:=[8,4,2,1]) H0
    routeAtom43x421 routeMove38x32 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[8,4,2,1,1,1,1,1,1,1]) H1
    routeAtom6x111111 routeMove38x33 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem routeMove38x36 : ([5,4,3,2,1]++[4,3,1]).Perm [8,6,5,3,1] ∨ ShortTurn ([5,4,3,2,1]++[4,3,1]) [8,6,5,3,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove38x37 : ([8,6,5,3,1]++[4,2,1,1]).Perm [9,6,5,4,3,2,1,1] ∨ ShortTurn ([8,6,5,3,1]++[4,2,1,1]) [9,6,5,4,3,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove38x38 : ([9,6,5,4,3,2,1,1]++[7]).Perm [9,7,6,5,4,3,2,1,1] ∨ ShortTurn ([9,6,5,4,3,2,1,1]++[7]) [9,7,6,5,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route38x112 : Reach 28 [8,6,2,1,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,6,5,3,1]) (y:=[6,2]) (Route.start 5)
    routeAtom431x62 routeMove38x36 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1]) (y:=[8,6,2]) H0
    routeAtom4211x8 routeMove38x37 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[8,6,2,1,1,1,1,1,1,1]) H1
    routeAtom7x1111111 routeMove38x38 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route38x113 : Reach 28 [9,5,2,1,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove38x27 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,5,3,2,1,1]) (y:=[9,5,2,1,1]) H0
    routeAtom531x5211 routeMove38x28 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,6,5,4,3,2,1]) (y:=[9,5,2,1,1,1,1,1,1]) H1
    routeAtom4x1111 routeMove38x29 (by decide +kernel)
  have H3 := Route.step (v:=[9,7,6,5,4,3,2,1,1]) (y:=[9,5,2,1,1,1,1,1,1,1]) H2
    routeAtom1x1 routeMove38x30 (by decide +kernel)
  exact Route.reach H3 (by decide)

def routeTable38 : List (List ℕ) := [
  [4,4,3,3],
  [4,4,4,3],
  [4,4,4,4],
  [5,4,4,3],
  [5,5,3,3],
  [5,5,4,2],
  [6,4,3,3],
  [6,4,4,2],
  [6,5,3,2],
  [6,5,4,1],
  [6,6,2,2],
  [6,6,3,1],
  [3,3,3,3,2],
  [4,3,3,2,2],
  [4,3,3,3,1],
  [4,4,3,2,1],
  [3,3,3,3,3],
  [4,3,3,3,2],
  [4,4,3,2,2],
  [4,4,4,2,1],
  [4,3,3,3,3],
  [4,4,4,2,2],
  [5,3,3,3,2],
  [5,4,3,2,2],
  [5,4,3,3,1],
  [5,4,4,2,1],
  [5,5,2,2,2],
  [5,5,3,2,1],
  [5,5,4,1,1],
  [6,3,3,2,2],
  [6,3,3,3,1],
  [6,4,2,2,2],
  [6,4,3,2,1],
  [6,4,4,1,1],
  [6,5,2,2,1],
  [6,5,3,1,1],
  [6,6,2,1,1],
  [2,2,2,2,1,1],
  [3,2,2,1,1,1],
  [3,3,1,1,1,1],
  [3,3,2,2,2,2],
  [3,3,3,2,2,1],
  [3,3,3,3,1,1],
  [4,3,2,2,2,1],
  [4,3,3,2,1,1],
  [4,4,2,2,1,1],
  [4,4,3,1,1,1],
  [3,3,3,2,2,2],
  [4,3,2,2,2,2],
  [4,4,2,2,2,1],
  [4,4,4,1,1,1],
  [4,4,2,2,2,2],
  [5,3,2,2,2,2],
  [5,3,3,2,2,1],
  [5,3,3,3,1,1],
  [5,4,2,2,2,1],
  [5,4,3,2,1,1],
  [5,4,4,1,1,1],
  [5,5,2,2,1,1],
  [5,5,3,1,1,1],
  [6,2,2,2,2,2],
  [6,3,2,2,2,1],
  [6,3,3,2,1,1],
  [6,4,2,2,1,1],
  [6,4,3,1,1,1],
  [6,5,2,1,1,1],
  [6,6,1,1,1,1],
  [2,2,2,1,1,1,1],
  [3,2,1,1,1,1,1],
  [3,2,2,2,2,2,1],
  [3,3,2,2,2,1,1],
  [3,3,3,2,1,1,1],
  [4,4,2,1,1,1,1],
  [3,2,2,2,2,2,2],
  [4,2,2,2,2,2,1],
  [4,2,2,2,2,2,2],
  [5,2,2,2,2,2,1],
  [5,3,2,2,2,1,1],
  [5,3,3,2,1,1,1],
  [5,4,2,2,1,1,1],
  [5,4,3,1,1,1,1],
  [5,5,2,1,1,1,1],
  [6,4,2,1,1,1,1],
  [6,5,1,1,1,1,1],
  [9,3,3,3,1,1,1],
  [9,4,3,2,1,1,1],
  [9,4,4,1,1,1,1],
  [1,1,1,1,1,1,1,1],
  [2,2,1,1,1,1,1,1],
  [3,1,1,1,1,1,1,1],
  [4,4,1,1,1,1,1,1],
  [2,2,2,2,2,2,2,1],
  [2,2,2,2,2,2,2,2],
  [5,4,2,1,1,1,1,1],
  [5,5,1,1,1,1,1,1],
  [6,4,1,1,1,1,1,1],
  [8,4,3,2,1,1,1,1],
  [8,4,4,1,1,1,1,1],
  [9,4,2,2,1,1,1,1],
  [9,4,3,1,1,1,1,1],
  [9,5,4,1,1,1,1,1],
  [9,6,3,1,1,1,1,1],
  [5,4,1,1,1,1,1,1,1],
  [8,4,2,2,1,1,1,1,1],
  [8,4,3,1,1,1,1,1,1],
  [9,4,2,1,1,1,1,1,1],
  [8,5,4,1,1,1,1,1,1],
  [8,6,3,1,1,1,1,1,1],
  [9,5,2,2,1,1,1,1,1],
  [9,5,3,1,1,1,1,1,1],
  [9,6,2,1,1,1,1,1,1],
  [8,4,2,1,1,1,1,1,1,1],
  [8,6,2,1,1,1,1,1,1,1],
  [9,5,2,1,1,1,1,1,1,1]]

theorem routeTable38_valid : ∀ w ∈ routeTable38, Reach 28 w := by
  simp only [routeTable38,List.forall_mem_cons]
  exact ⟨route38x0,
    route38x1,
    route38x2,
    route38x3,
    route38x4,
    route38x5,
    route38x6,
    route38x7,
    route38x8,
    route38x9,
    route38x10,
    route38x11,
    route38x12,
    route38x13,
    route38x14,
    route38x15,
    route38x16,
    route38x17,
    route38x18,
    route38x19,
    route38x20,
    route38x21,
    route38x22,
    route38x23,
    route38x24,
    route38x25,
    route38x26,
    route38x27,
    route38x28,
    route38x29,
    route38x30,
    route38x31,
    route38x32,
    route38x33,
    route38x34,
    route38x35,
    route38x36,
    route38x37,
    route38x38,
    route38x39,
    route38x40,
    route38x41,
    route38x42,
    route38x43,
    route38x44,
    route38x45,
    route38x46,
    route38x47,
    route38x48,
    route38x49,
    route38x50,
    route38x51,
    route38x52,
    route38x53,
    route38x54,
    route38x55,
    route38x56,
    route38x57,
    route38x58,
    route38x59,
    route38x60,
    route38x61,
    route38x62,
    route38x63,
    route38x64,
    route38x65,
    route38x66,
    route38x67,
    route38x68,
    route38x69,
    route38x70,
    route38x71,
    route38x72,
    route38x73,
    route38x74,
    route38x75,
    route38x76,
    route38x77,
    route38x78,
    route38x79,
    route38x80,
    route38x81,
    route38x82,
    route38x83,
    route38x84,
    route38x85,
    route38x86,
    route38x87,
    route38x88,
    route38x89,
    route38x90,
    route38x91,
    route38x92,
    route38x93,
    route38x94,
    route38x95,
    route38x96,
    route38x97,
    route38x98,
    route38x99,
    route38x100,
    route38x101,
    route38x102,
    route38x103,
    route38x104,
    route38x105,
    route38x106,
    route38x107,
    route38x108,
    route38x109,
    route38x110,
    route38x111,
    route38x112,
    route38x113,by simp⟩

#print axioms routeTable38_valid
end
end KiwiLean.S0047.FiniteCore
