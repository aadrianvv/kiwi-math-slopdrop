import KiwiLean.S0047.FiniteRouteAtoms27
import KiwiLean.S0047.FiniteRouteAtoms30
import KiwiLean.S0047.FiniteRouteAtoms37

/-! Column patterns restored from earlier source degrees at degree 43. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem routeMove43x0 : ([9,7,6,5,5,3,2,1,1]++[2]).Perm [10,8,6,5,5,3,2,1,1] ∨ ShortTurn ([9,7,6,5,5,3,2,1,1]++[2]) [10,8,6,5,5,3,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove43x1 : ([10,8,6,5,5,3,2,1,1]++[2]).Perm [10,8,6,5,5,3,2,2,1,1] ∨ ShortTurn ([10,8,6,5,5,3,2,1,1]++[2]) [10,8,6,5,5,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route43x0 : Reach 33 [1,1,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,5,3,2,1,1]) (y:=[1,1]) (Route.start 29)
    routeAtom2x11 routeMove43x0 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[1,1,1,1]) H0
    routeAtom2x11 routeMove43x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove43x2 : ([7,6,5,4,3,2,1]++[4,2,1]).Perm [10,8,6,5,3,2,1] ∨ ShortTurn ([7,6,5,4,3,2,1]++[4,2,1]) [10,8,6,5,3,2,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove43x3 : ([10,8,6,5,3,2,1]++[5,2,1]).Perm [10,8,6,5,5,3,2,2,1,1] ∨ ShortTurn ([10,8,6,5,3,2,1]++[5,2,1]) [10,8,6,5,5,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route43x1 : Reach 33 [4,4,4,3] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[4,3]) (Route.start 18)
    routeAtom421x43 routeMove43x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[4,4,4,3]) H0
    routeAtom521x44 routeMove43x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x2 : Reach 33 [5,4,3,3] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[4,3]) (Route.start 18)
    routeAtom421x43 routeMove43x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[5,4,3,3]) H0
    routeAtom521x53 routeMove43x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x3 : Reach 33 [5,4,4,2] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[5,2]) (Route.start 18)
    routeAtom421x52 routeMove43x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[5,4,4,2]) H0
    routeAtom521x44 routeMove43x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x4 : Reach 33 [5,5,3,2] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[5,2]) (Route.start 18)
    routeAtom421x52 routeMove43x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[5,5,3,2]) H0
    routeAtom521x53 routeMove43x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x5 : Reach 33 [6,4,4,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[6,1]) (Route.start 18)
    routeAtom421x61 routeMove43x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[6,4,4,1]) H0
    routeAtom521x44 routeMove43x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x6 : Reach 33 [6,5,3,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[6,1]) (Route.start 18)
    routeAtom421x61 routeMove43x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[6,5,3,1]) H0
    routeAtom521x53 routeMove43x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove43x4 : ([7,6,4,4,2,2,1]++[5,3,1]).Perm [10,8,6,5,3,2,1] ∨ ShortTurn ([7,6,4,4,2,2,1]++[5,3,1]) [10,8,6,5,3,2,1] :=
  Or.inr (by decide +kernel)

private theorem route43x7 : Reach 33 [5,4,4,4] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[5,4]) (Route.start 16)
    routeAtom531x54 routeMove43x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[5,4,4,4]) H0
    routeAtom521x44 routeMove43x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x8 : Reach 33 [5,5,4,3] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[5,4]) (Route.start 16)
    routeAtom531x54 routeMove43x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[5,5,4,3]) H0
    routeAtom521x53 routeMove43x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x9 : Reach 33 [6,4,4,3] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[6,3]) (Route.start 16)
    routeAtom531x63 routeMove43x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[6,4,4,3]) H0
    routeAtom521x44 routeMove43x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x10 : Reach 33 [6,5,3,3] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[6,3]) (Route.start 16)
    routeAtom531x63 routeMove43x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[6,5,3,3]) H0
    routeAtom521x53 routeMove43x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove43x5 : ([7,6,4,4,2,2,1]++[4,3,1]).Perm [10,8,6,5,2,2,1] ∨ ShortTurn ([7,6,4,4,2,2,1]++[4,3,1]) [10,8,6,5,2,2,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove43x6 : ([10,8,6,5,2,2,1]++[5,3,1]).Perm [10,8,6,5,5,3,2,2,1,1] ∨ ShortTurn ([10,8,6,5,2,2,1]++[5,3,1]) [10,8,6,5,5,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route43x11 : Reach 33 [6,5,4,2] := by
  have H0 := Route.step (v:=[10,8,6,5,2,2,1]) (y:=[6,2]) (Route.start 16)
    routeAtom431x62 routeMove43x5 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[6,5,4,2]) H0
    routeAtom531x54 routeMove43x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x12 : Reach 33 [6,6,3,2] := by
  have H0 := Route.step (v:=[10,8,6,5,2,2,1]) (y:=[6,2]) (Route.start 16)
    routeAtom431x62 routeMove43x5 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[6,6,3,2]) H0
    routeAtom531x63 routeMove43x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove43x7 : ([8,6,5,4,3,2,1,1]++[4,2]).Perm [10,8,6,5,3,2,1,1] ∨ ShortTurn ([8,6,5,4,3,2,1,1]++[4,2]) [10,8,6,5,3,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove43x8 : ([10,8,6,5,3,2,1,1]++[5,2]).Perm [10,8,6,5,5,3,2,2,1,1] ∨ ShortTurn ([10,8,6,5,3,2,1,1]++[5,2]) [10,8,6,5,5,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route43x13 : Reach 33 [3,3,3,2,2] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1,1]) (y:=[3,3]) (Route.start 20)
    routeAtom42x33 routeMove43x7 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[3,3,3,2,2]) H0
    routeAtom52x322 routeMove43x8 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x14 : Reach 33 [3,3,3,3,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1,1]) (y:=[3,3]) (Route.start 20)
    routeAtom42x33 routeMove43x7 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[3,3,3,3,1]) H0
    routeAtom52x331 routeMove43x8 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x15 : Reach 33 [4,3,3,3,2] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[4,3]) (Route.start 18)
    routeAtom421x43 routeMove43x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[4,3,3,3,2]) H0
    routeAtom521x332 routeMove43x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x16 : Reach 33 [4,4,3,2,2] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[4,3]) (Route.start 18)
    routeAtom421x43 routeMove43x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[4,4,3,2,2]) H0
    routeAtom521x422 routeMove43x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x17 : Reach 33 [4,4,3,3,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[4,3]) (Route.start 18)
    routeAtom421x43 routeMove43x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[4,4,3,3,1]) H0
    routeAtom521x431 routeMove43x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x18 : Reach 33 [4,4,4,2,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[4,2,1]) (Route.start 18)
    routeAtom421x421 routeMove43x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[4,4,4,2,1]) H0
    routeAtom521x44 routeMove43x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x19 : Reach 33 [5,3,3,2,2] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[5,2]) (Route.start 18)
    routeAtom421x52 routeMove43x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[5,3,3,2,2]) H0
    routeAtom521x332 routeMove43x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove43x9 : ([7,6,5,4,3,2,1]++[4,2]).Perm [9,8,6,5,3,2,1] ∨ ShortTurn ([7,6,5,4,3,2,1]++[4,2]) [9,8,6,5,3,2,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove43x10 : ([9,8,6,5,3,2,1]++[5,2,1]).Perm [10,8,6,5,5,3,2,2,1] ∨ ShortTurn ([9,8,6,5,3,2,1]++[5,2,1]) [10,8,6,5,5,3,2,2,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove43x11 : ([10,8,6,5,5,3,2,2,1]++[1]).Perm [10,8,6,5,5,3,2,2,1,1] ∨ ShortTurn ([10,8,6,5,5,3,2,2,1]++[1]) [10,8,6,5,5,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route43x20 : Reach 33 [5,3,3,3,1] := by
  have H0 := Route.step (v:=[9,8,6,5,3,2,1]) (y:=[3,3]) (Route.start 18)
    routeAtom42x33 routeMove43x9 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1]) (y:=[5,3,3,3]) H0
    routeAtom521x53 routeMove43x10 (by decide +kernel)
  have H2 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[5,3,3,3,1]) H1
    routeAtom1x1 routeMove43x11 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route43x21 : Reach 33 [5,4,2,2,2] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[5,2]) (Route.start 18)
    routeAtom421x52 routeMove43x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[5,4,2,2,2]) H0
    routeAtom521x422 routeMove43x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x22 : Reach 33 [5,4,3,2,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[4,3]) (Route.start 18)
    routeAtom421x43 routeMove43x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[5,4,3,2,1]) H0
    routeAtom521x521 routeMove43x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x23 : Reach 33 [5,4,4,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[5,1,1]) (Route.start 18)
    routeAtom421x511 routeMove43x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[5,4,4,1,1]) H0
    routeAtom521x44 routeMove43x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x24 : Reach 33 [5,5,2,2,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[5,2]) (Route.start 18)
    routeAtom421x52 routeMove43x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[5,5,2,2,1]) H0
    routeAtom521x521 routeMove43x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x25 : Reach 33 [5,5,3,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[5,1,1]) (Route.start 18)
    routeAtom421x511 routeMove43x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[5,5,3,1,1]) H0
    routeAtom521x53 routeMove43x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x26 : Reach 33 [6,3,3,2,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[6,1]) (Route.start 18)
    routeAtom421x61 routeMove43x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[6,3,3,2,1]) H0
    routeAtom521x332 routeMove43x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x27 : Reach 33 [6,4,2,2,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[6,1]) (Route.start 18)
    routeAtom421x61 routeMove43x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[6,4,2,2,1]) H0
    routeAtom521x422 routeMove43x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x28 : Reach 33 [6,4,3,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[4,3]) (Route.start 18)
    routeAtom421x43 routeMove43x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[6,4,3,1,1]) H0
    routeAtom521x611 routeMove43x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x29 : Reach 33 [6,5,2,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[5,2]) (Route.start 18)
    routeAtom421x52 routeMove43x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[6,5,2,1,1]) H0
    routeAtom521x611 routeMove43x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x30 : Reach 33 [6,6,1,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[6,1]) (Route.start 18)
    routeAtom421x61 routeMove43x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[6,6,1,1,1]) H0
    routeAtom521x611 routeMove43x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove43x12 : ([8,6,4,3,2,2,1,1]++[4,4]).Perm [10,8,6,5,2,2,1,1] ∨ ShortTurn ([8,6,4,3,2,2,1,1]++[4,4]) [10,8,6,5,2,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove43x13 : ([10,8,6,5,2,2,1,1]++[5,3]).Perm [10,8,6,5,5,3,2,2,1,1] ∨ ShortTurn ([10,8,6,5,2,2,1,1]++[5,3]) [10,8,6,5,5,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route43x31 : Reach 33 [4,4,3,3,2] := by
  have H0 := Route.step (v:=[10,8,6,5,2,2,1,1]) (y:=[4,4]) (Route.start 17)
    routeAtom44x44 routeMove43x12 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[4,4,3,3,2]) H0
    routeAtom53x332 routeMove43x13 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x32 : Reach 33 [4,4,4,2,2] := by
  have H0 := Route.step (v:=[10,8,6,5,2,2,1,1]) (y:=[4,4]) (Route.start 17)
    routeAtom44x44 routeMove43x12 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[4,4,4,2,2]) H0
    routeAtom53x422 routeMove43x13 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x33 : Reach 33 [4,4,3,3,3] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[3,3,3]) (Route.start 16)
    routeAtom531x333 routeMove43x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[4,4,3,3,3]) H0
    routeAtom521x44 routeMove43x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x34 : Reach 33 [4,4,4,4,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[4,4,1]) (Route.start 16)
    routeAtom531x441 routeMove43x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[4,4,4,4,1]) H0
    routeAtom521x44 routeMove43x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x35 : Reach 33 [5,3,3,3,3] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[3,3,3]) (Route.start 16)
    routeAtom531x333 routeMove43x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[5,3,3,3,3]) H0
    routeAtom521x53 routeMove43x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x36 : Reach 33 [5,4,4,3,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[5,4]) (Route.start 16)
    routeAtom531x54 routeMove43x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[5,4,4,3,1]) H0
    routeAtom521x431 routeMove43x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x37 : Reach 33 [5,5,3,3,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[5,3,1]) (Route.start 16)
    routeAtom531x531 routeMove43x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[5,5,3,3,1]) H0
    routeAtom521x53 routeMove43x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x38 : Reach 33 [5,5,4,2,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[5,4]) (Route.start 16)
    routeAtom531x54 routeMove43x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[5,5,4,2,1]) H0
    routeAtom521x521 routeMove43x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x39 : Reach 33 [6,3,3,3,2] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[6,3]) (Route.start 16)
    routeAtom531x63 routeMove43x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[6,3,3,3,2]) H0
    routeAtom521x332 routeMove43x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x40 : Reach 33 [6,4,3,2,2] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[6,3]) (Route.start 16)
    routeAtom531x63 routeMove43x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[6,4,3,2,2]) H0
    routeAtom521x422 routeMove43x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x41 : Reach 33 [6,4,3,3,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[6,3]) (Route.start 16)
    routeAtom531x63 routeMove43x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[6,4,3,3,1]) H0
    routeAtom521x431 routeMove43x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x42 : Reach 33 [6,5,2,2,2] := by
  have H0 := Route.step (v:=[10,8,6,5,2,2,1]) (y:=[6,2]) (Route.start 16)
    routeAtom431x62 routeMove43x5 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[6,5,2,2,2]) H0
    routeAtom531x522 routeMove43x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x43 : Reach 33 [6,5,4,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[5,4]) (Route.start 16)
    routeAtom531x54 routeMove43x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[6,5,4,1,1]) H0
    routeAtom521x611 routeMove43x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x44 : Reach 33 [6,6,2,2,1] := by
  have H0 := Route.step (v:=[10,8,6,5,2,2,1]) (y:=[6,2]) (Route.start 16)
    routeAtom431x62 routeMove43x5 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[6,6,2,2,1]) H0
    routeAtom531x621 routeMove43x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x45 : Reach 33 [6,6,3,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[6,3]) (Route.start 16)
    routeAtom531x63 routeMove43x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[6,6,3,1,1]) H0
    routeAtom521x611 routeMove43x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x46 : Reach 33 [3,3,2,2,2,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1,1]) (y:=[3,3]) (Route.start 20)
    routeAtom42x33 routeMove43x7 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[3,3,2,2,2,1]) H0
    routeAtom52x2221 routeMove43x8 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x47 : Reach 33 [3,3,3,2,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1,1]) (y:=[3,3]) (Route.start 20)
    routeAtom42x33 routeMove43x7 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[3,3,3,2,1,1]) H0
    routeAtom52x3211 routeMove43x8 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x48 : Reach 33 [4,3,2,2,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1,1]) (y:=[4,1,1]) (Route.start 20)
    routeAtom42x411 routeMove43x7 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[4,3,2,2,1,1]) H0
    routeAtom52x322 routeMove43x8 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x49 : Reach 33 [4,3,3,1,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1,1]) (y:=[3,3]) (Route.start 20)
    routeAtom42x33 routeMove43x7 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[4,3,3,1,1,1]) H0
    routeAtom52x4111 routeMove43x8 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x50 : Reach 33 [4,3,2,2,2,2] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[4,3]) (Route.start 18)
    routeAtom421x43 routeMove43x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[4,3,2,2,2,2]) H0
    routeAtom521x2222 routeMove43x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove43x14 : ([10,8,6,5,3,2,1]++[5,2]).Perm [10,8,6,5,5,3,2,2,1] ∨ ShortTurn ([10,8,6,5,3,2,1]++[5,2]) [10,8,6,5,5,3,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem route43x51 : Reach 33 [4,3,3,2,2,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[4,3]) (Route.start 18)
    routeAtom421x43 routeMove43x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1]) (y:=[4,3,3,2,2]) H0
    routeAtom52x322 routeMove43x14 (by decide +kernel)
  have H2 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[4,3,3,2,2,1]) H1
    routeAtom1x1 routeMove43x11 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route43x52 : Reach 33 [4,3,3,3,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[4,3]) (Route.start 18)
    routeAtom421x43 routeMove43x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1]) (y:=[4,3,3,3,1]) H0
    routeAtom52x331 routeMove43x14 (by decide +kernel)
  have H2 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[4,3,3,3,1,1]) H1
    routeAtom1x1 routeMove43x11 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route43x53 : Reach 33 [4,4,2,2,2,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[4,2,1]) (Route.start 18)
    routeAtom421x421 routeMove43x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[4,4,2,2,2,1]) H0
    routeAtom521x422 routeMove43x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x54 : Reach 33 [4,4,3,2,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[4,3]) (Route.start 18)
    routeAtom421x43 routeMove43x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[4,4,3,2,1,1]) H0
    routeAtom521x4211 routeMove43x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x55 : Reach 33 [4,4,4,1,1,1] := by
  have H0 := Route.step (v:=[9,8,6,5,3,2,1]) (y:=[4,1,1]) (Route.start 18)
    routeAtom42x411 routeMove43x9 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1]) (y:=[4,4,4,1,1]) H0
    routeAtom521x44 routeMove43x10 (by decide +kernel)
  have H2 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[4,4,4,1,1,1]) H1
    routeAtom1x1 routeMove43x11 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route43x56 : Reach 33 [5,2,2,2,2,2] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[5,2]) (Route.start 18)
    routeAtom421x52 routeMove43x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[5,2,2,2,2,2]) H0
    routeAtom521x2222 routeMove43x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x57 : Reach 33 [5,3,2,2,2,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[5,2]) (Route.start 18)
    routeAtom421x52 routeMove43x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1]) (y:=[5,3,2,2,2]) H0
    routeAtom52x322 routeMove43x14 (by decide +kernel)
  have H2 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[5,3,2,2,2,1]) H1
    routeAtom1x1 routeMove43x11 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route43x58 : Reach 33 [5,3,3,2,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[5,2]) (Route.start 18)
    routeAtom421x52 routeMove43x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1]) (y:=[5,3,3,2,1]) H0
    routeAtom52x331 routeMove43x14 (by decide +kernel)
  have H2 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[5,3,3,2,1,1]) H1
    routeAtom1x1 routeMove43x11 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route43x59 : Reach 33 [5,4,2,2,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[5,2]) (Route.start 18)
    routeAtom421x52 routeMove43x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[5,4,2,2,1,1]) H0
    routeAtom521x4211 routeMove43x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x60 : Reach 33 [5,4,3,1,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[4,3]) (Route.start 18)
    routeAtom421x43 routeMove43x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[5,4,3,1,1,1]) H0
    routeAtom521x5111 routeMove43x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x61 : Reach 33 [5,5,2,1,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[5,2]) (Route.start 18)
    routeAtom421x52 routeMove43x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[5,5,2,1,1,1]) H0
    routeAtom521x5111 routeMove43x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x62 : Reach 33 [6,2,2,2,2,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[6,1]) (Route.start 18)
    routeAtom421x61 routeMove43x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[6,2,2,2,2,1]) H0
    routeAtom521x2222 routeMove43x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x63 : Reach 33 [6,3,2,2,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[6,1]) (Route.start 18)
    routeAtom421x61 routeMove43x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1]) (y:=[6,3,2,2,1]) H0
    routeAtom52x322 routeMove43x14 (by decide +kernel)
  have H2 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[6,3,2,2,1,1]) H1
    routeAtom1x1 routeMove43x11 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route43x64 : Reach 33 [6,3,3,1,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[6,1]) (Route.start 18)
    routeAtom421x61 routeMove43x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1]) (y:=[6,3,3,1,1]) H0
    routeAtom52x331 routeMove43x14 (by decide +kernel)
  have H2 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[6,3,3,1,1,1]) H1
    routeAtom1x1 routeMove43x11 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route43x65 : Reach 33 [6,4,2,1,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[6,1]) (Route.start 18)
    routeAtom421x61 routeMove43x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[6,4,2,1,1,1]) H0
    routeAtom521x4211 routeMove43x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x66 : Reach 33 [4,3,3,2,2,2] := by
  have H0 := Route.step (v:=[10,8,6,5,2,2,1,1]) (y:=[4,2,2]) (Route.start 17)
    routeAtom44x422 routeMove43x12 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[4,3,3,2,2,2]) H0
    routeAtom53x332 routeMove43x13 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x67 : Reach 33 [4,4,2,2,2,2] := by
  have H0 := Route.step (v:=[10,8,6,5,2,2,1,1]) (y:=[4,4]) (Route.start 17)
    routeAtom44x44 routeMove43x12 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[4,4,2,2,2,2]) H0
    routeAtom53x2222 routeMove43x13 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x68 : Reach 33 [3,3,3,3,3,2] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[3,3,3]) (Route.start 16)
    routeAtom531x333 routeMove43x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[3,3,3,3,3,2]) H0
    routeAtom521x332 routeMove43x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x69 : Reach 33 [5,5,4,1,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[5,4]) (Route.start 16)
    routeAtom531x54 routeMove43x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[5,5,4,1,1,1]) H0
    routeAtom521x5111 routeMove43x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x70 : Reach 33 [6,3,2,2,2,2] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[6,3]) (Route.start 16)
    routeAtom531x63 routeMove43x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[6,3,2,2,2,2]) H0
    routeAtom521x2222 routeMove43x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x71 : Reach 33 [6,3,3,3,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[6,3]) (Route.start 16)
    routeAtom531x63 routeMove43x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[6,3,3,3,1,1]) H0
    routeAtom521x3311 routeMove43x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove43x15 : ([6,5,4,4,2,1]++[4,2,2,1]).Perm [10,8,5,5,2,1] ∨ ShortTurn ([6,5,4,4,2,1]++[4,2,2,1]) [10,8,5,5,2,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove43x16 : ([10,8,5,5,2,1]++[6,3]).Perm [10,8,6,5,5,3,2,1] ∨ ShortTurn ([10,8,5,5,2,1]++[6,3]) [10,8,6,5,5,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem routeMove43x17 : ([10,8,6,5,5,3,2,1]++[2,1]).Perm [10,8,6,5,5,3,2,2,1,1] ∨ ShortTurn ([10,8,6,5,5,3,2,1]++[2,1]) [10,8,6,5,5,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route43x72 : Reach 33 [6,3,3,3,3,3] := by
  have H0 := Route.step (v:=[10,8,5,5,2,1]) (y:=[6,3]) (Route.start 12)
    routeAtom4221x63 routeMove43x15 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,1]) (y:=[6,3,3,3,3]) H0
    routeAtom63x333 routeMove43x16 (by decide +kernel)
  have H2 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[6,3,3,3,3,3]) H1
    routeAtom21x3 routeMove43x17 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route43x73 : Reach 33 [7,3,3,3,3,2] := by
  have H0 := Route.step (v:=[10,8,5,5,2,1]) (y:=[7,2]) (Route.start 12)
    routeAtom4221x72 routeMove43x15 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,1]) (y:=[7,3,3,3,2]) H0
    routeAtom63x333 routeMove43x16 (by decide +kernel)
  have H2 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[7,3,3,3,3,2]) H1
    routeAtom21x3 routeMove43x17 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route43x74 : Reach 33 [3,2,2,2,2,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1,1]) (y:=[3,2,1]) (Route.start 20)
    routeAtom42x321 routeMove43x7 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[3,2,2,2,2,1,1]) H0
    routeAtom52x2221 routeMove43x8 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x75 : Reach 33 [3,3,2,2,1,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1,1]) (y:=[3,3]) (Route.start 20)
    routeAtom42x33 routeMove43x7 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[3,3,2,2,1,1,1]) H0
    routeAtom52x22111 routeMove43x8 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x76 : Reach 33 [4,2,2,2,1,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1,1]) (y:=[4,1,1]) (Route.start 20)
    routeAtom42x411 routeMove43x7 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[4,2,2,2,1,1,1]) H0
    routeAtom52x2221 routeMove43x8 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x77 : Reach 33 [3,2,2,2,2,2,2] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[3,2,2]) (Route.start 18)
    routeAtom421x322 routeMove43x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[3,2,2,2,2,2,2]) H0
    routeAtom521x2222 routeMove43x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x78 : Reach 33 [4,2,2,2,2,2,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[4,2,1]) (Route.start 18)
    routeAtom421x421 routeMove43x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[4,2,2,2,2,2,1]) H0
    routeAtom521x2222 routeMove43x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x79 : Reach 33 [4,4,2,2,1,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[4,2,1]) (Route.start 18)
    routeAtom421x421 routeMove43x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[4,4,2,2,1,1,1]) H0
    routeAtom521x4211 routeMove43x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x80 : Reach 33 [5,2,2,2,2,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[5,2]) (Route.start 18)
    routeAtom421x52 routeMove43x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1]) (y:=[5,2,2,2,2,1]) H0
    routeAtom52x2221 routeMove43x14 (by decide +kernel)
  have H2 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[5,2,2,2,2,1,1]) H1
    routeAtom1x1 routeMove43x11 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route43x81 : Reach 33 [5,3,2,2,1,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[5,2]) (Route.start 18)
    routeAtom421x52 routeMove43x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1]) (y:=[5,3,2,2,1,1]) H0
    routeAtom52x3211 routeMove43x14 (by decide +kernel)
  have H2 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[5,3,2,2,1,1,1]) H1
    routeAtom1x1 routeMove43x11 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route43x82 : Reach 33 [6,2,2,2,1,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[6,1]) (Route.start 18)
    routeAtom421x61 routeMove43x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1]) (y:=[6,2,2,2,1,1]) H0
    routeAtom52x2221 routeMove43x14 (by decide +kernel)
  have H2 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[6,2,2,2,1,1,1]) H1
    routeAtom1x1 routeMove43x11 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route43x83 : Reach 33 [3,3,2,2,2,2,2] := by
  have H0 := Route.step (v:=[10,8,6,5,2,2,1,1]) (y:=[2,2,2,2]) (Route.start 17)
    routeAtom44x2222 routeMove43x12 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[3,3,2,2,2,2,2]) H0
    routeAtom53x332 routeMove43x13 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x84 : Reach 33 [4,2,2,2,2,2,2] := by
  have H0 := Route.step (v:=[10,8,6,5,2,2,1,1]) (y:=[4,2,2]) (Route.start 17)
    routeAtom44x422 routeMove43x12 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[4,2,2,2,2,2,2]) H0
    routeAtom53x2222 routeMove43x13 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove43x18 : ([7,5,4,4,2,1,1]++[4,3,2]).Perm [10,8,6,5,2,1,1] ∨ ShortTurn ([7,5,4,4,2,1,1]++[4,3,2]) [10,8,6,5,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove43x19 : ([10,8,6,5,2,1,1]++[5,3]).Perm [10,8,6,5,5,3,2,1,1] ∨ ShortTurn ([10,8,6,5,2,1,1]++[5,3]) [10,8,6,5,5,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route43x85 : Reach 33 [7,3,3,2,2,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,2,1,1]) (y:=[7,2]) (Route.start 14)
    routeAtom432x72 routeMove43x18 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,1,1]) (y:=[7,3,3,2,2]) H0
    routeAtom53x332 routeMove43x19 (by decide +kernel)
  have H2 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[7,3,3,2,2,1,1]) H1
    routeAtom2x11 routeMove43x1 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route43x86 : Reach 33 [7,4,2,2,2,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,2,1,1]) (y:=[7,2]) (Route.start 14)
    routeAtom432x72 routeMove43x18 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,1,1]) (y:=[7,4,2,2,2]) H0
    routeAtom53x422 routeMove43x19 (by decide +kernel)
  have H2 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[7,4,2,2,2,1,1]) H1
    routeAtom2x11 routeMove43x1 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route43x87 : Reach 33 [7,4,3,2,1,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,2,1,1]) (y:=[7,2]) (Route.start 14)
    routeAtom432x72 routeMove43x18 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,1,1]) (y:=[7,4,3,2,1]) H0
    routeAtom53x431 routeMove43x19 (by decide +kernel)
  have H2 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[7,4,3,2,1,1,1]) H1
    routeAtom2x11 routeMove43x1 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route43x88 : Reach 33 [8,3,3,2,1,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,2,1,1]) (y:=[8,1]) (Route.start 14)
    routeAtom432x81 routeMove43x18 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,1,1]) (y:=[8,3,3,2,1]) H0
    routeAtom53x332 routeMove43x19 (by decide +kernel)
  have H2 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[8,3,3,2,1,1,1]) H1
    routeAtom2x11 routeMove43x1 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route43x89 : Reach 33 [8,4,2,2,1,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,2,1,1]) (y:=[8,1]) (Route.start 14)
    routeAtom432x81 routeMove43x18 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,1,1]) (y:=[8,4,2,2,1]) H0
    routeAtom53x422 routeMove43x19 (by decide +kernel)
  have H2 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[8,4,2,2,1,1,1]) H1
    routeAtom2x11 routeMove43x1 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem routeMove43x20 : ([6,5,4,4,2,1]++[6,3]).Perm [8,7,6,5,3,2] ∨ ShortTurn ([6,5,4,4,2,1]++[6,3]) [8,7,6,5,3,2] :=
  Or.inr (by decide +kernel)

private theorem routeMove43x21 : ([8,7,6,5,3,2]++[5,2,1,1]).Perm [10,8,6,5,5,3,2,1] ∨ ShortTurn ([8,7,6,5,3,2]++[5,2,1,1]) [10,8,6,5,5,3,2,1] :=
  Or.inr (by decide +kernel)

private theorem route43x90 : Reach 33 [3,3,3,3,3,3,3] := by
  have H0 := Route.step (v:=[8,7,6,5,3,2]) (y:=[3,3,3]) (Route.start 12)
    routeAtom63x333 routeMove43x20 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,1]) (y:=[3,3,3,3,3,3]) H0
    routeAtom5211x333 routeMove43x21 (by decide +kernel)
  have H2 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[3,3,3,3,3,3,3]) H1
    routeAtom21x3 routeMove43x17 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route43x91 : Reach 33 [7,3,3,2,2,2,2] := by
  have H0 := Route.step (v:=[10,8,5,5,2,1]) (y:=[7,2]) (Route.start 12)
    routeAtom4221x72 routeMove43x15 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,1]) (y:=[7,3,2,2,2,2]) H0
    routeAtom63x3222 routeMove43x16 (by decide +kernel)
  have H2 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[7,3,3,2,2,2,2]) H1
    routeAtom21x3 routeMove43x17 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route43x92 : Reach 33 [7,4,3,2,2,2,1] := by
  have H0 := Route.step (v:=[10,8,5,5,2,1]) (y:=[7,2]) (Route.start 12)
    routeAtom4221x72 routeMove43x15 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,1]) (y:=[7,4,2,2,2,1]) H0
    routeAtom63x4221 routeMove43x16 (by decide +kernel)
  have H2 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[7,4,3,2,2,2,1]) H1
    routeAtom21x3 routeMove43x17 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route43x93 : Reach 33 [7,4,3,3,2,1,1] := by
  have H0 := Route.step (v:=[10,8,5,5,2,1]) (y:=[7,2]) (Route.start 12)
    routeAtom4221x72 routeMove43x15 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,1]) (y:=[7,4,3,2,1,1]) H0
    routeAtom63x4311 routeMove43x16 (by decide +kernel)
  have H2 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[7,4,3,3,2,1,1]) H1
    routeAtom21x3 routeMove43x17 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem routeMove43x22 : ([6,5,4,4,2,1]++[4,3,2]).Perm [9,8,6,5,2,1] ∨ ShortTurn ([6,5,4,4,2,1]++[4,3,2]) [9,8,6,5,2,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove43x23 : ([9,8,6,5,2,1]++[5,3,1]).Perm [9,8,6,5,5,3,2,1,1] ∨ ShortTurn ([9,8,6,5,2,1]++[5,3,1]) [9,8,6,5,5,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem routeMove43x24 : ([9,8,6,5,5,3,2,1,1]++[2]).Perm [10,8,6,5,5,3,2,2,1] ∨ ShortTurn ([9,8,6,5,5,3,2,1,1]++[2]) [10,8,6,5,5,3,2,2,1] :=
  Or.inr (by decide +kernel)

private theorem route43x94 : Reach 33 [7,5,4,2,1,1,1] := by
  have H0 := Route.step (v:=[9,8,6,5,2,1]) (y:=[7,2]) (Route.start 12)
    routeAtom432x72 routeMove43x22 (by decide +kernel)
  have H1 := Route.step (v:=[9,8,6,5,5,3,2,1,1]) (y:=[7,5,4,2]) H0
    routeAtom531x54 routeMove43x23 (by decide +kernel)
  have H2 := Route.step (v:=[10,8,6,5,5,3,2,2,1]) (y:=[7,5,4,2,1,1]) H1
    routeAtom2x11 routeMove43x24 (by decide +kernel)
  have H3 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[7,5,4,2,1,1,1]) H2
    routeAtom1x1 routeMove43x11 (by decide +kernel)
  exact Route.reach H3 (by decide)

private theorem route43x95 : Reach 33 [7,6,3,2,1,1,1] := by
  have H0 := Route.step (v:=[9,8,6,5,2,1]) (y:=[7,2]) (Route.start 12)
    routeAtom432x72 routeMove43x22 (by decide +kernel)
  have H1 := Route.step (v:=[9,8,6,5,5,3,2,1,1]) (y:=[7,6,3,2]) H0
    routeAtom531x63 routeMove43x23 (by decide +kernel)
  have H2 := Route.step (v:=[10,8,6,5,5,3,2,2,1]) (y:=[7,6,3,2,1,1]) H1
    routeAtom2x11 routeMove43x24 (by decide +kernel)
  have H3 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[7,6,3,2,1,1,1]) H2
    routeAtom1x1 routeMove43x11 (by decide +kernel)
  exact Route.reach H3 (by decide)

private theorem routeMove43x25 : ([5,4,3,2,1]++[4,4]).Perm [7,6,5,4,1] ∨ ShortTurn ([5,4,3,2,1]++[4,4]) [7,6,5,4,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove43x26 : ([7,6,5,4,1]++[4,3,1]).Perm [8,6,6,5,3,2,1] ∨ ShortTurn ([7,6,5,4,1]++[4,3,1]) [8,6,6,5,3,2,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove43x27 : ([8,6,6,5,3,2,1]++[5,2,1]).Perm [10,8,6,5,5,3,1,1] ∨ ShortTurn ([8,6,6,5,3,2,1]++[5,2,1]) [10,8,6,5,5,3,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove43x28 : ([10,8,6,5,5,3,1,1]++[2,2]).Perm [10,8,6,5,5,3,2,2,1,1] ∨ ShortTurn ([10,8,6,5,5,3,1,1]++[2,2]) [10,8,6,5,5,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route43x96 : Reach 33 [4,4,4,4,4,4,4] := by
  have H0 := Route.step (v:=[7,6,5,4,1]) (y:=[4,4]) (Route.start 5)
    routeAtom44x44 routeMove43x25 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,3,2,1]) (y:=[4,4,4,4]) H0
    routeAtom431x44 routeMove43x26 (by decide +kernel)
  have H2 := Route.step (v:=[10,8,6,5,5,3,1,1]) (y:=[4,4,4,4,4,4]) H1
    routeAtom521x44 routeMove43x27 (by decide +kernel)
  have H3 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[4,4,4,4,4,4,4]) H2
    routeAtom22x4 routeMove43x28 (by decide +kernel)
  exact Route.reach H3 (by decide)

private theorem route43x97 : Reach 33 [6,4,4,4,4,4,2] := by
  have H0 := Route.step (v:=[7,6,5,4,1]) (y:=[4,4]) (Route.start 5)
    routeAtom44x44 routeMove43x25 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,3,2,1]) (y:=[6,4,4,2]) H0
    routeAtom431x62 routeMove43x26 (by decide +kernel)
  have H2 := Route.step (v:=[10,8,6,5,5,3,1,1]) (y:=[6,4,4,4,4,2]) H1
    routeAtom521x44 routeMove43x27 (by decide +kernel)
  have H3 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[6,4,4,4,4,4,2]) H2
    routeAtom22x4 routeMove43x28 (by decide +kernel)
  exact Route.reach H3 (by decide)

private theorem routeMove43x29 : ([5,4,3,2,1]++[4,4,1]).Perm [5,4,4,4,3,2,1,1] ∨ ShortTurn ([5,4,3,2,1]++[4,4,1]) [5,4,4,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem routeMove43x30 : ([5,4,4,4,3,2,1,1]++[4,2]).Perm [10,8,6,5,1] ∨ ShortTurn ([5,4,4,4,3,2,1,1]++[4,2]) [10,8,6,5,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove43x31 : ([10,8,6,5,1]++[5,3,1]).Perm [10,8,6,5,5,3,1,1] ∨ ShortTurn ([10,8,6,5,1]++[5,3,1]) [10,8,6,5,5,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem route43x98 : Reach 33 [6,6,4,3,3,3,3] := by
  have H0 := Route.step (v:=[5,4,4,4,3,2,1,1]) (y:=[6,3]) (Route.start 5)
    routeAtom441x63 routeMove43x29 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,1]) (y:=[6,3,3,3]) H0
    routeAtom42x33 routeMove43x30 (by decide +kernel)
  have H2 := Route.step (v:=[10,8,6,5,5,3,1,1]) (y:=[6,6,3,3,3,3]) H1
    routeAtom531x63 routeMove43x31 (by decide +kernel)
  have H3 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[6,6,4,3,3,3,3]) H2
    routeAtom22x4 routeMove43x28 (by decide +kernel)
  exact Route.reach H3 (by decide)

private theorem route43x99 : Reach 33 [2,2,2,2,2,1,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1,1]) (y:=[2,2,1,1]) (Route.start 20)
    routeAtom42x2211 routeMove43x7 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[2,2,2,2,2,1,1,1]) H0
    routeAtom52x2221 routeMove43x8 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x100 : Reach 33 [2,2,2,2,2,2,2,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[2,2,2,1]) (Route.start 18)
    routeAtom421x2221 routeMove43x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[2,2,2,2,2,2,2,1]) H0
    routeAtom521x2222 routeMove43x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x101 : Reach 33 [2,2,2,2,2,2,2,2] := by
  have H0 := Route.step (v:=[10,8,6,5,2,2,1,1]) (y:=[2,2,2,2]) (Route.start 17)
    routeAtom44x2222 routeMove43x12 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[2,2,2,2,2,2,2,2]) H0
    routeAtom53x2222 routeMove43x13 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route43x102 : Reach 33 [7,2,2,2,2,2,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,2,1,1]) (y:=[7,2]) (Route.start 14)
    routeAtom432x72 routeMove43x18 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,1,1]) (y:=[7,2,2,2,2,2]) H0
    routeAtom53x2222 routeMove43x19 (by decide +kernel)
  have H2 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[7,2,2,2,2,2,1,1]) H1
    routeAtom2x11 routeMove43x1 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route43x103 : Reach 33 [7,3,2,2,2,1,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,2,1,1]) (y:=[7,2]) (Route.start 14)
    routeAtom432x72 routeMove43x18 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,1,1]) (y:=[7,3,2,2,2,1]) H0
    routeAtom53x3221 routeMove43x19 (by decide +kernel)
  have H2 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[7,3,2,2,2,1,1,1]) H1
    routeAtom2x11 routeMove43x1 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route43x104 : Reach 33 [8,2,2,2,2,1,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,2,1,1]) (y:=[8,1]) (Route.start 14)
    routeAtom432x81 routeMove43x18 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,1,1]) (y:=[8,2,2,2,2,1]) H0
    routeAtom53x2222 routeMove43x19 (by decide +kernel)
  have H2 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[8,2,2,2,2,1,1,1]) H1
    routeAtom2x11 routeMove43x1 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem routeMove43x32 : ([10,8,5,5,2,1]++[6,2]).Perm [10,8,6,5,5,2,2,1] ∨ ShortTurn ([10,8,5,5,2,1]++[6,2]) [10,8,6,5,5,2,2,1] :=
  Or.inl (by decide +kernel)

private theorem routeMove43x33 : ([10,8,6,5,5,2,2,1]++[3,1]).Perm [10,8,6,5,5,3,2,2,1,1] ∨ ShortTurn ([10,8,6,5,5,2,2,1]++[3,1]) [10,8,6,5,5,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route43x105 : Reach 33 [7,2,2,2,2,2,2,2] := by
  have H0 := Route.step (v:=[10,8,5,5,2,1]) (y:=[7,2]) (Route.start 12)
    routeAtom4221x72 routeMove43x15 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,2,2,1]) (y:=[7,2,2,2,2,2]) H0
    routeAtom62x2222 routeMove43x32 (by decide +kernel)
  have H2 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[7,2,2,2,2,2,2,2]) H1
    routeAtom31x22 routeMove43x33 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route43x106 : Reach 33 [7,3,2,2,2,2,2,1] := by
  have H0 := Route.step (v:=[10,8,5,5,2,1]) (y:=[7,2]) (Route.start 12)
    routeAtom4221x72 routeMove43x15 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,3,2,1]) (y:=[7,3,2,2,2,2]) H0
    routeAtom63x3222 routeMove43x16 (by decide +kernel)
  have H2 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[7,3,2,2,2,2,2,1]) H1
    routeAtom21x21 routeMove43x17 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem routeMove43x34 : ([10,8,5,5,2,1]++[6,2,1]).Perm [10,8,6,5,5,2,2,1,1] ∨ ShortTurn ([10,8,5,5,2,1]++[6,2,1]) [10,8,6,5,5,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem routeMove43x35 : ([10,8,6,5,5,2,2,1,1]++[3]).Perm [10,8,6,5,5,3,2,2,1,1] ∨ ShortTurn ([10,8,6,5,5,2,2,1,1]++[3]) [10,8,6,5,5,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route43x107 : Reach 33 [7,5,2,2,2,1,1,1] := by
  have H0 := Route.step (v:=[10,8,5,5,2,1]) (y:=[7,2]) (Route.start 12)
    routeAtom4221x72 routeMove43x15 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,2,2,1,1]) (y:=[7,5,2,2,2]) H0
    routeAtom621x522 routeMove43x34 (by decide +kernel)
  have H2 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[7,5,2,2,2,1,1,1]) H1
    routeAtom3x111 routeMove43x35 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route43x108 : Reach 33 [8,2,2,2,2,2,2,1] := by
  have H0 := Route.step (v:=[10,8,5,5,2,1]) (y:=[8,1]) (Route.start 12)
    routeAtom4221x81 routeMove43x15 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,5,2,2,1]) (y:=[8,2,2,2,2,1]) H0
    routeAtom62x2222 routeMove43x32 (by decide +kernel)
  have H2 := Route.step (v:=[10,8,6,5,5,3,2,2,1,1]) (y:=[8,2,2,2,2,2,2,1]) H1
    routeAtom31x22 routeMove43x33 (by decide +kernel)
  exact Route.reach H2 (by decide)

def routeTable43 : List (List ℕ) := [
  [1,1,1,1],
  [4,4,4,3],
  [5,4,3,3],
  [5,4,4,2],
  [5,5,3,2],
  [6,4,4,1],
  [6,5,3,1],
  [5,4,4,4],
  [5,5,4,3],
  [6,4,4,3],
  [6,5,3,3],
  [6,5,4,2],
  [6,6,3,2],
  [3,3,3,2,2],
  [3,3,3,3,1],
  [4,3,3,3,2],
  [4,4,3,2,2],
  [4,4,3,3,1],
  [4,4,4,2,1],
  [5,3,3,2,2],
  [5,3,3,3,1],
  [5,4,2,2,2],
  [5,4,3,2,1],
  [5,4,4,1,1],
  [5,5,2,2,1],
  [5,5,3,1,1],
  [6,3,3,2,1],
  [6,4,2,2,1],
  [6,4,3,1,1],
  [6,5,2,1,1],
  [6,6,1,1,1],
  [4,4,3,3,2],
  [4,4,4,2,2],
  [4,4,3,3,3],
  [4,4,4,4,1],
  [5,3,3,3,3],
  [5,4,4,3,1],
  [5,5,3,3,1],
  [5,5,4,2,1],
  [6,3,3,3,2],
  [6,4,3,2,2],
  [6,4,3,3,1],
  [6,5,2,2,2],
  [6,5,4,1,1],
  [6,6,2,2,1],
  [6,6,3,1,1],
  [3,3,2,2,2,1],
  [3,3,3,2,1,1],
  [4,3,2,2,1,1],
  [4,3,3,1,1,1],
  [4,3,2,2,2,2],
  [4,3,3,2,2,1],
  [4,3,3,3,1,1],
  [4,4,2,2,2,1],
  [4,4,3,2,1,1],
  [4,4,4,1,1,1],
  [5,2,2,2,2,2],
  [5,3,2,2,2,1],
  [5,3,3,2,1,1],
  [5,4,2,2,1,1],
  [5,4,3,1,1,1],
  [5,5,2,1,1,1],
  [6,2,2,2,2,1],
  [6,3,2,2,1,1],
  [6,3,3,1,1,1],
  [6,4,2,1,1,1],
  [4,3,3,2,2,2],
  [4,4,2,2,2,2],
  [3,3,3,3,3,2],
  [5,5,4,1,1,1],
  [6,3,2,2,2,2],
  [6,3,3,3,1,1],
  [6,3,3,3,3,3],
  [7,3,3,3,3,2],
  [3,2,2,2,2,1,1],
  [3,3,2,2,1,1,1],
  [4,2,2,2,1,1,1],
  [3,2,2,2,2,2,2],
  [4,2,2,2,2,2,1],
  [4,4,2,2,1,1,1],
  [5,2,2,2,2,1,1],
  [5,3,2,2,1,1,1],
  [6,2,2,2,1,1,1],
  [3,3,2,2,2,2,2],
  [4,2,2,2,2,2,2],
  [7,3,3,2,2,1,1],
  [7,4,2,2,2,1,1],
  [7,4,3,2,1,1,1],
  [8,3,3,2,1,1,1],
  [8,4,2,2,1,1,1],
  [3,3,3,3,3,3,3],
  [7,3,3,2,2,2,2],
  [7,4,3,2,2,2,1],
  [7,4,3,3,2,1,1],
  [7,5,4,2,1,1,1],
  [7,6,3,2,1,1,1],
  [4,4,4,4,4,4,4],
  [6,4,4,4,4,4,2],
  [6,6,4,3,3,3,3],
  [2,2,2,2,2,1,1,1],
  [2,2,2,2,2,2,2,1],
  [2,2,2,2,2,2,2,2],
  [7,2,2,2,2,2,1,1],
  [7,3,2,2,2,1,1,1],
  [8,2,2,2,2,1,1,1],
  [7,2,2,2,2,2,2,2],
  [7,3,2,2,2,2,2,1],
  [7,5,2,2,2,1,1,1],
  [8,2,2,2,2,2,2,1]]

theorem routeTable43_valid : ∀ w ∈ routeTable43, Reach 33 w := by
  simp only [routeTable43,List.forall_mem_cons]
  exact ⟨route43x0,
    route43x1,
    route43x2,
    route43x3,
    route43x4,
    route43x5,
    route43x6,
    route43x7,
    route43x8,
    route43x9,
    route43x10,
    route43x11,
    route43x12,
    route43x13,
    route43x14,
    route43x15,
    route43x16,
    route43x17,
    route43x18,
    route43x19,
    route43x20,
    route43x21,
    route43x22,
    route43x23,
    route43x24,
    route43x25,
    route43x26,
    route43x27,
    route43x28,
    route43x29,
    route43x30,
    route43x31,
    route43x32,
    route43x33,
    route43x34,
    route43x35,
    route43x36,
    route43x37,
    route43x38,
    route43x39,
    route43x40,
    route43x41,
    route43x42,
    route43x43,
    route43x44,
    route43x45,
    route43x46,
    route43x47,
    route43x48,
    route43x49,
    route43x50,
    route43x51,
    route43x52,
    route43x53,
    route43x54,
    route43x55,
    route43x56,
    route43x57,
    route43x58,
    route43x59,
    route43x60,
    route43x61,
    route43x62,
    route43x63,
    route43x64,
    route43x65,
    route43x66,
    route43x67,
    route43x68,
    route43x69,
    route43x70,
    route43x71,
    route43x72,
    route43x73,
    route43x74,
    route43x75,
    route43x76,
    route43x77,
    route43x78,
    route43x79,
    route43x80,
    route43x81,
    route43x82,
    route43x83,
    route43x84,
    route43x85,
    route43x86,
    route43x87,
    route43x88,
    route43x89,
    route43x90,
    route43x91,
    route43x92,
    route43x93,
    route43x94,
    route43x95,
    route43x96,
    route43x97,
    route43x98,
    route43x99,
    route43x100,
    route43x101,
    route43x102,
    route43x103,
    route43x104,
    route43x105,
    route43x106,
    route43x107,
    route43x108,by simp⟩

#print axioms routeTable43_valid
end
end KiwiLean.S0047.FiniteCore
