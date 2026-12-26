import KiwiLean.S0047.FiniteRouteAtoms27
import KiwiLean.S0047.FiniteRouteAtoms30
import KiwiLean.S0047.FiniteRouteAtoms37

/-! Column patterns restored from earlier source degrees at degree 41. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem routeMove41x0 : ([9,7,6,5,5,3,2,1,1]++[1]).Perm [10,7,6,5,5,3,2,1,1] ∨ ShortTurn ([9,7,6,5,5,3,2,1,1]++[1]) [10,7,6,5,5,3,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove41x1 : ([10,7,6,5,5,3,2,1,1]++[1]).Perm [10,7,6,5,5,3,2,1,1,1] ∨ ShortTurn ([10,7,6,5,5,3,2,1,1]++[1]) [10,7,6,5,5,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route41x0 : Reach 31 [1,1] := by
  have H0 := Route.step (v:=[10,7,6,5,5,3,2,1,1]) (y:=[1]) (Route.start 29)
    routeAtom1x1 routeMove41x0 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[1,1]) H0
    routeAtom1x1 routeMove41x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove41x2 : ([7,5,4,4,2,1,1]++[5,3,1]).Perm [10,7,6,5,3,1,1] ∨ ShortTurn ([7,5,4,4,2,1,1]++[5,3,1]) [10,7,6,5,3,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove41x3 : ([10,7,6,5,3,1,1]++[5,2,1]).Perm [10,7,6,5,5,3,2,1,1,1] ∨ ShortTurn ([10,7,6,5,3,1,1]++[5,2,1]) [10,7,6,5,5,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route41x1 : Reach 31 [5,4,4,4] := by
  have H0 := Route.step (v:=[10,7,6,5,3,1,1]) (y:=[5,4]) (Route.start 14)
    routeAtom531x54 routeMove41x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[5,4,4,4]) H0
    routeAtom521x44 routeMove41x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route41x2 : Reach 31 [5,5,4,3] := by
  have H0 := Route.step (v:=[10,7,6,5,3,1,1]) (y:=[5,4]) (Route.start 14)
    routeAtom531x54 routeMove41x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[5,5,4,3]) H0
    routeAtom521x53 routeMove41x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route41x3 : Reach 31 [6,4,4,3] := by
  have H0 := Route.step (v:=[10,7,6,5,3,1,1]) (y:=[6,3]) (Route.start 14)
    routeAtom531x63 routeMove41x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[6,4,4,3]) H0
    routeAtom521x44 routeMove41x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route41x4 : Reach 31 [6,5,3,3] := by
  have H0 := Route.step (v:=[10,7,6,5,3,1,1]) (y:=[6,3]) (Route.start 14)
    routeAtom531x63 routeMove41x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[6,5,3,3]) H0
    routeAtom521x53 routeMove41x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove41x4 : ([7,5,4,4,2,1,1]++[4,3,1]).Perm [10,7,6,5,2,1,1] ∨ ShortTurn ([7,5,4,4,2,1,1]++[4,3,1]) [10,7,6,5,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove41x5 : ([10,7,6,5,2,1,1]++[5,3,1]).Perm [10,7,6,5,5,3,2,1,1,1] ∨ ShortTurn ([10,7,6,5,2,1,1]++[5,3,1]) [10,7,6,5,5,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route41x5 : Reach 31 [6,5,4,2] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1]) (y:=[6,2]) (Route.start 14)
    routeAtom431x62 routeMove41x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[6,5,4,2]) H0
    routeAtom531x54 routeMove41x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route41x6 : Reach 31 [6,6,3,2] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1]) (y:=[6,2]) (Route.start 14)
    routeAtom431x62 routeMove41x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[6,6,3,2]) H0
    routeAtom531x63 routeMove41x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove41x6 : ([7,5,4,3,2,1,1]++[4,4,1]).Perm [10,7,6,5,2,1,1] ∨ ShortTurn ([7,5,4,3,2,1,1]++[4,4,1]) [10,7,6,5,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem route41x7 : Reach 31 [5,5,4,4] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1]) (y:=[5,4]) (Route.start 13)
    routeAtom441x54 routeMove41x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[5,5,4,4]) H0
    routeAtom531x54 routeMove41x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route41x8 : Reach 31 [6,5,4,3] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1]) (y:=[5,4]) (Route.start 13)
    routeAtom441x54 routeMove41x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[6,5,4,3]) H0
    routeAtom531x63 routeMove41x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route41x9 : Reach 31 [6,6,3,3] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1]) (y:=[6,3]) (Route.start 13)
    routeAtom441x63 routeMove41x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[6,6,3,3]) H0
    routeAtom531x63 routeMove41x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove41x7 : ([7,6,5,4,3,2,1]++[4,1,1]).Perm [10,7,6,5,3,2,1] ∨ ShortTurn ([7,6,5,4,3,2,1]++[4,1,1]) [10,7,6,5,3,2,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove41x8 : ([10,7,6,5,3,2,1]++[5,1,1]).Perm [10,7,6,5,5,3,2,1,1,1] ∨ ShortTurn ([10,7,6,5,3,2,1]++[5,1,1]) [10,7,6,5,5,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route41x10 : Reach 31 [3,3,3,3,1] := by
  have H0 := Route.step (v:=[10,7,6,5,3,2,1]) (y:=[3,3]) (Route.start 18)
    routeAtom411x33 routeMove41x7 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[3,3,3,3,1]) H0
    routeAtom511x331 routeMove41x8 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route41x11 : Reach 31 [4,3,3,2,1] := by
  have H0 := Route.step (v:=[10,7,6,5,3,2,1]) (y:=[3,3]) (Route.start 18)
    routeAtom411x33 routeMove41x7 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[4,3,3,2,1]) H0
    routeAtom511x421 routeMove41x8 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route41x12 : Reach 31 [4,4,2,2,1] := by
  have H0 := Route.step (v:=[10,7,6,5,3,2,1]) (y:=[4,2]) (Route.start 18)
    routeAtom411x42 routeMove41x7 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[4,4,2,2,1]) H0
    routeAtom511x421 routeMove41x8 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove41x9 : ([8,5,4,3,2,1,1,1]++[4,4]).Perm [10,7,6,5,2,1,1,1] ∨ ShortTurn ([8,5,4,3,2,1,1,1]++[4,4]) [10,7,6,5,2,1,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove41x10 : ([10,7,6,5,2,1,1,1]++[5,3]).Perm [10,7,6,5,5,3,2,1,1,1] ∨ ShortTurn ([10,7,6,5,2,1,1,1]++[5,3]) [10,7,6,5,5,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route41x13 : Reach 31 [4,4,3,3,2] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1,1]) (y:=[4,4]) (Route.start 15)
    routeAtom44x44 routeMove41x9 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[4,4,3,3,2]) H0
    routeAtom53x332 routeMove41x10 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route41x14 : Reach 31 [4,4,4,2,2] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1,1]) (y:=[4,4]) (Route.start 15)
    routeAtom44x44 routeMove41x9 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[4,4,4,2,2]) H0
    routeAtom53x422 routeMove41x10 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route41x15 : Reach 31 [4,4,4,3,1] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1,1]) (y:=[4,4]) (Route.start 15)
    routeAtom44x44 routeMove41x9 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[4,4,4,3,1]) H0
    routeAtom53x431 routeMove41x10 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route41x16 : Reach 31 [4,4,3,3,3] := by
  have H0 := Route.step (v:=[10,7,6,5,3,1,1]) (y:=[3,3,3]) (Route.start 14)
    routeAtom531x333 routeMove41x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[4,4,3,3,3]) H0
    routeAtom521x44 routeMove41x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route41x17 : Reach 31 [4,4,4,3,2] := by
  have H0 := Route.step (v:=[10,7,6,5,3,1,1]) (y:=[4,3,2]) (Route.start 14)
    routeAtom531x432 routeMove41x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[4,4,4,3,2]) H0
    routeAtom521x44 routeMove41x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route41x18 : Reach 31 [4,4,4,4,1] := by
  have H0 := Route.step (v:=[10,7,6,5,3,1,1]) (y:=[4,4,1]) (Route.start 14)
    routeAtom531x441 routeMove41x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[4,4,4,4,1]) H0
    routeAtom521x44 routeMove41x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route41x19 : Reach 31 [5,3,3,3,3] := by
  have H0 := Route.step (v:=[10,7,6,5,3,1,1]) (y:=[3,3,3]) (Route.start 14)
    routeAtom531x333 routeMove41x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[5,3,3,3,3]) H0
    routeAtom521x53 routeMove41x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route41x20 : Reach 31 [5,4,3,3,2] := by
  have H0 := Route.step (v:=[10,7,6,5,3,1,1]) (y:=[5,4]) (Route.start 14)
    routeAtom531x54 routeMove41x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[5,4,3,3,2]) H0
    routeAtom521x332 routeMove41x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route41x21 : Reach 31 [5,4,4,2,2] := by
  have H0 := Route.step (v:=[10,7,6,5,3,1,1]) (y:=[5,4]) (Route.start 14)
    routeAtom531x54 routeMove41x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[5,4,4,2,2]) H0
    routeAtom521x422 routeMove41x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route41x22 : Reach 31 [5,4,4,3,1] := by
  have H0 := Route.step (v:=[10,7,6,5,3,1,1]) (y:=[5,4]) (Route.start 14)
    routeAtom531x54 routeMove41x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[5,4,4,3,1]) H0
    routeAtom521x431 routeMove41x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route41x23 : Reach 31 [5,5,3,2,2] := by
  have H0 := Route.step (v:=[10,7,6,5,3,1,1]) (y:=[5,2,2]) (Route.start 14)
    routeAtom531x522 routeMove41x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[5,5,3,2,2]) H0
    routeAtom521x53 routeMove41x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route41x24 : Reach 31 [5,5,3,3,1] := by
  have H0 := Route.step (v:=[10,7,6,5,3,1,1]) (y:=[5,3,1]) (Route.start 14)
    routeAtom531x531 routeMove41x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[5,5,3,3,1]) H0
    routeAtom521x53 routeMove41x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route41x25 : Reach 31 [5,5,4,2,1] := by
  have H0 := Route.step (v:=[10,7,6,5,3,1,1]) (y:=[5,4]) (Route.start 14)
    routeAtom531x54 routeMove41x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[5,5,4,2,1]) H0
    routeAtom521x521 routeMove41x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route41x26 : Reach 31 [6,3,3,3,2] := by
  have H0 := Route.step (v:=[10,7,6,5,3,1,1]) (y:=[6,3]) (Route.start 14)
    routeAtom531x63 routeMove41x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[6,3,3,3,2]) H0
    routeAtom521x332 routeMove41x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route41x27 : Reach 31 [6,4,3,2,2] := by
  have H0 := Route.step (v:=[10,7,6,5,3,1,1]) (y:=[6,3]) (Route.start 14)
    routeAtom531x63 routeMove41x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[6,4,3,2,2]) H0
    routeAtom521x422 routeMove41x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route41x28 : Reach 31 [6,4,3,3,1] := by
  have H0 := Route.step (v:=[10,7,6,5,3,1,1]) (y:=[6,3]) (Route.start 14)
    routeAtom531x63 routeMove41x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[6,4,3,3,1]) H0
    routeAtom521x431 routeMove41x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route41x29 : Reach 31 [6,4,4,2,1] := by
  have H0 := Route.step (v:=[10,7,6,5,3,1,1]) (y:=[6,2,1]) (Route.start 14)
    routeAtom531x621 routeMove41x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[6,4,4,2,1]) H0
    routeAtom521x44 routeMove41x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route41x30 : Reach 31 [6,5,2,2,2] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1]) (y:=[6,2]) (Route.start 14)
    routeAtom431x62 routeMove41x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[6,5,2,2,2]) H0
    routeAtom531x522 routeMove41x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route41x31 : Reach 31 [6,5,3,2,1] := by
  have H0 := Route.step (v:=[10,7,6,5,3,1,1]) (y:=[6,3]) (Route.start 14)
    routeAtom531x63 routeMove41x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[6,5,3,2,1]) H0
    routeAtom521x521 routeMove41x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route41x32 : Reach 31 [6,6,2,2,1] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1]) (y:=[6,2]) (Route.start 14)
    routeAtom431x62 routeMove41x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[6,6,2,2,1]) H0
    routeAtom531x621 routeMove41x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route41x33 : Reach 31 [5,4,3,3,3] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1]) (y:=[5,4]) (Route.start 13)
    routeAtom441x54 routeMove41x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[5,4,3,3,3]) H0
    routeAtom531x333 routeMove41x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route41x34 : Reach 31 [5,4,4,3,2] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1]) (y:=[5,4]) (Route.start 13)
    routeAtom441x54 routeMove41x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[5,4,4,3,2]) H0
    routeAtom531x432 routeMove41x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route41x35 : Reach 31 [5,5,4,2,2] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1]) (y:=[5,4]) (Route.start 13)
    routeAtom441x54 routeMove41x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[5,5,4,2,2]) H0
    routeAtom531x522 routeMove41x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route41x36 : Reach 31 [6,3,3,3,3] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1]) (y:=[6,3]) (Route.start 13)
    routeAtom441x63 routeMove41x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[6,3,3,3,3]) H0
    routeAtom531x333 routeMove41x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route41x37 : Reach 31 [6,4,3,3,2] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1]) (y:=[6,3]) (Route.start 13)
    routeAtom441x63 routeMove41x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[6,4,3,3,2]) H0
    routeAtom531x432 routeMove41x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route41x38 : Reach 31 [6,5,3,2,2] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1]) (y:=[6,3]) (Route.start 13)
    routeAtom441x63 routeMove41x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[6,5,3,2,2]) H0
    routeAtom531x522 routeMove41x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove41x11 : ([6,5,4,4,2,1]++[4,3,1,1]).Perm [10,7,6,5,2,1] ∨ ShortTurn ([6,5,4,4,2,1]++[4,3,1,1]) [10,7,6,5,2,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove41x12 : ([10,7,6,5,2,1]++[5,3,1]).Perm [10,7,6,5,5,3,2,1,1] ∨ ShortTurn ([10,7,6,5,2,1]++[5,3,1]) [10,7,6,5,5,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route41x39 : Reach 31 [7,5,4,2,1] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1]) (y:=[7,2]) (Route.start 12)
    routeAtom4311x72 routeMove41x11 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1]) (y:=[7,5,4,2]) H0
    routeAtom531x54 routeMove41x12 (by decide +kernel)
  have H2 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[7,5,4,2,1]) H1
    routeAtom1x1 routeMove41x1 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route41x40 : Reach 31 [7,6,3,2,1] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1]) (y:=[7,2]) (Route.start 12)
    routeAtom4311x72 routeMove41x11 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1]) (y:=[7,6,3,2]) H0
    routeAtom531x63 routeMove41x12 (by decide +kernel)
  have H2 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[7,6,3,2,1]) H1
    routeAtom1x1 routeMove41x1 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route41x41 : Reach 31 [3,3,2,2,2,1] := by
  have H0 := Route.step (v:=[10,7,6,5,3,2,1]) (y:=[3,3]) (Route.start 18)
    routeAtom411x33 routeMove41x7 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[3,3,2,2,2,1]) H0
    routeAtom511x2221 routeMove41x8 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route41x42 : Reach 31 [4,2,2,2,2,1] := by
  have H0 := Route.step (v:=[10,7,6,5,3,2,1]) (y:=[4,2]) (Route.start 18)
    routeAtom411x42 routeMove41x7 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[4,2,2,2,2,1]) H0
    routeAtom511x2221 routeMove41x8 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove41x13 : ([8,5,4,3,2,1,1,1]++[5,4]).Perm [10,7,6,5,3,1,1,1] ∨ ShortTurn ([8,5,4,3,2,1,1,1]++[5,4]) [10,7,6,5,3,1,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove41x14 : ([10,7,6,5,3,1,1,1]++[5,2]).Perm [10,7,6,5,5,3,2,1,1,1] ∨ ShortTurn ([10,7,6,5,3,1,1,1]++[5,2]) [10,7,6,5,5,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route41x43 : Reach 31 [3,3,3,3,2,2] := by
  have H0 := Route.step (v:=[10,7,6,5,3,1,1,1]) (y:=[3,3,3]) (Route.start 15)
    routeAtom54x333 routeMove41x13 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[3,3,3,3,2,2]) H0
    routeAtom52x322 routeMove41x14 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route41x44 : Reach 31 [4,3,3,2,2,2] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1,1]) (y:=[4,2,2]) (Route.start 15)
    routeAtom44x422 routeMove41x9 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[4,3,3,2,2,2]) H0
    routeAtom53x332 routeMove41x10 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route41x45 : Reach 31 [4,4,2,2,2,2] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1,1]) (y:=[4,4]) (Route.start 15)
    routeAtom44x44 routeMove41x9 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[4,4,2,2,2,2]) H0
    routeAtom53x2222 routeMove41x10 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route41x46 : Reach 31 [3,3,3,3,3,2] := by
  have H0 := Route.step (v:=[10,7,6,5,3,1,1]) (y:=[3,3,3]) (Route.start 14)
    routeAtom531x333 routeMove41x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[3,3,3,3,3,2]) H0
    routeAtom521x332 routeMove41x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route41x47 : Reach 31 [4,3,3,3,2,2] := by
  have H0 := Route.step (v:=[10,7,6,5,3,1,1]) (y:=[3,3,3]) (Route.start 14)
    routeAtom531x333 routeMove41x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[4,3,3,3,2,2]) H0
    routeAtom521x422 routeMove41x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route41x48 : Reach 31 [4,4,3,2,2,2] := by
  have H0 := Route.step (v:=[10,7,6,5,3,1,1]) (y:=[4,3,2]) (Route.start 14)
    routeAtom531x432 routeMove41x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[4,4,3,2,2,2]) H0
    routeAtom521x422 routeMove41x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route41x49 : Reach 31 [5,3,3,2,2,2] := by
  have H0 := Route.step (v:=[10,7,6,5,3,1,1]) (y:=[5,2,2]) (Route.start 14)
    routeAtom531x522 routeMove41x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[5,3,3,2,2,2]) H0
    routeAtom521x332 routeMove41x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove41x15 : ([10,7,6,5,2,1,1]++[5,3]).Perm [10,7,6,5,5,3,2,1,1] ∨ ShortTurn ([10,7,6,5,2,1,1]++[5,3]) [10,7,6,5,5,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route41x50 : Reach 31 [5,3,3,3,2,1] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1]) (y:=[5,3]) (Route.start 14)
    routeAtom431x53 routeMove41x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1]) (y:=[5,3,3,3,2]) H0
    routeAtom53x332 routeMove41x15 (by decide +kernel)
  have H2 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[5,3,3,3,2,1]) H1
    routeAtom1x1 routeMove41x1 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route41x51 : Reach 31 [5,4,2,2,2,2] := by
  have H0 := Route.step (v:=[10,7,6,5,3,1,1]) (y:=[5,4]) (Route.start 14)
    routeAtom531x54 routeMove41x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[5,4,2,2,2,2]) H0
    routeAtom521x2222 routeMove41x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route41x52 : Reach 31 [5,4,3,2,2,1] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1]) (y:=[5,3]) (Route.start 14)
    routeAtom431x53 routeMove41x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1]) (y:=[5,4,3,2,2]) H0
    routeAtom53x422 routeMove41x15 (by decide +kernel)
  have H2 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[5,4,3,2,2,1]) H1
    routeAtom1x1 routeMove41x1 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route41x53 : Reach 31 [5,5,2,2,2,1] := by
  have H0 := Route.step (v:=[10,7,6,5,3,1,1]) (y:=[5,2,2]) (Route.start 14)
    routeAtom531x522 routeMove41x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[5,5,2,2,2,1]) H0
    routeAtom521x521 routeMove41x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route41x54 : Reach 31 [6,3,2,2,2,2] := by
  have H0 := Route.step (v:=[10,7,6,5,3,1,1]) (y:=[6,3]) (Route.start 14)
    routeAtom531x63 routeMove41x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[6,3,2,2,2,2]) H0
    routeAtom521x2222 routeMove41x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route41x55 : Reach 31 [6,3,3,2,2,1] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1]) (y:=[6,2]) (Route.start 14)
    routeAtom431x62 routeMove41x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1]) (y:=[6,3,3,2,2]) H0
    routeAtom53x332 routeMove41x15 (by decide +kernel)
  have H2 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[6,3,3,2,2,1]) H1
    routeAtom1x1 routeMove41x1 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route41x56 : Reach 31 [6,4,2,2,2,1] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1]) (y:=[6,2]) (Route.start 14)
    routeAtom431x62 routeMove41x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1]) (y:=[6,4,2,2,2]) H0
    routeAtom53x422 routeMove41x15 (by decide +kernel)
  have H2 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[6,4,2,2,2,1]) H1
    routeAtom1x1 routeMove41x1 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route41x57 : Reach 31 [3,3,3,3,3,3] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1]) (y:=[3,3,3]) (Route.start 13)
    routeAtom441x333 routeMove41x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[3,3,3,3,3,3]) H0
    routeAtom531x333 routeMove41x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route41x58 : Reach 31 [4,3,3,3,3,2] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1]) (y:=[3,3,3]) (Route.start 13)
    routeAtom441x333 routeMove41x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[4,3,3,3,3,2]) H0
    routeAtom531x432 routeMove41x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route41x59 : Reach 31 [5,3,3,3,2,2] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1]) (y:=[3,3,3]) (Route.start 13)
    routeAtom441x333 routeMove41x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[5,3,3,3,2,2]) H0
    routeAtom531x522 routeMove41x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route41x60 : Reach 31 [5,4,3,2,2,2] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1]) (y:=[5,4]) (Route.start 13)
    routeAtom441x54 routeMove41x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[5,4,3,2,2,2]) H0
    routeAtom531x3222 routeMove41x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route41x61 : Reach 31 [5,5,2,2,2,2] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1]) (y:=[5,2,2]) (Route.start 13)
    routeAtom441x522 routeMove41x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[5,5,2,2,2,2]) H0
    routeAtom531x522 routeMove41x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route41x62 : Reach 31 [6,3,3,2,2,2] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1]) (y:=[6,3]) (Route.start 13)
    routeAtom441x63 routeMove41x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[6,3,3,2,2,2]) H0
    routeAtom531x3222 routeMove41x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route41x63 : Reach 31 [7,3,3,3,2,1] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1]) (y:=[7,2]) (Route.start 12)
    routeAtom4311x72 routeMove41x11 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1]) (y:=[7,3,3,3,2]) H0
    routeAtom531x333 routeMove41x12 (by decide +kernel)
  have H2 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[7,3,3,3,2,1]) H1
    routeAtom1x1 routeMove41x1 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route41x64 : Reach 31 [7,4,3,2,2,1] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1]) (y:=[7,2]) (Route.start 12)
    routeAtom4311x72 routeMove41x11 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1]) (y:=[7,4,3,2,2]) H0
    routeAtom531x432 routeMove41x12 (by decide +kernel)
  have H2 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[7,4,3,2,2,1]) H1
    routeAtom1x1 routeMove41x1 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route41x65 : Reach 31 [7,5,2,2,2,1] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1]) (y:=[7,2]) (Route.start 12)
    routeAtom4311x72 routeMove41x11 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1]) (y:=[7,5,2,2,2]) H0
    routeAtom531x522 routeMove41x12 (by decide +kernel)
  have H2 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[7,5,2,2,2,1]) H1
    routeAtom1x1 routeMove41x1 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route41x66 : Reach 31 [2,2,2,2,2,2,1] := by
  have H0 := Route.step (v:=[10,7,6,5,3,2,1]) (y:=[2,2,2]) (Route.start 18)
    routeAtom411x222 routeMove41x7 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[2,2,2,2,2,2,1]) H0
    routeAtom511x2221 routeMove41x8 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route41x67 : Reach 31 [3,3,2,2,2,2,2] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1,1]) (y:=[2,2,2,2]) (Route.start 15)
    routeAtom44x2222 routeMove41x9 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[3,3,2,2,2,2,2]) H0
    routeAtom53x332 routeMove41x10 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route41x68 : Reach 31 [4,2,2,2,2,2,2] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1,1]) (y:=[4,2,2]) (Route.start 15)
    routeAtom44x422 routeMove41x9 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[4,2,2,2,2,2,2]) H0
    routeAtom53x2222 routeMove41x10 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route41x69 : Reach 31 [3,3,3,2,2,2,2] := by
  have H0 := Route.step (v:=[10,7,6,5,3,1,1]) (y:=[3,3,3]) (Route.start 14)
    routeAtom531x333 routeMove41x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[3,3,3,2,2,2,2]) H0
    routeAtom521x2222 routeMove41x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route41x70 : Reach 31 [4,3,2,2,2,2,2] := by
  have H0 := Route.step (v:=[10,7,6,5,3,1,1]) (y:=[4,3,2]) (Route.start 14)
    routeAtom531x432 routeMove41x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[4,3,2,2,2,2,2]) H0
    routeAtom521x2222 routeMove41x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route41x71 : Reach 31 [5,2,2,2,2,2,2] := by
  have H0 := Route.step (v:=[10,7,6,5,3,1,1]) (y:=[5,2,2]) (Route.start 14)
    routeAtom531x522 routeMove41x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[5,2,2,2,2,2,2]) H0
    routeAtom521x2222 routeMove41x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route41x72 : Reach 31 [5,3,2,2,2,2,1] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1]) (y:=[5,3]) (Route.start 14)
    routeAtom431x53 routeMove41x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1]) (y:=[5,3,2,2,2,2]) H0
    routeAtom53x2222 routeMove41x15 (by decide +kernel)
  have H2 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[5,3,2,2,2,2,1]) H1
    routeAtom1x1 routeMove41x1 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route41x73 : Reach 31 [6,2,2,2,2,2,1] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1]) (y:=[6,2]) (Route.start 14)
    routeAtom431x62 routeMove41x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1]) (y:=[6,2,2,2,2,2]) H0
    routeAtom53x2222 routeMove41x15 (by decide +kernel)
  have H2 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[6,2,2,2,2,2,1]) H1
    routeAtom1x1 routeMove41x1 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route41x74 : Reach 31 [5,3,2,2,2,2,2] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1]) (y:=[5,2,2]) (Route.start 13)
    routeAtom441x522 routeMove41x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[5,3,2,2,2,2,2]) H0
    routeAtom531x3222 routeMove41x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route41x75 : Reach 31 [7,3,2,2,2,2,1] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1]) (y:=[7,2]) (Route.start 12)
    routeAtom4311x72 routeMove41x11 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1]) (y:=[7,3,2,2,2,2]) H0
    routeAtom531x3222 routeMove41x12 (by decide +kernel)
  have H2 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[7,3,2,2,2,2,1]) H1
    routeAtom1x1 routeMove41x1 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route41x76 : Reach 31 [2,2,2,2,2,2,2,2] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1,1]) (y:=[2,2,2,2]) (Route.start 15)
    routeAtom44x2222 routeMove41x9 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[2,2,2,2,2,2,2,2]) H0
    routeAtom53x2222 routeMove41x10 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route41x77 : Reach 31 [3,2,2,2,2,2,2,2] := by
  have H0 := Route.step (v:=[10,7,6,5,3,1,1]) (y:=[3,2,2,2]) (Route.start 14)
    routeAtom531x3222 routeMove41x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,5,3,2,1,1,1]) (y:=[3,2,2,2,2,2,2,2]) H0
    routeAtom521x2222 routeMove41x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

def routeTable41 : List (List ℕ) := [
  [1,1],
  [5,4,4,4],
  [5,5,4,3],
  [6,4,4,3],
  [6,5,3,3],
  [6,5,4,2],
  [6,6,3,2],
  [5,5,4,4],
  [6,5,4,3],
  [6,6,3,3],
  [3,3,3,3,1],
  [4,3,3,2,1],
  [4,4,2,2,1],
  [4,4,3,3,2],
  [4,4,4,2,2],
  [4,4,4,3,1],
  [4,4,3,3,3],
  [4,4,4,3,2],
  [4,4,4,4,1],
  [5,3,3,3,3],
  [5,4,3,3,2],
  [5,4,4,2,2],
  [5,4,4,3,1],
  [5,5,3,2,2],
  [5,5,3,3,1],
  [5,5,4,2,1],
  [6,3,3,3,2],
  [6,4,3,2,2],
  [6,4,3,3,1],
  [6,4,4,2,1],
  [6,5,2,2,2],
  [6,5,3,2,1],
  [6,6,2,2,1],
  [5,4,3,3,3],
  [5,4,4,3,2],
  [5,5,4,2,2],
  [6,3,3,3,3],
  [6,4,3,3,2],
  [6,5,3,2,2],
  [7,5,4,2,1],
  [7,6,3,2,1],
  [3,3,2,2,2,1],
  [4,2,2,2,2,1],
  [3,3,3,3,2,2],
  [4,3,3,2,2,2],
  [4,4,2,2,2,2],
  [3,3,3,3,3,2],
  [4,3,3,3,2,2],
  [4,4,3,2,2,2],
  [5,3,3,2,2,2],
  [5,3,3,3,2,1],
  [5,4,2,2,2,2],
  [5,4,3,2,2,1],
  [5,5,2,2,2,1],
  [6,3,2,2,2,2],
  [6,3,3,2,2,1],
  [6,4,2,2,2,1],
  [3,3,3,3,3,3],
  [4,3,3,3,3,2],
  [5,3,3,3,2,2],
  [5,4,3,2,2,2],
  [5,5,2,2,2,2],
  [6,3,3,2,2,2],
  [7,3,3,3,2,1],
  [7,4,3,2,2,1],
  [7,5,2,2,2,1],
  [2,2,2,2,2,2,1],
  [3,3,2,2,2,2,2],
  [4,2,2,2,2,2,2],
  [3,3,3,2,2,2,2],
  [4,3,2,2,2,2,2],
  [5,2,2,2,2,2,2],
  [5,3,2,2,2,2,1],
  [6,2,2,2,2,2,1],
  [5,3,2,2,2,2,2],
  [7,3,2,2,2,2,1],
  [2,2,2,2,2,2,2,2],
  [3,2,2,2,2,2,2,2]]

theorem routeTable41_valid : ∀ w ∈ routeTable41, Reach 31 w := by
  simp only [routeTable41,List.forall_mem_cons]
  exact ⟨route41x0,
    route41x1,
    route41x2,
    route41x3,
    route41x4,
    route41x5,
    route41x6,
    route41x7,
    route41x8,
    route41x9,
    route41x10,
    route41x11,
    route41x12,
    route41x13,
    route41x14,
    route41x15,
    route41x16,
    route41x17,
    route41x18,
    route41x19,
    route41x20,
    route41x21,
    route41x22,
    route41x23,
    route41x24,
    route41x25,
    route41x26,
    route41x27,
    route41x28,
    route41x29,
    route41x30,
    route41x31,
    route41x32,
    route41x33,
    route41x34,
    route41x35,
    route41x36,
    route41x37,
    route41x38,
    route41x39,
    route41x40,
    route41x41,
    route41x42,
    route41x43,
    route41x44,
    route41x45,
    route41x46,
    route41x47,
    route41x48,
    route41x49,
    route41x50,
    route41x51,
    route41x52,
    route41x53,
    route41x54,
    route41x55,
    route41x56,
    route41x57,
    route41x58,
    route41x59,
    route41x60,
    route41x61,
    route41x62,
    route41x63,
    route41x64,
    route41x65,
    route41x66,
    route41x67,
    route41x68,
    route41x69,
    route41x70,
    route41x71,
    route41x72,
    route41x73,
    route41x74,
    route41x75,
    route41x76,
    route41x77,by simp⟩

#print axioms routeTable41_valid
end
end KiwiLean.S0047.FiniteCore
