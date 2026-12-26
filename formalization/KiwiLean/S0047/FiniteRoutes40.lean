import KiwiLean.S0047.FiniteRouteAtoms27
import KiwiLean.S0047.FiniteRouteAtoms30
import KiwiLean.S0047.FiniteRouteAtoms37

/-! Column patterns restored from earlier source degrees at degree 40. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem routeMove40x0 : ([9,7,6,5,4,3,2,1,1]++[1]).Perm [10,7,6,5,4,3,2,1,1] ∨ ShortTurn ([9,7,6,5,4,3,2,1,1]++[1]) [10,7,6,5,4,3,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove40x1 : ([10,7,6,5,4,3,2,1,1]++[1]).Perm [10,7,6,5,4,3,2,1,1,1] ∨ ShortTurn ([10,7,6,5,4,3,2,1,1]++[1]) [10,7,6,5,4,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route40x0 : Reach 30 [1,1] := by
  have H0 := Route.step (v:=[10,7,6,5,4,3,2,1,1]) (y:=[1]) (Route.start 28)
    routeAtom1x1 routeMove40x0 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[1,1]) H0
    routeAtom1x1 routeMove40x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove40x2 : ([7,6,5,4,3,2,1]++[4,1,1]).Perm [10,7,6,5,3,2,1] ∨ ShortTurn ([7,6,5,4,3,2,1]++[4,1,1]) [10,7,6,5,3,2,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove40x3 : ([10,7,6,5,3,2,1]++[4,1,1]).Perm [10,7,6,5,4,3,2,1,1,1] ∨ ShortTurn ([10,7,6,5,3,2,1]++[4,1,1]) [10,7,6,5,4,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route40x1 : Reach 30 [3,3,3,3] := by
  have H0 := Route.step (v:=[10,7,6,5,3,2,1]) (y:=[3,3]) (Route.start 18)
    routeAtom411x33 routeMove40x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[3,3,3,3]) H0
    routeAtom411x33 routeMove40x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x2 : Reach 30 [4,3,3,2] := by
  have H0 := Route.step (v:=[10,7,6,5,3,2,1]) (y:=[3,3]) (Route.start 18)
    routeAtom411x33 routeMove40x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[4,3,3,2]) H0
    routeAtom411x42 routeMove40x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x3 : Reach 30 [4,4,2,2] := by
  have H0 := Route.step (v:=[10,7,6,5,3,2,1]) (y:=[4,2]) (Route.start 18)
    routeAtom411x42 routeMove40x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[4,4,2,2]) H0
    routeAtom411x42 routeMove40x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x4 : Reach 30 [5,3,3,1] := by
  have H0 := Route.step (v:=[10,7,6,5,3,2,1]) (y:=[3,3]) (Route.start 18)
    routeAtom411x33 routeMove40x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[5,3,3,1]) H0
    routeAtom411x51 routeMove40x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x5 : Reach 30 [5,4,2,1] := by
  have H0 := Route.step (v:=[10,7,6,5,3,2,1]) (y:=[4,2]) (Route.start 18)
    routeAtom411x42 routeMove40x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[5,4,2,1]) H0
    routeAtom411x51 routeMove40x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove40x4 : ([8,5,4,3,2,1,1,1]++[4,4]).Perm [10,7,6,5,2,1,1,1] ∨ ShortTurn ([8,5,4,3,2,1,1,1]++[4,4]) [10,7,6,5,2,1,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove40x5 : ([10,7,6,5,2,1,1,1]++[4,3]).Perm [10,7,6,5,4,3,2,1,1,1] ∨ ShortTurn ([10,7,6,5,2,1,1,1]++[4,3]) [10,7,6,5,4,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route40x6 : Reach 30 [4,4,4,3] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1,1]) (y:=[4,4]) (Route.start 15)
    routeAtom44x44 routeMove40x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[4,4,4,3]) H0
    routeAtom43x43 routeMove40x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove40x6 : ([7,5,4,4,2,1,1]++[4,3,1]).Perm [10,7,6,5,2,1,1] ∨ ShortTurn ([7,5,4,4,2,1,1]++[4,3,1]) [10,7,6,5,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove40x7 : ([10,7,6,5,2,1,1]++[4,3,1]).Perm [10,7,6,5,4,3,2,1,1,1] ∨ ShortTurn ([10,7,6,5,2,1,1]++[4,3,1]) [10,7,6,5,4,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route40x7 : Reach 30 [4,4,4,4] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1]) (y:=[4,4]) (Route.start 14)
    routeAtom431x44 routeMove40x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[4,4,4,4]) H0
    routeAtom431x44 routeMove40x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x8 : Reach 30 [5,4,4,3] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1]) (y:=[4,4]) (Route.start 14)
    routeAtom431x44 routeMove40x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[5,4,4,3]) H0
    routeAtom431x53 routeMove40x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x9 : Reach 30 [5,5,3,3] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1]) (y:=[5,3]) (Route.start 14)
    routeAtom431x53 routeMove40x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[5,5,3,3]) H0
    routeAtom431x53 routeMove40x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove40x8 : ([7,5,4,4,2,1,1]++[5,3,1]).Perm [10,7,6,5,3,1,1] ∨ ShortTurn ([7,5,4,4,2,1,1]++[5,3,1]) [10,7,6,5,3,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove40x9 : ([10,7,6,5,3,1,1]++[4,2,1]).Perm [10,7,6,5,4,3,2,1,1,1] ∨ ShortTurn ([10,7,6,5,3,1,1]++[4,2,1]) [10,7,6,5,4,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route40x10 : Reach 30 [5,5,4,2] := by
  have H0 := Route.step (v:=[10,7,6,5,3,1,1]) (y:=[5,4]) (Route.start 14)
    routeAtom531x54 routeMove40x8 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[5,5,4,2]) H0
    routeAtom421x52 routeMove40x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x11 : Reach 30 [6,4,3,3] := by
  have H0 := Route.step (v:=[10,7,6,5,3,1,1]) (y:=[6,3]) (Route.start 14)
    routeAtom531x63 routeMove40x8 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[6,4,3,3]) H0
    routeAtom421x43 routeMove40x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x12 : Reach 30 [6,4,4,2] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1]) (y:=[4,4]) (Route.start 14)
    routeAtom431x44 routeMove40x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[6,4,4,2]) H0
    routeAtom431x62 routeMove40x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x13 : Reach 30 [6,5,3,2] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1]) (y:=[5,3]) (Route.start 14)
    routeAtom431x53 routeMove40x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[6,5,3,2]) H0
    routeAtom431x62 routeMove40x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x14 : Reach 30 [6,5,4,1] := by
  have H0 := Route.step (v:=[10,7,6,5,3,1,1]) (y:=[5,4]) (Route.start 14)
    routeAtom531x54 routeMove40x8 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[6,5,4,1]) H0
    routeAtom421x61 routeMove40x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x15 : Reach 30 [6,6,2,2] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1]) (y:=[6,2]) (Route.start 14)
    routeAtom431x62 routeMove40x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[6,6,2,2]) H0
    routeAtom431x62 routeMove40x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x16 : Reach 30 [6,6,3,1] := by
  have H0 := Route.step (v:=[10,7,6,5,3,1,1]) (y:=[6,3]) (Route.start 14)
    routeAtom531x63 routeMove40x8 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[6,6,3,1]) H0
    routeAtom421x61 routeMove40x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove40x10 : ([7,5,4,3,2,1,1]++[4,4,1]).Perm [10,7,6,5,2,1,1] ∨ ShortTurn ([7,5,4,3,2,1,1]++[4,4,1]) [10,7,6,5,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem route40x17 : Reach 30 [5,4,4,4] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1]) (y:=[5,4]) (Route.start 13)
    routeAtom441x54 routeMove40x10 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[5,4,4,4]) H0
    routeAtom431x44 routeMove40x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x18 : Reach 30 [5,5,4,3] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1]) (y:=[5,4]) (Route.start 13)
    routeAtom441x54 routeMove40x10 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[5,5,4,3]) H0
    routeAtom431x53 routeMove40x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x19 : Reach 30 [6,4,4,3] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1]) (y:=[6,3]) (Route.start 13)
    routeAtom441x63 routeMove40x10 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[6,4,4,3]) H0
    routeAtom431x44 routeMove40x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x20 : Reach 30 [6,5,3,3] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1]) (y:=[6,3]) (Route.start 13)
    routeAtom441x63 routeMove40x10 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[6,5,3,3]) H0
    routeAtom431x53 routeMove40x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x21 : Reach 30 [6,5,4,2] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1]) (y:=[5,4]) (Route.start 13)
    routeAtom441x54 routeMove40x10 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[6,5,4,2]) H0
    routeAtom431x62 routeMove40x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x22 : Reach 30 [6,6,3,2] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1]) (y:=[6,3]) (Route.start 13)
    routeAtom441x63 routeMove40x10 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[6,6,3,2]) H0
    routeAtom431x62 routeMove40x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove40x11 : ([6,5,4,4,2,1]++[4,3,1,1]).Perm [10,7,6,5,2,1] ∨ ShortTurn ([6,5,4,4,2,1]++[4,3,1,1]) [10,7,6,5,2,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove40x12 : ([10,7,6,5,2,1]++[4,3,1,1]).Perm [10,7,6,5,4,3,2,1,1,1] ∨ ShortTurn ([10,7,6,5,2,1]++[4,3,1,1]) [10,7,6,5,4,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route40x23 : Reach 30 [5,5,4,4] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1]) (y:=[5,4]) (Route.start 12)
    routeAtom4311x54 routeMove40x11 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[5,5,4,4]) H0
    routeAtom4311x54 routeMove40x12 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x24 : Reach 30 [6,5,4,3] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1]) (y:=[5,4]) (Route.start 12)
    routeAtom4311x54 routeMove40x11 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[6,5,4,3]) H0
    routeAtom4311x63 routeMove40x12 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x25 : Reach 30 [6,6,3,3] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1]) (y:=[6,3]) (Route.start 12)
    routeAtom4311x63 routeMove40x11 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[6,6,3,3]) H0
    routeAtom4311x63 routeMove40x12 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x26 : Reach 30 [7,5,4,2] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1]) (y:=[5,4]) (Route.start 12)
    routeAtom4311x54 routeMove40x11 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[7,5,4,2]) H0
    routeAtom4311x72 routeMove40x12 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x27 : Reach 30 [7,6,3,2] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1]) (y:=[6,3]) (Route.start 12)
    routeAtom4311x63 routeMove40x11 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[7,6,3,2]) H0
    routeAtom4311x72 routeMove40x12 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x28 : Reach 30 [7,7,2,2] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1]) (y:=[7,2]) (Route.start 12)
    routeAtom4311x72 routeMove40x11 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[7,7,2,2]) H0
    routeAtom4311x72 routeMove40x12 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x29 : Reach 30 [8,5,4,1] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1]) (y:=[5,4]) (Route.start 12)
    routeAtom4311x54 routeMove40x11 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[8,5,4,1]) H0
    routeAtom4311x81 routeMove40x12 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x30 : Reach 30 [8,6,3,1] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1]) (y:=[6,3]) (Route.start 12)
    routeAtom4311x63 routeMove40x11 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[8,6,3,1]) H0
    routeAtom4311x81 routeMove40x12 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x31 : Reach 30 [8,7,2,1] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1]) (y:=[7,2]) (Route.start 12)
    routeAtom4311x72 routeMove40x11 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[8,7,2,1]) H0
    routeAtom4311x81 routeMove40x12 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x32 : Reach 30 [3,3,2,2,2] := by
  have H0 := Route.step (v:=[10,7,6,5,3,2,1]) (y:=[3,3]) (Route.start 18)
    routeAtom411x33 routeMove40x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[3,3,2,2,2]) H0
    routeAtom411x222 routeMove40x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x33 : Reach 30 [3,3,3,2,1] := by
  have H0 := Route.step (v:=[10,7,6,5,3,2,1]) (y:=[3,3]) (Route.start 18)
    routeAtom411x33 routeMove40x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[3,3,3,2,1]) H0
    routeAtom411x321 routeMove40x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x34 : Reach 30 [4,2,2,2,2] := by
  have H0 := Route.step (v:=[10,7,6,5,3,2,1]) (y:=[4,2]) (Route.start 18)
    routeAtom411x42 routeMove40x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[4,2,2,2,2]) H0
    routeAtom411x222 routeMove40x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x35 : Reach 30 [4,3,2,2,1] := by
  have H0 := Route.step (v:=[10,7,6,5,3,2,1]) (y:=[4,2]) (Route.start 18)
    routeAtom411x42 routeMove40x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[4,3,2,2,1]) H0
    routeAtom411x321 routeMove40x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x36 : Reach 30 [5,2,2,2,1] := by
  have H0 := Route.step (v:=[10,7,6,5,3,2,1]) (y:=[5,1]) (Route.start 18)
    routeAtom411x51 routeMove40x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[5,2,2,2,1]) H0
    routeAtom411x222 routeMove40x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x37 : Reach 30 [4,4,3,3,1] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1,1]) (y:=[4,4]) (Route.start 15)
    routeAtom44x44 routeMove40x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[4,4,3,3,1]) H0
    routeAtom43x331 routeMove40x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x38 : Reach 30 [4,4,4,2,1] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1,1]) (y:=[4,4]) (Route.start 15)
    routeAtom44x44 routeMove40x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[4,4,4,2,1]) H0
    routeAtom43x421 routeMove40x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x39 : Reach 30 [5,3,3,3,2] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1]) (y:=[5,3]) (Route.start 14)
    routeAtom431x53 routeMove40x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[5,3,3,3,2]) H0
    routeAtom431x332 routeMove40x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x40 : Reach 30 [5,4,3,2,2] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1]) (y:=[5,3]) (Route.start 14)
    routeAtom431x53 routeMove40x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[5,4,3,2,2]) H0
    routeAtom431x422 routeMove40x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x41 : Reach 30 [5,5,2,2,2] := by
  have H0 := Route.step (v:=[10,7,6,5,3,1,1]) (y:=[5,2,2]) (Route.start 14)
    routeAtom531x522 routeMove40x8 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[5,5,2,2,2]) H0
    routeAtom421x52 routeMove40x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x42 : Reach 30 [5,5,3,2,1] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1]) (y:=[5,3]) (Route.start 14)
    routeAtom431x53 routeMove40x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[5,5,3,2,1]) H0
    routeAtom431x521 routeMove40x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x43 : Reach 30 [6,3,3,2,2] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1]) (y:=[6,2]) (Route.start 14)
    routeAtom431x62 routeMove40x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[6,3,3,2,2]) H0
    routeAtom431x332 routeMove40x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x44 : Reach 30 [6,3,3,3,1] := by
  have H0 := Route.step (v:=[10,7,6,5,3,1,1]) (y:=[6,3]) (Route.start 14)
    routeAtom531x63 routeMove40x8 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[6,3,3,3,1]) H0
    routeAtom421x331 routeMove40x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x45 : Reach 30 [6,4,2,2,2] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1]) (y:=[6,2]) (Route.start 14)
    routeAtom431x62 routeMove40x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[6,4,2,2,2]) H0
    routeAtom431x422 routeMove40x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x46 : Reach 30 [6,4,3,2,1] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1]) (y:=[6,2]) (Route.start 14)
    routeAtom431x62 routeMove40x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[6,4,3,2,1]) H0
    routeAtom431x431 routeMove40x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x47 : Reach 30 [6,5,2,2,1] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1]) (y:=[6,2]) (Route.start 14)
    routeAtom431x62 routeMove40x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[6,5,2,2,1]) H0
    routeAtom431x521 routeMove40x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x48 : Reach 30 [4,4,3,3,3] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1]) (y:=[3,3,3]) (Route.start 13)
    routeAtom441x333 routeMove40x10 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[4,4,3,3,3]) H0
    routeAtom431x44 routeMove40x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x49 : Reach 30 [5,5,3,2,2] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1]) (y:=[5,2,2]) (Route.start 13)
    routeAtom441x522 routeMove40x10 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[5,5,3,2,2]) H0
    routeAtom431x53 routeMove40x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x50 : Reach 30 [6,3,3,3,2] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1]) (y:=[6,3]) (Route.start 13)
    routeAtom441x63 routeMove40x10 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[6,3,3,3,2]) H0
    routeAtom431x332 routeMove40x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x51 : Reach 30 [6,4,3,2,2] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1]) (y:=[6,3]) (Route.start 13)
    routeAtom441x63 routeMove40x10 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[6,4,3,2,2]) H0
    routeAtom431x422 routeMove40x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x52 : Reach 30 [6,5,2,2,2] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1]) (y:=[5,2,2]) (Route.start 13)
    routeAtom441x522 routeMove40x10 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[6,5,2,2,2]) H0
    routeAtom431x62 routeMove40x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x53 : Reach 30 [5,4,3,3,3] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1]) (y:=[5,4]) (Route.start 12)
    routeAtom4311x54 routeMove40x11 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[5,4,3,3,3]) H0
    routeAtom4311x333 routeMove40x12 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x54 : Reach 30 [7,3,3,3,2] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1]) (y:=[7,2]) (Route.start 12)
    routeAtom4311x72 routeMove40x11 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[7,3,3,3,2]) H0
    routeAtom4311x333 routeMove40x12 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x55 : Reach 30 [7,4,3,2,2] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1]) (y:=[7,2]) (Route.start 12)
    routeAtom4311x72 routeMove40x11 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[7,4,3,2,2]) H0
    routeAtom4311x432 routeMove40x12 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x56 : Reach 30 [7,4,4,2,1] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1]) (y:=[7,2]) (Route.start 12)
    routeAtom4311x72 routeMove40x11 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[7,4,4,2,1]) H0
    routeAtom4311x441 routeMove40x12 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x57 : Reach 30 [7,5,2,2,2] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1]) (y:=[7,2]) (Route.start 12)
    routeAtom4311x72 routeMove40x11 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[7,5,2,2,2]) H0
    routeAtom4311x522 routeMove40x12 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x58 : Reach 30 [7,5,3,2,1] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1]) (y:=[7,2]) (Route.start 12)
    routeAtom4311x72 routeMove40x11 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[7,5,3,2,1]) H0
    routeAtom4311x531 routeMove40x12 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x59 : Reach 30 [7,6,2,2,1] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1]) (y:=[7,2]) (Route.start 12)
    routeAtom4311x72 routeMove40x11 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[7,6,2,2,1]) H0
    routeAtom4311x621 routeMove40x12 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x60 : Reach 30 [8,3,3,3,1] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1]) (y:=[8,1]) (Route.start 12)
    routeAtom4311x81 routeMove40x11 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[8,3,3,3,1]) H0
    routeAtom4311x333 routeMove40x12 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x61 : Reach 30 [8,4,3,2,1] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1]) (y:=[8,1]) (Route.start 12)
    routeAtom4311x81 routeMove40x11 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[8,4,3,2,1]) H0
    routeAtom4311x432 routeMove40x12 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x62 : Reach 30 [8,5,2,2,1] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1]) (y:=[8,1]) (Route.start 12)
    routeAtom4311x81 routeMove40x11 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[8,5,2,2,1]) H0
    routeAtom4311x522 routeMove40x12 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x63 : Reach 30 [2,2,2,2,2,2] := by
  have H0 := Route.step (v:=[10,7,6,5,3,2,1]) (y:=[2,2,2]) (Route.start 18)
    routeAtom411x222 routeMove40x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[2,2,2,2,2,2]) H0
    routeAtom411x222 routeMove40x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x64 : Reach 30 [3,2,2,2,2,1] := by
  have H0 := Route.step (v:=[10,7,6,5,3,2,1]) (y:=[2,2,2]) (Route.start 18)
    routeAtom411x222 routeMove40x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[3,2,2,2,2,1]) H0
    routeAtom411x321 routeMove40x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x65 : Reach 30 [5,3,2,2,2,2] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1]) (y:=[5,3]) (Route.start 14)
    routeAtom431x53 routeMove40x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[5,3,2,2,2,2]) H0
    routeAtom431x2222 routeMove40x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x66 : Reach 30 [6,2,2,2,2,2] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1]) (y:=[6,2]) (Route.start 14)
    routeAtom431x62 routeMove40x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[6,2,2,2,2,2]) H0
    routeAtom431x2222 routeMove40x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x67 : Reach 30 [6,3,2,2,2,1] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1]) (y:=[6,2]) (Route.start 14)
    routeAtom431x62 routeMove40x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[6,3,2,2,2,1]) H0
    routeAtom431x3221 routeMove40x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x68 : Reach 30 [6,3,2,2,2,2] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1,1]) (y:=[6,3]) (Route.start 13)
    routeAtom441x63 routeMove40x10 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[6,3,2,2,2,2]) H0
    routeAtom431x2222 routeMove40x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x69 : Reach 30 [7,3,2,2,2,2] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1]) (y:=[7,2]) (Route.start 12)
    routeAtom4311x72 routeMove40x11 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[7,3,2,2,2,2]) H0
    routeAtom4311x3222 routeMove40x12 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x70 : Reach 30 [7,3,3,2,2,1] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1]) (y:=[7,2]) (Route.start 12)
    routeAtom4311x72 routeMove40x11 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[7,3,3,2,2,1]) H0
    routeAtom4311x3321 routeMove40x12 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x71 : Reach 30 [7,4,2,2,2,1] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1]) (y:=[7,2]) (Route.start 12)
    routeAtom4311x72 routeMove40x11 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[7,4,2,2,2,1]) H0
    routeAtom4311x4221 routeMove40x12 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x72 : Reach 30 [8,3,2,2,2,1] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1]) (y:=[8,1]) (Route.start 12)
    routeAtom4311x81 routeMove40x11 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[8,3,2,2,2,1]) H0
    routeAtom4311x3222 routeMove40x12 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route40x73 : Reach 30 [7,2,2,2,2,2,1] := by
  have H0 := Route.step (v:=[10,7,6,5,2,1]) (y:=[7,2]) (Route.start 12)
    routeAtom4311x72 routeMove40x11 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,5,4,3,2,1,1,1]) (y:=[7,2,2,2,2,2,1]) H0
    routeAtom4311x22221 routeMove40x12 (by decide +kernel)
  exact Route.reach H1 (by decide)

def routeTable40 : List (List ℕ) := [
  [1,1],
  [3,3,3,3],
  [4,3,3,2],
  [4,4,2,2],
  [5,3,3,1],
  [5,4,2,1],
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
  [5,4,4,4],
  [5,5,4,3],
  [6,4,4,3],
  [6,5,3,3],
  [6,5,4,2],
  [6,6,3,2],
  [5,5,4,4],
  [6,5,4,3],
  [6,6,3,3],
  [7,5,4,2],
  [7,6,3,2],
  [7,7,2,2],
  [8,5,4,1],
  [8,6,3,1],
  [8,7,2,1],
  [3,3,2,2,2],
  [3,3,3,2,1],
  [4,2,2,2,2],
  [4,3,2,2,1],
  [5,2,2,2,1],
  [4,4,3,3,1],
  [4,4,4,2,1],
  [5,3,3,3,2],
  [5,4,3,2,2],
  [5,5,2,2,2],
  [5,5,3,2,1],
  [6,3,3,2,2],
  [6,3,3,3,1],
  [6,4,2,2,2],
  [6,4,3,2,1],
  [6,5,2,2,1],
  [4,4,3,3,3],
  [5,5,3,2,2],
  [6,3,3,3,2],
  [6,4,3,2,2],
  [6,5,2,2,2],
  [5,4,3,3,3],
  [7,3,3,3,2],
  [7,4,3,2,2],
  [7,4,4,2,1],
  [7,5,2,2,2],
  [7,5,3,2,1],
  [7,6,2,2,1],
  [8,3,3,3,1],
  [8,4,3,2,1],
  [8,5,2,2,1],
  [2,2,2,2,2,2],
  [3,2,2,2,2,1],
  [5,3,2,2,2,2],
  [6,2,2,2,2,2],
  [6,3,2,2,2,1],
  [6,3,2,2,2,2],
  [7,3,2,2,2,2],
  [7,3,3,2,2,1],
  [7,4,2,2,2,1],
  [8,3,2,2,2,1],
  [7,2,2,2,2,2,1]]

theorem routeTable40_valid : ∀ w ∈ routeTable40, Reach 30 w := by
  simp only [routeTable40,List.forall_mem_cons]
  exact ⟨route40x0,
    route40x1,
    route40x2,
    route40x3,
    route40x4,
    route40x5,
    route40x6,
    route40x7,
    route40x8,
    route40x9,
    route40x10,
    route40x11,
    route40x12,
    route40x13,
    route40x14,
    route40x15,
    route40x16,
    route40x17,
    route40x18,
    route40x19,
    route40x20,
    route40x21,
    route40x22,
    route40x23,
    route40x24,
    route40x25,
    route40x26,
    route40x27,
    route40x28,
    route40x29,
    route40x30,
    route40x31,
    route40x32,
    route40x33,
    route40x34,
    route40x35,
    route40x36,
    route40x37,
    route40x38,
    route40x39,
    route40x40,
    route40x41,
    route40x42,
    route40x43,
    route40x44,
    route40x45,
    route40x46,
    route40x47,
    route40x48,
    route40x49,
    route40x50,
    route40x51,
    route40x52,
    route40x53,
    route40x54,
    route40x55,
    route40x56,
    route40x57,
    route40x58,
    route40x59,
    route40x60,
    route40x61,
    route40x62,
    route40x63,
    route40x64,
    route40x65,
    route40x66,
    route40x67,
    route40x68,
    route40x69,
    route40x70,
    route40x71,
    route40x72,
    route40x73,by simp⟩

#print axioms routeTable40_valid
end
end KiwiLean.S0047.FiniteCore
