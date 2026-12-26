import KiwiLean.S0047.FiniteRouteAtoms27
import KiwiLean.S0047.FiniteRouteAtoms30
import KiwiLean.S0047.FiniteRouteAtoms37

/-! Column patterns restored from earlier source degrees at degree 44. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem routeMove44x0 : ([10,8,6,5,4,3,2,2,1,1]++[1]).Perm [11,8,6,5,4,3,2,2,1,1] ∨ ShortTurn ([10,8,6,5,4,3,2,2,1,1]++[1]) [11,8,6,5,4,3,2,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove44x1 : ([11,8,6,5,4,3,2,2,1,1]++[1]).Perm [11,8,6,5,4,3,2,2,1,1,1] ∨ ShortTurn ([11,8,6,5,4,3,2,2,1,1]++[1]) [11,8,6,5,4,3,2,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route44x0 : Reach 34 [1,1] := by
  have H0 := Route.step (v:=[11,8,6,5,4,3,2,2,1,1]) (y:=[1]) (Route.start 32)
    routeAtom1x1 routeMove44x0 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,6,5,4,3,2,2,1,1,1]) (y:=[1,1]) H0
    routeAtom1x1 routeMove44x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove44x2 : ([9,7,6,5,4,3,2,1,1]++[2,1]).Perm [11,8,6,5,4,3,2,1,1] ∨ ShortTurn ([9,7,6,5,4,3,2,1,1]++[2,1]) [11,8,6,5,4,3,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove44x3 : ([11,8,6,5,4,3,2,1,1]++[2,1]).Perm [11,8,6,5,4,3,2,2,1,1,1] ∨ ShortTurn ([11,8,6,5,4,3,2,1,1]++[2,1]) [11,8,6,5,4,3,2,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route44x1 : Reach 34 [3,3] := by
  have H0 := Route.step (v:=[11,8,6,5,4,3,2,1,1]) (y:=[3]) (Route.start 28)
    routeAtom21x3 routeMove44x2 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,6,5,4,3,2,2,1,1,1]) (y:=[3,3]) H0
    routeAtom21x3 routeMove44x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove44x4 : ([7,6,5,4,3,2,1]++[4,2,1,1]).Perm [11,8,6,5,3,2,1] ∨ ShortTurn ([7,6,5,4,3,2,1]++[4,2,1,1]) [11,8,6,5,3,2,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove44x5 : ([11,8,6,5,3,2,1]++[4,2,1,1]).Perm [11,8,6,5,4,3,2,2,1,1,1] ∨ ShortTurn ([11,8,6,5,3,2,1]++[4,2,1,1]) [11,8,6,5,4,3,2,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route44x2 : Reach 34 [8,8] := by
  have H0 := Route.step (v:=[11,8,6,5,3,2,1]) (y:=[8]) (Route.start 18)
    routeAtom4211x8 routeMove44x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,6,5,4,3,2,2,1,1,1]) (y:=[8,8]) H0
    routeAtom4211x8 routeMove44x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route44x3 : Reach 34 [3,2,1] := by
  have H0 := Route.step (v:=[11,8,6,5,4,3,2,1,1]) (y:=[3]) (Route.start 28)
    routeAtom21x3 routeMove44x2 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,6,5,4,3,2,2,1,1,1]) (y:=[3,2,1]) H0
    routeAtom21x21 routeMove44x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove44x6 : ([8,6,5,4,3,2,1,1]++[5,2,1]).Perm [11,8,6,5,4,2,1,1] ∨ ShortTurn ([8,6,5,4,3,2,1,1]++[5,2,1]) [11,8,6,5,4,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove44x7 : ([11,8,6,5,4,2,1,1]++[3,2,1]).Perm [11,8,6,5,4,3,2,2,1,1,1] ∨ ShortTurn ([11,8,6,5,4,2,1,1]++[3,2,1]) [11,8,6,5,4,3,2,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route44x4 : Reach 34 [6,4,4] := by
  have H0 := Route.step (v:=[11,8,6,5,4,2,1,1]) (y:=[4,4]) (Route.start 20)
    routeAtom521x44 routeMove44x6 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,6,5,4,3,2,2,1,1,1]) (y:=[6,4,4]) H0
    routeAtom321x6 routeMove44x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route44x5 : Reach 34 [6,5,3] := by
  have H0 := Route.step (v:=[11,8,6,5,4,2,1,1]) (y:=[5,3]) (Route.start 20)
    routeAtom521x53 routeMove44x6 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,6,5,4,3,2,2,1,1,1]) (y:=[6,5,3]) H0
    routeAtom321x6 routeMove44x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route44x6 : Reach 34 [8,4,4] := by
  have H0 := Route.step (v:=[11,8,6,5,3,2,1]) (y:=[8]) (Route.start 18)
    routeAtom4211x8 routeMove44x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,6,5,4,3,2,2,1,1,1]) (y:=[8,4,4]) H0
    routeAtom4211x44 routeMove44x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route44x7 : Reach 34 [8,5,3] := by
  have H0 := Route.step (v:=[11,8,6,5,3,2,1]) (y:=[8]) (Route.start 18)
    routeAtom4211x8 routeMove44x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,6,5,4,3,2,2,1,1,1]) (y:=[8,5,3]) H0
    routeAtom4211x53 routeMove44x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route44x8 : Reach 34 [8,6,2] := by
  have H0 := Route.step (v:=[11,8,6,5,3,2,1]) (y:=[8]) (Route.start 18)
    routeAtom4211x8 routeMove44x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,6,5,4,3,2,2,1,1,1]) (y:=[8,6,2]) H0
    routeAtom4211x62 routeMove44x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route44x9 : Reach 34 [8,7,1] := by
  have H0 := Route.step (v:=[11,8,6,5,3,2,1]) (y:=[8]) (Route.start 18)
    routeAtom4211x8 routeMove44x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,6,5,4,3,2,2,1,1,1]) (y:=[8,7,1]) H0
    routeAtom4211x71 routeMove44x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route44x10 : Reach 34 [4,4,4,2] := by
  have H0 := Route.step (v:=[11,8,6,5,4,2,1,1]) (y:=[4,4]) (Route.start 20)
    routeAtom521x44 routeMove44x6 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,6,5,4,3,2,2,1,1,1]) (y:=[4,4,4,2]) H0
    routeAtom321x42 routeMove44x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove44x8 : ([8,6,5,4,3,2,1,1]++[4,2,1]).Perm [11,8,6,5,3,2,1,1] ∨ ShortTurn ([8,6,5,4,3,2,1,1]++[4,2,1]) [11,8,6,5,3,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove44x9 : ([11,8,6,5,3,2,1,1]++[4,2,1]).Perm [11,8,6,5,4,3,2,2,1,1,1] ∨ ShortTurn ([11,8,6,5,3,2,1,1]++[4,2,1]) [11,8,6,5,4,3,2,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route44x11 : Reach 34 [5,4,3,2] := by
  have H0 := Route.step (v:=[11,8,6,5,3,2,1,1]) (y:=[4,3]) (Route.start 20)
    routeAtom421x43 routeMove44x8 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,6,5,4,3,2,2,1,1,1]) (y:=[5,4,3,2]) H0
    routeAtom421x52 routeMove44x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route44x12 : Reach 34 [5,4,4,1] := by
  have H0 := Route.step (v:=[11,8,6,5,4,2,1,1]) (y:=[4,4]) (Route.start 20)
    routeAtom521x44 routeMove44x6 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,6,5,4,3,2,2,1,1,1]) (y:=[5,4,4,1]) H0
    routeAtom321x51 routeMove44x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route44x13 : Reach 34 [5,5,2,2] := by
  have H0 := Route.step (v:=[11,8,6,5,3,2,1,1]) (y:=[5,2]) (Route.start 20)
    routeAtom421x52 routeMove44x8 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,6,5,4,3,2,2,1,1,1]) (y:=[5,5,2,2]) H0
    routeAtom421x52 routeMove44x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route44x14 : Reach 34 [5,5,3,1] := by
  have H0 := Route.step (v:=[11,8,6,5,4,2,1,1]) (y:=[5,3]) (Route.start 20)
    routeAtom521x53 routeMove44x6 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,6,5,4,3,2,2,1,1,1]) (y:=[5,5,3,1]) H0
    routeAtom321x51 routeMove44x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route44x15 : Reach 34 [6,4,2,2] := by
  have H0 := Route.step (v:=[11,8,6,5,4,2,1,1]) (y:=[4,2,2]) (Route.start 20)
    routeAtom521x422 routeMove44x6 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,6,5,4,3,2,2,1,1,1]) (y:=[6,4,2,2]) H0
    routeAtom321x6 routeMove44x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route44x16 : Reach 34 [6,4,3,1] := by
  have H0 := Route.step (v:=[11,8,6,5,3,2,1,1]) (y:=[4,3]) (Route.start 20)
    routeAtom421x43 routeMove44x8 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,6,5,4,3,2,2,1,1,1]) (y:=[6,4,3,1]) H0
    routeAtom421x61 routeMove44x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route44x17 : Reach 34 [6,5,2,1] := by
  have H0 := Route.step (v:=[11,8,6,5,3,2,1,1]) (y:=[5,2]) (Route.start 20)
    routeAtom421x52 routeMove44x8 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,6,5,4,3,2,2,1,1,1]) (y:=[6,5,2,1]) H0
    routeAtom421x61 routeMove44x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove44x10 : ([8,6,5,3,3,2,1,1]++[4,2,1]).Perm [11,8,6,4,3,2,1,1] ∨ ShortTurn ([8,6,5,3,3,2,1,1]++[4,2,1]) [11,8,6,4,3,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove44x11 : ([11,8,6,4,3,2,1,1]++[5,2,1]).Perm [11,8,6,5,4,3,2,2,1,1,1] ∨ ShortTurn ([11,8,6,4,3,2,1,1]++[5,2,1]) [11,8,6,5,4,3,2,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route44x18 : Reach 34 [4,4,4,3] := by
  have H0 := Route.step (v:=[11,8,6,4,3,2,1,1]) (y:=[4,3]) (Route.start 19)
    routeAtom421x43 routeMove44x10 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,6,5,4,3,2,2,1,1,1]) (y:=[4,4,4,3]) H0
    routeAtom521x44 routeMove44x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route44x19 : Reach 34 [5,4,4,2] := by
  have H0 := Route.step (v:=[11,8,6,4,3,2,1,1]) (y:=[5,2]) (Route.start 19)
    routeAtom421x52 routeMove44x10 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,6,5,4,3,2,2,1,1,1]) (y:=[5,4,4,2]) H0
    routeAtom521x44 routeMove44x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route44x20 : Reach 34 [5,5,3,2] := by
  have H0 := Route.step (v:=[11,8,6,4,3,2,1,1]) (y:=[5,2]) (Route.start 19)
    routeAtom421x52 routeMove44x10 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,6,5,4,3,2,2,1,1,1]) (y:=[5,5,3,2]) H0
    routeAtom521x53 routeMove44x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route44x21 : Reach 34 [4,4,4,4] := by
  have H0 := Route.step (v:=[11,8,6,5,3,2,1]) (y:=[4,4]) (Route.start 18)
    routeAtom4211x44 routeMove44x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,6,5,4,3,2,2,1,1,1]) (y:=[4,4,4,4]) H0
    routeAtom4211x44 routeMove44x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route44x22 : Reach 34 [5,4,4,3] := by
  have H0 := Route.step (v:=[11,8,6,5,3,2,1]) (y:=[4,4]) (Route.start 18)
    routeAtom4211x44 routeMove44x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,6,5,4,3,2,2,1,1,1]) (y:=[5,4,4,3]) H0
    routeAtom4211x53 routeMove44x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove44x12 : ([7,6,5,4,3,2,1]++[5,2,1,1]).Perm [11,8,6,5,4,2,1] ∨ ShortTurn ([7,6,5,4,3,2,1]++[5,2,1,1]) [11,8,6,5,4,2,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove44x13 : ([11,8,6,5,4,2,1]++[3,2,1,1]).Perm [11,8,6,5,4,3,2,2,1,1,1] ∨ ShortTurn ([11,8,6,5,4,2,1]++[3,2,1,1]) [11,8,6,5,4,3,2,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route44x23 : Reach 34 [5,5,4,2] := by
  have H0 := Route.step (v:=[11,8,6,5,4,2,1]) (y:=[5,4]) (Route.start 18)
    routeAtom5211x54 routeMove44x12 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,6,5,4,3,2,2,1,1,1]) (y:=[5,5,4,2]) H0
    routeAtom3211x52 routeMove44x13 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route44x24 : Reach 34 [6,5,4,1] := by
  have H0 := Route.step (v:=[11,8,6,5,4,2,1]) (y:=[5,4]) (Route.start 18)
    routeAtom5211x54 routeMove44x12 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,6,5,4,3,2,2,1,1,1]) (y:=[6,5,4,1]) H0
    routeAtom3211x61 routeMove44x13 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route44x25 : Reach 34 [6,6,2,2] := by
  have H0 := Route.step (v:=[11,8,6,5,3,2,1]) (y:=[6,2]) (Route.start 18)
    routeAtom4211x62 routeMove44x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,6,5,4,3,2,2,1,1,1]) (y:=[6,6,2,2]) H0
    routeAtom4211x62 routeMove44x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route44x26 : Reach 34 [6,6,3,1] := by
  have H0 := Route.step (v:=[11,8,6,5,4,2,1]) (y:=[6,3]) (Route.start 18)
    routeAtom5211x63 routeMove44x12 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,6,5,4,3,2,2,1,1,1]) (y:=[6,6,3,1]) H0
    routeAtom3211x61 routeMove44x13 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route44x27 : Reach 34 [7,4,3,2] := by
  have H0 := Route.step (v:=[11,8,6,5,4,2,1]) (y:=[7,2]) (Route.start 18)
    routeAtom5211x72 routeMove44x12 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,6,5,4,3,2,2,1,1,1]) (y:=[7,4,3,2]) H0
    routeAtom3211x43 routeMove44x13 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route44x28 : Reach 34 [7,4,4,1] := by
  have H0 := Route.step (v:=[11,8,6,5,3,2,1]) (y:=[4,4]) (Route.start 18)
    routeAtom4211x44 routeMove44x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,6,5,4,3,2,2,1,1,1]) (y:=[7,4,4,1]) H0
    routeAtom4211x71 routeMove44x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route44x29 : Reach 34 [7,5,2,2] := by
  have H0 := Route.step (v:=[11,8,6,5,4,2,1]) (y:=[7,2]) (Route.start 18)
    routeAtom5211x72 routeMove44x12 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,6,5,4,3,2,2,1,1,1]) (y:=[7,5,2,2]) H0
    routeAtom3211x52 routeMove44x13 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route44x30 : Reach 34 [7,5,3,1] := by
  have H0 := Route.step (v:=[11,8,6,5,3,2,1]) (y:=[5,3]) (Route.start 18)
    routeAtom4211x53 routeMove44x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,6,5,4,3,2,2,1,1,1]) (y:=[7,5,3,1]) H0
    routeAtom4211x71 routeMove44x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route44x31 : Reach 34 [7,6,2,1] := by
  have H0 := Route.step (v:=[11,8,6,5,3,2,1]) (y:=[6,2]) (Route.start 18)
    routeAtom4211x62 routeMove44x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,6,5,4,3,2,2,1,1,1]) (y:=[7,6,2,1]) H0
    routeAtom4211x71 routeMove44x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route44x32 : Reach 34 [8,4,2,2] := by
  have H0 := Route.step (v:=[11,8,6,5,3,2,1]) (y:=[8]) (Route.start 18)
    routeAtom4211x8 routeMove44x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,6,5,4,3,2,2,1,1,1]) (y:=[8,4,2,2]) H0
    routeAtom4211x422 routeMove44x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route44x33 : Reach 34 [8,4,3,1] := by
  have H0 := Route.step (v:=[11,8,6,5,3,2,1]) (y:=[8]) (Route.start 18)
    routeAtom4211x8 routeMove44x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,6,5,4,3,2,2,1,1,1]) (y:=[8,4,3,1]) H0
    routeAtom4211x431 routeMove44x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route44x34 : Reach 34 [8,5,2,1] := by
  have H0 := Route.step (v:=[11,8,6,5,3,2,1]) (y:=[8]) (Route.start 18)
    routeAtom4211x8 routeMove44x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,6,5,4,3,2,2,1,1,1]) (y:=[8,5,2,1]) H0
    routeAtom4211x521 routeMove44x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove44x14 : ([8,6,4,3,2,2,1,1]++[4,4,1]).Perm [11,8,6,5,2,2,1,1] ∨ ShortTurn ([8,6,4,3,2,2,1,1]++[4,4,1]) [11,8,6,5,2,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove44x15 : ([11,8,6,5,2,2,1,1]++[4,3,1]).Perm [11,8,6,5,4,3,2,2,1,1,1] ∨ ShortTurn ([11,8,6,5,2,2,1,1]++[4,3,1]) [11,8,6,5,4,3,2,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route44x35 : Reach 34 [5,4,4,4] := by
  have H0 := Route.step (v:=[11,8,6,5,2,2,1,1]) (y:=[5,4]) (Route.start 17)
    routeAtom441x54 routeMove44x14 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,6,5,4,3,2,2,1,1,1]) (y:=[5,4,4,4]) H0
    routeAtom431x44 routeMove44x15 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route44x36 : Reach 34 [5,5,4,3] := by
  have H0 := Route.step (v:=[11,8,6,5,2,2,1,1]) (y:=[5,4]) (Route.start 17)
    routeAtom441x54 routeMove44x14 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,6,5,4,3,2,2,1,1,1]) (y:=[5,5,4,3]) H0
    routeAtom431x53 routeMove44x15 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route44x37 : Reach 34 [6,5,4,2] := by
  have H0 := Route.step (v:=[11,8,6,5,2,2,1,1]) (y:=[5,4]) (Route.start 17)
    routeAtom441x54 routeMove44x14 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,6,5,4,3,2,2,1,1,1]) (y:=[6,5,4,2]) H0
    routeAtom431x62 routeMove44x15 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route44x38 : Reach 34 [6,6,3,2] := by
  have H0 := Route.step (v:=[11,8,6,5,2,2,1,1]) (y:=[6,3]) (Route.start 17)
    routeAtom441x63 routeMove44x14 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,6,5,4,3,2,2,1,1,1]) (y:=[6,6,3,2]) H0
    routeAtom431x62 routeMove44x15 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove44x16 : ([7,6,4,4,2,2,1]++[4,3,1,1]).Perm [11,8,6,5,2,2,1] ∨ ShortTurn ([7,6,4,4,2,2,1]++[4,3,1,1]) [11,8,6,5,2,2,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove44x17 : ([11,8,6,5,2,2,1]++[4,3,1,1]).Perm [11,8,6,5,4,3,2,2,1,1,1] ∨ ShortTurn ([11,8,6,5,2,2,1]++[4,3,1,1]) [11,8,6,5,4,3,2,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route44x39 : Reach 34 [5,5,4,4] := by
  have H0 := Route.step (v:=[11,8,6,5,2,2,1]) (y:=[5,4]) (Route.start 16)
    routeAtom4311x54 routeMove44x16 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,6,5,4,3,2,2,1,1,1]) (y:=[5,5,4,4]) H0
    routeAtom4311x54 routeMove44x17 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route44x40 : Reach 34 [7,5,4,2] := by
  have H0 := Route.step (v:=[11,8,6,5,2,2,1]) (y:=[5,4]) (Route.start 16)
    routeAtom4311x54 routeMove44x16 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,6,5,4,3,2,2,1,1,1]) (y:=[7,5,4,2]) H0
    routeAtom4311x72 routeMove44x17 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route44x41 : Reach 34 [7,6,3,2] := by
  have H0 := Route.step (v:=[11,8,6,5,2,2,1]) (y:=[6,3]) (Route.start 16)
    routeAtom4311x63 routeMove44x16 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,6,5,4,3,2,2,1,1,1]) (y:=[7,6,3,2]) H0
    routeAtom4311x72 routeMove44x17 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route44x42 : Reach 34 [7,7,2,2] := by
  have H0 := Route.step (v:=[11,8,6,5,2,2,1]) (y:=[7,2]) (Route.start 16)
    routeAtom4311x72 routeMove44x16 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,6,5,4,3,2,2,1,1,1]) (y:=[7,7,2,2]) H0
    routeAtom4311x72 routeMove44x17 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route44x43 : Reach 34 [8,5,4,1] := by
  have H0 := Route.step (v:=[11,8,6,5,2,2,1]) (y:=[5,4]) (Route.start 16)
    routeAtom4311x54 routeMove44x16 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,6,5,4,3,2,2,1,1,1]) (y:=[8,5,4,1]) H0
    routeAtom4311x81 routeMove44x17 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route44x44 : Reach 34 [8,6,3,1] := by
  have H0 := Route.step (v:=[11,8,6,5,2,2,1]) (y:=[6,3]) (Route.start 16)
    routeAtom4311x63 routeMove44x16 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,6,5,4,3,2,2,1,1,1]) (y:=[8,6,3,1]) H0
    routeAtom4311x81 routeMove44x17 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove44x18 : ([9,6,5,4,3,2,1,1,1]++[6,2]).Perm [11,8,6,5,4,3,1,1,1] ∨ ShortTurn ([9,6,5,4,3,2,1,1,1]++[6,2]) [11,8,6,5,4,3,1,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove44x19 : ([11,8,6,5,4,3,1,1,1]++[2,2]).Perm [11,8,6,5,4,3,2,2,1,1,1] ∨ ShortTurn ([11,8,6,5,4,3,1,1,1]++[2,2]) [11,8,6,5,4,3,2,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route44x45 : Reach 34 [4,2,2,2,2] := by
  have H0 := Route.step (v:=[11,8,6,5,4,3,1,1,1]) (y:=[2,2,2,2]) (Route.start 22)
    routeAtom62x2222 routeMove44x18 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,6,5,4,3,2,2,1,1,1]) (y:=[4,2,2,2,2]) H0
    routeAtom22x4 routeMove44x19 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route44x46 : Reach 34 [4,4,2,2,2] := by
  have H0 := Route.step (v:=[11,8,6,5,4,2,1,1]) (y:=[4,4]) (Route.start 20)
    routeAtom521x44 routeMove44x6 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,6,5,4,3,2,2,1,1,1]) (y:=[4,4,2,2,2]) H0
    routeAtom321x222 routeMove44x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route44x47 : Reach 34 [5,3,2,2,2] := by
  have H0 := Route.step (v:=[11,8,6,5,3,2,1,1]) (y:=[5,2]) (Route.start 20)
    routeAtom421x52 routeMove44x8 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,6,5,4,3,2,2,1,1,1]) (y:=[5,3,2,2,2]) H0
    routeAtom421x322 routeMove44x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route44x48 : Reach 34 [5,4,2,2,1] := by
  have H0 := Route.step (v:=[11,8,6,5,3,2,1,1]) (y:=[5,2]) (Route.start 20)
    routeAtom421x52 routeMove44x8 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,6,5,4,3,2,2,1,1,1]) (y:=[5,4,2,2,1]) H0
    routeAtom421x421 routeMove44x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route44x49 : Reach 34 [6,2,2,2,2] := by
  have H0 := Route.step (v:=[11,8,6,5,4,2,1,1]) (y:=[2,2,2,2]) (Route.start 20)
    routeAtom521x2222 routeMove44x6 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,6,5,4,3,2,2,1,1,1]) (y:=[6,2,2,2,2]) H0
    routeAtom321x6 routeMove44x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route44x50 : Reach 34 [4,4,3,2,2] := by
  have H0 := Route.step (v:=[11,8,6,4,3,2,1,1]) (y:=[4,3]) (Route.start 19)
    routeAtom421x43 routeMove44x10 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,6,5,4,3,2,2,1,1,1]) (y:=[4,4,3,2,2]) H0
    routeAtom521x422 routeMove44x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route44x51 : Reach 34 [5,4,2,2,2] := by
  have H0 := Route.step (v:=[11,8,6,4,3,2,1,1]) (y:=[5,2]) (Route.start 19)
    routeAtom421x52 routeMove44x10 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,6,5,4,3,2,2,1,1,1]) (y:=[5,4,2,2,2]) H0
    routeAtom521x422 routeMove44x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route44x52 : Reach 34 [7,3,2,2,2] := by
  have H0 := Route.step (v:=[11,8,6,5,4,2,1]) (y:=[7,2]) (Route.start 18)
    routeAtom5211x72 routeMove44x12 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,6,5,4,3,2,2,1,1,1]) (y:=[7,3,2,2,2]) H0
    routeAtom3211x322 routeMove44x13 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route44x53 : Reach 34 [7,4,2,2,1] := by
  have H0 := Route.step (v:=[11,8,6,5,3,2,1]) (y:=[7,1]) (Route.start 18)
    routeAtom4211x71 routeMove44x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,6,5,4,3,2,2,1,1,1]) (y:=[7,4,2,2,1]) H0
    routeAtom4211x422 routeMove44x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route44x54 : Reach 34 [8,2,2,2,2] := by
  have H0 := Route.step (v:=[11,8,6,5,3,2,1]) (y:=[8]) (Route.start 18)
    routeAtom4211x8 routeMove44x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,6,5,4,3,2,2,1,1,1]) (y:=[8,2,2,2,2]) H0
    routeAtom4211x2222 routeMove44x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route44x55 : Reach 34 [6,5,2,2,2] := by
  have H0 := Route.step (v:=[11,8,6,5,2,2,1,1]) (y:=[5,2,2]) (Route.start 17)
    routeAtom441x522 routeMove44x14 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,6,5,4,3,2,2,1,1,1]) (y:=[6,5,2,2,2]) H0
    routeAtom431x62 routeMove44x15 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route44x56 : Reach 34 [2,2,2,2,2,2] := by
  have H0 := Route.step (v:=[11,8,6,5,4,3,1,1,1]) (y:=[2,2,2,2]) (Route.start 22)
    routeAtom62x2222 routeMove44x18 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,6,5,4,3,2,2,1,1,1]) (y:=[2,2,2,2,2,2]) H0
    routeAtom22x22 routeMove44x19 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route44x57 : Reach 34 [5,2,2,2,2,1] := by
  have H0 := Route.step (v:=[11,8,6,5,3,2,1,1]) (y:=[5,2]) (Route.start 20)
    routeAtom421x52 routeMove44x8 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,6,5,4,3,2,2,1,1,1]) (y:=[5,2,2,2,2,1]) H0
    routeAtom421x2221 routeMove44x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route44x58 : Reach 34 [5,2,2,2,2,2] := by
  have H0 := Route.step (v:=[11,8,6,4,3,2,1,1]) (y:=[5,2]) (Route.start 19)
    routeAtom421x52 routeMove44x10 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,6,5,4,3,2,2,1,1,1]) (y:=[5,2,2,2,2,2]) H0
    routeAtom521x2222 routeMove44x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route44x59 : Reach 34 [7,2,2,2,2,1] := by
  have H0 := Route.step (v:=[11,8,6,5,3,2,1]) (y:=[7,1]) (Route.start 18)
    routeAtom4211x71 routeMove44x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,6,5,4,3,2,2,1,1,1]) (y:=[7,2,2,2,2,1]) H0
    routeAtom4211x2222 routeMove44x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

def routeTable44 : List (List ℕ) := [
  [1,1],
  [3,3],
  [8,8],
  [3,2,1],
  [6,4,4],
  [6,5,3],
  [8,4,4],
  [8,5,3],
  [8,6,2],
  [8,7,1],
  [4,4,4,2],
  [5,4,3,2],
  [5,4,4,1],
  [5,5,2,2],
  [5,5,3,1],
  [6,4,2,2],
  [6,4,3,1],
  [6,5,2,1],
  [4,4,4,3],
  [5,4,4,2],
  [5,5,3,2],
  [4,4,4,4],
  [5,4,4,3],
  [5,5,4,2],
  [6,5,4,1],
  [6,6,2,2],
  [6,6,3,1],
  [7,4,3,2],
  [7,4,4,1],
  [7,5,2,2],
  [7,5,3,1],
  [7,6,2,1],
  [8,4,2,2],
  [8,4,3,1],
  [8,5,2,1],
  [5,4,4,4],
  [5,5,4,3],
  [6,5,4,2],
  [6,6,3,2],
  [5,5,4,4],
  [7,5,4,2],
  [7,6,3,2],
  [7,7,2,2],
  [8,5,4,1],
  [8,6,3,1],
  [4,2,2,2,2],
  [4,4,2,2,2],
  [5,3,2,2,2],
  [5,4,2,2,1],
  [6,2,2,2,2],
  [4,4,3,2,2],
  [5,4,2,2,2],
  [7,3,2,2,2],
  [7,4,2,2,1],
  [8,2,2,2,2],
  [6,5,2,2,2],
  [2,2,2,2,2,2],
  [5,2,2,2,2,1],
  [5,2,2,2,2,2],
  [7,2,2,2,2,1]]

theorem routeTable44_valid : ∀ w ∈ routeTable44, Reach 34 w := by
  simp only [routeTable44,List.forall_mem_cons]
  exact ⟨route44x0,
    route44x1,
    route44x2,
    route44x3,
    route44x4,
    route44x5,
    route44x6,
    route44x7,
    route44x8,
    route44x9,
    route44x10,
    route44x11,
    route44x12,
    route44x13,
    route44x14,
    route44x15,
    route44x16,
    route44x17,
    route44x18,
    route44x19,
    route44x20,
    route44x21,
    route44x22,
    route44x23,
    route44x24,
    route44x25,
    route44x26,
    route44x27,
    route44x28,
    route44x29,
    route44x30,
    route44x31,
    route44x32,
    route44x33,
    route44x34,
    route44x35,
    route44x36,
    route44x37,
    route44x38,
    route44x39,
    route44x40,
    route44x41,
    route44x42,
    route44x43,
    route44x44,
    route44x45,
    route44x46,
    route44x47,
    route44x48,
    route44x49,
    route44x50,
    route44x51,
    route44x52,
    route44x53,
    route44x54,
    route44x55,
    route44x56,
    route44x57,
    route44x58,
    route44x59,by simp⟩

#print axioms routeTable44_valid
end
end KiwiLean.S0047.FiniteCore
