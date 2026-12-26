import KiwiLean.S0047.FiniteRouteAtoms27
import KiwiLean.S0047.FiniteRouteAtoms30
import KiwiLean.S0047.FiniteRouteAtoms37

/-! Column patterns restored from earlier source degrees at degree 42. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem routeMove42x0 : ([7,6,5,4,3,2,1]++[5,2,1]).Perm [10,8,6,5,4,2,1] ∨ ShortTurn ([7,6,5,4,3,2,1]++[5,2,1]) [10,8,6,5,4,2,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove42x1 : ([10,8,6,5,4,2,1]++[3,2,1]).Perm [10,8,6,5,4,3,2,2,1,1] ∨ ShortTurn ([10,8,6,5,4,2,1]++[3,2,1]) [10,8,6,5,4,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route42x0 : Reach 32 [6,4,4] := by
  have H0 := Route.step (v:=[10,8,6,5,4,2,1]) (y:=[4,4]) (Route.start 18)
    routeAtom521x44 routeMove42x0 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[6,4,4]) H0
    routeAtom321x6 routeMove42x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x1 : Reach 32 [6,5,3] := by
  have H0 := Route.step (v:=[10,8,6,5,4,2,1]) (y:=[5,3]) (Route.start 18)
    routeAtom521x53 routeMove42x0 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[6,5,3]) H0
    routeAtom321x6 routeMove42x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove42x2 : ([9,7,6,5,4,3,2,1,1]++[2]).Perm [10,8,6,5,4,3,2,1,1] ∨ ShortTurn ([9,7,6,5,4,3,2,1,1]++[2]) [10,8,6,5,4,3,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove42x3 : ([10,8,6,5,4,3,2,1,1]++[2]).Perm [10,8,6,5,4,3,2,2,1,1] ∨ ShortTurn ([10,8,6,5,4,3,2,1,1]++[2]) [10,8,6,5,4,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route42x2 : Reach 32 [1,1,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,4,3,2,1,1]) (y:=[1,1]) (Route.start 28)
    routeAtom2x11 routeMove42x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[1,1,1,1]) H0
    routeAtom2x11 routeMove42x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove42x4 : ([8,6,5,4,3,2,1,1]++[4,2]).Perm [10,8,6,5,3,2,1,1] ∨ ShortTurn ([8,6,5,4,3,2,1,1]++[4,2]) [10,8,6,5,3,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove42x5 : ([10,8,6,5,3,2,1,1]++[4,2]).Perm [10,8,6,5,4,3,2,2,1,1] ∨ ShortTurn ([10,8,6,5,3,2,1,1]++[4,2]) [10,8,6,5,4,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route42x3 : Reach 32 [3,3,3,3] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1,1]) (y:=[3,3]) (Route.start 20)
    routeAtom42x33 routeMove42x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[3,3,3,3]) H0
    routeAtom42x33 routeMove42x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove42x6 : ([7,6,5,4,3,2,1]++[4,2,1]).Perm [10,8,6,5,3,2,1] ∨ ShortTurn ([7,6,5,4,3,2,1]++[4,2,1]) [10,8,6,5,3,2,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove42x7 : ([10,8,6,5,3,2,1]++[4,2,1]).Perm [10,8,6,5,4,3,2,2,1,1] ∨ ShortTurn ([10,8,6,5,3,2,1]++[4,2,1]) [10,8,6,5,4,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route42x4 : Reach 32 [4,4,3,3] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[4,3]) (Route.start 18)
    routeAtom421x43 routeMove42x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[4,4,3,3]) H0
    routeAtom421x43 routeMove42x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x5 : Reach 32 [4,4,4,2] := by
  have H0 := Route.step (v:=[10,8,6,5,4,2,1]) (y:=[4,4]) (Route.start 18)
    routeAtom521x44 routeMove42x0 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[4,4,4,2]) H0
    routeAtom321x42 routeMove42x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x6 : Reach 32 [5,3,3,3] := by
  have H0 := Route.step (v:=[10,8,6,5,4,2,1]) (y:=[5,3]) (Route.start 18)
    routeAtom521x53 routeMove42x0 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[5,3,3,3]) H0
    routeAtom321x33 routeMove42x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x7 : Reach 32 [5,4,3,2] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[4,3]) (Route.start 18)
    routeAtom421x43 routeMove42x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[5,4,3,2]) H0
    routeAtom421x52 routeMove42x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x8 : Reach 32 [5,4,4,1] := by
  have H0 := Route.step (v:=[10,8,6,5,4,2,1]) (y:=[4,4]) (Route.start 18)
    routeAtom521x44 routeMove42x0 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[5,4,4,1]) H0
    routeAtom321x51 routeMove42x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x9 : Reach 32 [5,5,2,2] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[5,2]) (Route.start 18)
    routeAtom421x52 routeMove42x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[5,5,2,2]) H0
    routeAtom421x52 routeMove42x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x10 : Reach 32 [5,5,3,1] := by
  have H0 := Route.step (v:=[10,8,6,5,4,2,1]) (y:=[5,3]) (Route.start 18)
    routeAtom521x53 routeMove42x0 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[5,5,3,1]) H0
    routeAtom321x51 routeMove42x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x11 : Reach 32 [6,3,3,2] := by
  have H0 := Route.step (v:=[10,8,6,5,4,2,1]) (y:=[3,3,2]) (Route.start 18)
    routeAtom521x332 routeMove42x0 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[6,3,3,2]) H0
    routeAtom321x6 routeMove42x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x12 : Reach 32 [6,4,2,2] := by
  have H0 := Route.step (v:=[10,8,6,5,4,2,1]) (y:=[4,2,2]) (Route.start 18)
    routeAtom521x422 routeMove42x0 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[6,4,2,2]) H0
    routeAtom321x6 routeMove42x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x13 : Reach 32 [6,4,3,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[4,3]) (Route.start 18)
    routeAtom421x43 routeMove42x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[6,4,3,1]) H0
    routeAtom421x61 routeMove42x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x14 : Reach 32 [6,5,2,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[5,2]) (Route.start 18)
    routeAtom421x52 routeMove42x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[6,5,2,1]) H0
    routeAtom421x61 routeMove42x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x15 : Reach 32 [6,6,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[6,1]) (Route.start 18)
    routeAtom421x61 routeMove42x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[6,6,1,1]) H0
    routeAtom421x61 routeMove42x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove42x8 : ([8,6,4,3,2,2,1,1]++[4,4]).Perm [10,8,6,5,2,2,1,1] ∨ ShortTurn ([8,6,4,3,2,2,1,1]++[4,4]) [10,8,6,5,2,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove42x9 : ([10,8,6,5,2,2,1,1]++[4,3]).Perm [10,8,6,5,4,3,2,2,1,1] ∨ ShortTurn ([10,8,6,5,2,2,1,1]++[4,3]) [10,8,6,5,4,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route42x16 : Reach 32 [4,4,4,3] := by
  have H0 := Route.step (v:=[10,8,6,5,2,2,1,1]) (y:=[4,4]) (Route.start 17)
    routeAtom44x44 routeMove42x8 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[4,4,4,3]) H0
    routeAtom43x43 routeMove42x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove42x10 : ([7,6,4,4,2,2,1]++[4,3,1]).Perm [10,8,6,5,2,2,1] ∨ ShortTurn ([7,6,4,4,2,2,1]++[4,3,1]) [10,8,6,5,2,2,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove42x11 : ([10,8,6,5,2,2,1]++[4,3,1]).Perm [10,8,6,5,4,3,2,2,1,1] ∨ ShortTurn ([10,8,6,5,2,2,1]++[4,3,1]) [10,8,6,5,4,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route42x17 : Reach 32 [4,4,4,4] := by
  have H0 := Route.step (v:=[10,8,6,5,2,2,1]) (y:=[4,4]) (Route.start 16)
    routeAtom431x44 routeMove42x10 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[4,4,4,4]) H0
    routeAtom431x44 routeMove42x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x18 : Reach 32 [5,4,4,3] := by
  have H0 := Route.step (v:=[10,8,6,5,2,2,1]) (y:=[4,4]) (Route.start 16)
    routeAtom431x44 routeMove42x10 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[5,4,4,3]) H0
    routeAtom431x53 routeMove42x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x19 : Reach 32 [5,5,3,3] := by
  have H0 := Route.step (v:=[10,8,6,5,2,2,1]) (y:=[5,3]) (Route.start 16)
    routeAtom431x53 routeMove42x10 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[5,5,3,3]) H0
    routeAtom431x53 routeMove42x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove42x12 : ([7,6,4,4,2,2,1]++[5,3,1]).Perm [10,8,6,5,3,2,1] ∨ ShortTurn ([7,6,4,4,2,2,1]++[5,3,1]) [10,8,6,5,3,2,1] :=
  Or.inr (by decide +kernel)

private theorem route42x20 : Reach 32 [5,5,4,2] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[5,4]) (Route.start 16)
    routeAtom531x54 routeMove42x12 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[5,5,4,2]) H0
    routeAtom421x52 routeMove42x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x21 : Reach 32 [6,4,3,3] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[6,3]) (Route.start 16)
    routeAtom531x63 routeMove42x12 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[6,4,3,3]) H0
    routeAtom421x43 routeMove42x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x22 : Reach 32 [6,5,4,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[5,4]) (Route.start 16)
    routeAtom531x54 routeMove42x12 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[6,5,4,1]) H0
    routeAtom421x61 routeMove42x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x23 : Reach 32 [6,6,2,2] := by
  have H0 := Route.step (v:=[10,8,6,5,2,2,1]) (y:=[6,2]) (Route.start 16)
    routeAtom431x62 routeMove42x10 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[6,6,2,2]) H0
    routeAtom431x62 routeMove42x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x24 : Reach 32 [6,6,3,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[6,3]) (Route.start 16)
    routeAtom531x63 routeMove42x12 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[6,6,3,1]) H0
    routeAtom421x61 routeMove42x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove42x13 : ([7,5,4,4,2,1,1]++[4,3,2]).Perm [10,8,6,5,2,1,1] ∨ ShortTurn ([7,5,4,4,2,1,1]++[4,3,2]) [10,8,6,5,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove42x14 : ([10,8,6,5,2,1,1]++[4,3,2]).Perm [10,8,6,5,4,3,2,2,1,1] ∨ ShortTurn ([10,8,6,5,2,1,1]++[4,3,2]) [10,8,6,5,4,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route42x25 : Reach 32 [5,5,4,4] := by
  have H0 := Route.step (v:=[10,8,6,5,2,1,1]) (y:=[5,4]) (Route.start 14)
    routeAtom432x54 routeMove42x13 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[5,5,4,4]) H0
    routeAtom432x54 routeMove42x14 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x26 : Reach 32 [6,6,3,3] := by
  have H0 := Route.step (v:=[10,8,6,5,2,1,1]) (y:=[6,3]) (Route.start 14)
    routeAtom432x63 routeMove42x13 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[6,6,3,3]) H0
    routeAtom432x63 routeMove42x14 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x27 : Reach 32 [7,5,4,2] := by
  have H0 := Route.step (v:=[10,8,6,5,2,1,1]) (y:=[5,4]) (Route.start 14)
    routeAtom432x54 routeMove42x13 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[7,5,4,2]) H0
    routeAtom432x72 routeMove42x14 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x28 : Reach 32 [7,6,3,2] := by
  have H0 := Route.step (v:=[10,8,6,5,2,1,1]) (y:=[6,3]) (Route.start 14)
    routeAtom432x63 routeMove42x13 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[7,6,3,2]) H0
    routeAtom432x72 routeMove42x14 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x29 : Reach 32 [7,7,2,2] := by
  have H0 := Route.step (v:=[10,8,6,5,2,1,1]) (y:=[7,2]) (Route.start 14)
    routeAtom432x72 routeMove42x13 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[7,7,2,2]) H0
    routeAtom432x72 routeMove42x14 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x30 : Reach 32 [8,5,4,1] := by
  have H0 := Route.step (v:=[10,8,6,5,2,1,1]) (y:=[5,4]) (Route.start 14)
    routeAtom432x54 routeMove42x13 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[8,5,4,1]) H0
    routeAtom432x81 routeMove42x14 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x31 : Reach 32 [8,6,3,1] := by
  have H0 := Route.step (v:=[10,8,6,5,2,1,1]) (y:=[6,3]) (Route.start 14)
    routeAtom432x63 routeMove42x13 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[8,6,3,1]) H0
    routeAtom432x81 routeMove42x14 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x32 : Reach 32 [8,7,2,1] := by
  have H0 := Route.step (v:=[10,8,6,5,2,1,1]) (y:=[7,2]) (Route.start 14)
    routeAtom432x72 routeMove42x13 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[8,7,2,1]) H0
    routeAtom432x81 routeMove42x14 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x33 : Reach 32 [8,8,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,2,1,1]) (y:=[8,1]) (Route.start 14)
    routeAtom432x81 routeMove42x13 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[8,8,1,1]) H0
    routeAtom432x81 routeMove42x14 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove42x15 : ([8,6,5,4,3,2,1,1]++[5,2]).Perm [10,8,6,5,4,2,1,1] ∨ ShortTurn ([8,6,5,4,3,2,1,1]++[5,2]) [10,8,6,5,4,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove42x16 : ([10,8,6,5,4,2,1,1]++[3,2]).Perm [10,8,6,5,4,3,2,2,1,1] ∨ ShortTurn ([10,8,6,5,4,2,1,1]++[3,2]) [10,8,6,5,4,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route42x34 : Reach 32 [3,3,2,2,2] := by
  have H0 := Route.step (v:=[10,8,6,5,4,2,1,1]) (y:=[3,2,2]) (Route.start 20)
    routeAtom52x322 routeMove42x15 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[3,3,2,2,2]) H0
    routeAtom32x32 routeMove42x16 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x35 : Reach 32 [3,3,3,2,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1,1]) (y:=[3,3]) (Route.start 20)
    routeAtom42x33 routeMove42x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[3,3,3,2,1]) H0
    routeAtom42x321 routeMove42x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove42x17 : ([8,6,5,4,3,2,1,1]++[6,2]).Perm [10,8,6,5,4,3,1,1] ∨ ShortTurn ([8,6,5,4,3,2,1,1]++[6,2]) [10,8,6,5,4,3,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove42x18 : ([10,8,6,5,4,3,1,1]++[2,2]).Perm [10,8,6,5,4,3,2,2,1,1] ∨ ShortTurn ([10,8,6,5,4,3,1,1]++[2,2]) [10,8,6,5,4,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route42x36 : Reach 32 [4,2,2,2,2] := by
  have H0 := Route.step (v:=[10,8,6,5,4,3,1,1]) (y:=[2,2,2,2]) (Route.start 20)
    routeAtom62x2222 routeMove42x17 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[4,2,2,2,2]) H0
    routeAtom22x4 routeMove42x18 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x37 : Reach 32 [4,3,2,2,1] := by
  have H0 := Route.step (v:=[10,8,6,5,4,2,1,1]) (y:=[3,2,2]) (Route.start 20)
    routeAtom52x322 routeMove42x15 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[4,3,2,2,1]) H0
    routeAtom32x41 routeMove42x16 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x38 : Reach 32 [4,3,3,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1,1]) (y:=[3,3]) (Route.start 20)
    routeAtom42x33 routeMove42x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[4,3,3,1,1]) H0
    routeAtom42x411 routeMove42x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove42x19 : ([8,6,5,3,3,2,1,1]++[4,2]).Perm [10,8,6,4,3,2,1,1] ∨ ShortTurn ([8,6,5,3,3,2,1,1]++[4,2]) [10,8,6,4,3,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove42x20 : ([10,8,6,4,3,2,1,1]++[5,2]).Perm [10,8,6,5,4,3,2,2,1,1] ∨ ShortTurn ([10,8,6,4,3,2,1,1]++[5,2]) [10,8,6,5,4,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route42x39 : Reach 32 [3,3,3,2,2] := by
  have H0 := Route.step (v:=[10,8,6,4,3,2,1,1]) (y:=[3,3]) (Route.start 19)
    routeAtom42x33 routeMove42x19 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[3,3,3,2,2]) H0
    routeAtom52x322 routeMove42x20 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x40 : Reach 32 [4,3,3,2,2] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[4,3]) (Route.start 18)
    routeAtom421x43 routeMove42x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[4,3,3,2,2]) H0
    routeAtom421x322 routeMove42x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x41 : Reach 32 [4,3,3,3,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[4,3]) (Route.start 18)
    routeAtom421x43 routeMove42x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[4,3,3,3,1]) H0
    routeAtom421x331 routeMove42x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x42 : Reach 32 [4,4,2,2,2] := by
  have H0 := Route.step (v:=[10,8,6,5,4,2,1]) (y:=[4,4]) (Route.start 18)
    routeAtom521x44 routeMove42x0 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[4,4,2,2,2]) H0
    routeAtom321x222 routeMove42x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x43 : Reach 32 [4,4,3,2,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[4,3]) (Route.start 18)
    routeAtom421x43 routeMove42x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[4,4,3,2,1]) H0
    routeAtom421x421 routeMove42x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x44 : Reach 32 [4,4,4,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,4,2,1]) (y:=[4,4]) (Route.start 18)
    routeAtom521x44 routeMove42x0 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[4,4,4,1,1]) H0
    routeAtom321x411 routeMove42x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x45 : Reach 32 [5,3,2,2,2] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[5,2]) (Route.start 18)
    routeAtom421x52 routeMove42x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[5,3,2,2,2]) H0
    routeAtom421x322 routeMove42x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x46 : Reach 32 [5,3,3,2,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[5,2]) (Route.start 18)
    routeAtom421x52 routeMove42x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[5,3,3,2,1]) H0
    routeAtom421x331 routeMove42x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x47 : Reach 32 [5,4,2,2,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[5,2]) (Route.start 18)
    routeAtom421x52 routeMove42x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[5,4,2,2,1]) H0
    routeAtom421x421 routeMove42x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x48 : Reach 32 [5,4,3,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[4,3]) (Route.start 18)
    routeAtom421x43 routeMove42x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[5,4,3,1,1]) H0
    routeAtom421x511 routeMove42x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x49 : Reach 32 [5,5,2,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[5,2]) (Route.start 18)
    routeAtom421x52 routeMove42x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[5,5,2,1,1]) H0
    routeAtom421x511 routeMove42x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x50 : Reach 32 [6,2,2,2,2] := by
  have H0 := Route.step (v:=[10,8,6,5,4,2,1]) (y:=[2,2,2,2]) (Route.start 18)
    routeAtom521x2222 routeMove42x0 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[6,2,2,2,2]) H0
    routeAtom321x6 routeMove42x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x51 : Reach 32 [6,3,2,2,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[6,1]) (Route.start 18)
    routeAtom421x61 routeMove42x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[6,3,2,2,1]) H0
    routeAtom421x322 routeMove42x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x52 : Reach 32 [6,3,3,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[6,1]) (Route.start 18)
    routeAtom421x61 routeMove42x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[6,3,3,1,1]) H0
    routeAtom421x331 routeMove42x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x53 : Reach 32 [6,4,2,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[6,1]) (Route.start 18)
    routeAtom421x61 routeMove42x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[6,4,2,1,1]) H0
    routeAtom421x421 routeMove42x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x54 : Reach 32 [6,5,1,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[6,1]) (Route.start 18)
    routeAtom421x61 routeMove42x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[6,5,1,1,1]) H0
    routeAtom421x511 routeMove42x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove42x21 : ([8,6,4,3,2,2,1,1]++[4,3]).Perm [10,8,6,4,2,2,1,1] ∨ ShortTurn ([8,6,4,3,2,2,1,1]++[4,3]) [10,8,6,4,2,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove42x22 : ([10,8,6,4,2,2,1,1]++[5,3]).Perm [10,8,6,5,4,3,2,2,1,1] ∨ ShortTurn ([10,8,6,4,2,2,1,1]++[5,3]) [10,8,6,5,4,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route42x55 : Reach 32 [4,3,3,3,2] := by
  have H0 := Route.step (v:=[10,8,6,4,2,2,1,1]) (y:=[4,3]) (Route.start 17)
    routeAtom43x43 routeMove42x21 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[4,3,3,3,2]) H0
    routeAtom53x332 routeMove42x22 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x56 : Reach 32 [4,4,3,2,2] := by
  have H0 := Route.step (v:=[10,8,6,5,2,2,1,1]) (y:=[4,4]) (Route.start 17)
    routeAtom44x44 routeMove42x8 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[4,4,3,2,2]) H0
    routeAtom43x322 routeMove42x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x57 : Reach 32 [5,4,3,3,1] := by
  have H0 := Route.step (v:=[10,8,6,5,2,2,1]) (y:=[5,3]) (Route.start 16)
    routeAtom431x53 routeMove42x10 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[5,4,3,3,1]) H0
    routeAtom431x431 routeMove42x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x58 : Reach 32 [5,5,4,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[5,4]) (Route.start 16)
    routeAtom531x54 routeMove42x12 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[5,5,4,1,1]) H0
    routeAtom421x511 routeMove42x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x59 : Reach 32 [6,3,3,3,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[6,3]) (Route.start 16)
    routeAtom531x63 routeMove42x12 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[6,3,3,3,1]) H0
    routeAtom421x331 routeMove42x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x60 : Reach 32 [7,3,3,3,2] := by
  have H0 := Route.step (v:=[10,8,6,5,2,1,1]) (y:=[7,2]) (Route.start 14)
    routeAtom432x72 routeMove42x13 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[7,3,3,3,2]) H0
    routeAtom432x333 routeMove42x14 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x61 : Reach 32 [7,4,3,2,2] := by
  have H0 := Route.step (v:=[10,8,6,5,2,1,1]) (y:=[7,2]) (Route.start 14)
    routeAtom432x72 routeMove42x13 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[7,4,3,2,2]) H0
    routeAtom432x432 routeMove42x14 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x62 : Reach 32 [7,4,4,2,1] := by
  have H0 := Route.step (v:=[10,8,6,5,2,1,1]) (y:=[7,2]) (Route.start 14)
    routeAtom432x72 routeMove42x13 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[7,4,4,2,1]) H0
    routeAtom432x441 routeMove42x14 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x63 : Reach 32 [7,5,2,2,2] := by
  have H0 := Route.step (v:=[10,8,6,5,2,1,1]) (y:=[7,2]) (Route.start 14)
    routeAtom432x72 routeMove42x13 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[7,5,2,2,2]) H0
    routeAtom432x522 routeMove42x14 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x64 : Reach 32 [7,5,3,2,1] := by
  have H0 := Route.step (v:=[10,8,6,5,2,1,1]) (y:=[7,2]) (Route.start 14)
    routeAtom432x72 routeMove42x13 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[7,5,3,2,1]) H0
    routeAtom432x531 routeMove42x14 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x65 : Reach 32 [7,5,4,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,2,1,1]) (y:=[5,4]) (Route.start 14)
    routeAtom432x54 routeMove42x13 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[7,5,4,1,1]) H0
    routeAtom432x711 routeMove42x14 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x66 : Reach 32 [7,6,2,2,1] := by
  have H0 := Route.step (v:=[10,8,6,5,2,1,1]) (y:=[7,2]) (Route.start 14)
    routeAtom432x72 routeMove42x13 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[7,6,2,2,1]) H0
    routeAtom432x621 routeMove42x14 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x67 : Reach 32 [7,6,3,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,2,1,1]) (y:=[6,3]) (Route.start 14)
    routeAtom432x63 routeMove42x13 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[7,6,3,1,1]) H0
    routeAtom432x711 routeMove42x14 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x68 : Reach 32 [7,7,2,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,2,1,1]) (y:=[7,2]) (Route.start 14)
    routeAtom432x72 routeMove42x13 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[7,7,2,1,1]) H0
    routeAtom432x711 routeMove42x14 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x69 : Reach 32 [8,3,3,3,1] := by
  have H0 := Route.step (v:=[10,8,6,5,2,1,1]) (y:=[8,1]) (Route.start 14)
    routeAtom432x81 routeMove42x13 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[8,3,3,3,1]) H0
    routeAtom432x333 routeMove42x14 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x70 : Reach 32 [8,4,3,2,1] := by
  have H0 := Route.step (v:=[10,8,6,5,2,1,1]) (y:=[8,1]) (Route.start 14)
    routeAtom432x81 routeMove42x13 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[8,4,3,2,1]) H0
    routeAtom432x432 routeMove42x14 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x71 : Reach 32 [8,4,4,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,2,1,1]) (y:=[8,1]) (Route.start 14)
    routeAtom432x81 routeMove42x13 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[8,4,4,1,1]) H0
    routeAtom432x441 routeMove42x14 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x72 : Reach 32 [8,5,2,2,1] := by
  have H0 := Route.step (v:=[10,8,6,5,2,1,1]) (y:=[8,1]) (Route.start 14)
    routeAtom432x81 routeMove42x13 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[8,5,2,2,1]) H0
    routeAtom432x522 routeMove42x14 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x73 : Reach 32 [8,5,3,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,2,1,1]) (y:=[8,1]) (Route.start 14)
    routeAtom432x81 routeMove42x13 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[8,5,3,1,1]) H0
    routeAtom432x531 routeMove42x14 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x74 : Reach 32 [8,6,2,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,2,1,1]) (y:=[8,1]) (Route.start 14)
    routeAtom432x81 routeMove42x13 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[8,6,2,1,1]) H0
    routeAtom432x621 routeMove42x14 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x75 : Reach 32 [8,7,1,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,2,1,1]) (y:=[8,1]) (Route.start 14)
    routeAtom432x81 routeMove42x13 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[8,7,1,1,1]) H0
    routeAtom432x711 routeMove42x14 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x76 : Reach 32 [2,2,2,2,2,2] := by
  have H0 := Route.step (v:=[10,8,6,5,4,3,1,1]) (y:=[2,2,2,2]) (Route.start 20)
    routeAtom62x2222 routeMove42x17 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[2,2,2,2,2,2]) H0
    routeAtom22x22 routeMove42x18 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x77 : Reach 32 [3,2,2,2,2,1] := by
  have H0 := Route.step (v:=[10,8,6,5,4,2,1,1]) (y:=[3,2,2]) (Route.start 20)
    routeAtom52x322 routeMove42x15 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[3,2,2,2,2,1]) H0
    routeAtom32x221 routeMove42x16 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x78 : Reach 32 [3,3,2,2,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1,1]) (y:=[3,3]) (Route.start 20)
    routeAtom42x33 routeMove42x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[3,3,2,2,1,1]) H0
    routeAtom42x2211 routeMove42x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x79 : Reach 32 [3,3,3,1,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1,1]) (y:=[3,3]) (Route.start 20)
    routeAtom42x33 routeMove42x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[3,3,3,1,1,1]) H0
    routeAtom42x3111 routeMove42x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x80 : Reach 32 [4,2,2,2,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,4,2,1,1]) (y:=[2,2,2,1]) (Route.start 20)
    routeAtom52x2221 routeMove42x15 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[4,2,2,2,1,1]) H0
    routeAtom32x41 routeMove42x16 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x81 : Reach 32 [4,3,2,1,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1,1]) (y:=[3,2,1]) (Route.start 20)
    routeAtom42x321 routeMove42x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[4,3,2,1,1,1]) H0
    routeAtom42x411 routeMove42x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x82 : Reach 32 [4,4,2,2,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[4,2,1]) (Route.start 18)
    routeAtom421x421 routeMove42x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[4,4,2,2,1,1]) H0
    routeAtom421x421 routeMove42x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x83 : Reach 32 [4,4,3,1,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[4,3]) (Route.start 18)
    routeAtom421x43 routeMove42x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[4,4,3,1,1,1]) H0
    routeAtom421x4111 routeMove42x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x84 : Reach 32 [5,2,2,2,2,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[5,2]) (Route.start 18)
    routeAtom421x52 routeMove42x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[5,2,2,2,2,1]) H0
    routeAtom421x2221 routeMove42x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x85 : Reach 32 [5,3,2,2,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[5,2]) (Route.start 18)
    routeAtom421x52 routeMove42x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[5,3,2,2,1,1]) H0
    routeAtom421x3211 routeMove42x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x86 : Reach 32 [5,3,3,1,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[5,1,1]) (Route.start 18)
    routeAtom421x511 routeMove42x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[5,3,3,1,1,1]) H0
    routeAtom421x331 routeMove42x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x87 : Reach 32 [5,4,2,1,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[5,2]) (Route.start 18)
    routeAtom421x52 routeMove42x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[5,4,2,1,1,1]) H0
    routeAtom421x4111 routeMove42x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x88 : Reach 32 [6,2,2,2,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[6,1]) (Route.start 18)
    routeAtom421x61 routeMove42x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[6,2,2,2,1,1]) H0
    routeAtom421x2221 routeMove42x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x89 : Reach 32 [6,3,2,1,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[6,1]) (Route.start 18)
    routeAtom421x61 routeMove42x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[6,3,2,1,1,1]) H0
    routeAtom421x3211 routeMove42x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x90 : Reach 32 [7,3,2,2,2,2] := by
  have H0 := Route.step (v:=[10,8,6,5,2,1,1]) (y:=[7,2]) (Route.start 14)
    routeAtom432x72 routeMove42x13 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[7,3,2,2,2,2]) H0
    routeAtom432x3222 routeMove42x14 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x91 : Reach 32 [7,3,3,2,2,1] := by
  have H0 := Route.step (v:=[10,8,6,5,2,1,1]) (y:=[7,2]) (Route.start 14)
    routeAtom432x72 routeMove42x13 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[7,3,3,2,2,1]) H0
    routeAtom432x3321 routeMove42x14 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x92 : Reach 32 [7,3,3,3,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,2,1,1]) (y:=[3,3,3]) (Route.start 14)
    routeAtom432x333 routeMove42x13 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[7,3,3,3,1,1]) H0
    routeAtom432x711 routeMove42x14 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x93 : Reach 32 [7,4,2,2,2,1] := by
  have H0 := Route.step (v:=[10,8,6,5,2,1,1]) (y:=[7,2]) (Route.start 14)
    routeAtom432x72 routeMove42x13 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[7,4,2,2,2,1]) H0
    routeAtom432x4221 routeMove42x14 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x94 : Reach 32 [7,4,3,2,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,2,1,1]) (y:=[7,2]) (Route.start 14)
    routeAtom432x72 routeMove42x13 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[7,4,3,2,1,1]) H0
    routeAtom432x4311 routeMove42x14 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x95 : Reach 32 [7,4,4,1,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,2,1,1]) (y:=[4,4,1]) (Route.start 14)
    routeAtom432x441 routeMove42x13 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[7,4,4,1,1,1]) H0
    routeAtom432x711 routeMove42x14 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x96 : Reach 32 [7,5,2,2,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,2,1,1]) (y:=[7,2]) (Route.start 14)
    routeAtom432x72 routeMove42x13 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[7,5,2,2,1,1]) H0
    routeAtom432x5211 routeMove42x14 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x97 : Reach 32 [7,5,3,1,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,2,1,1]) (y:=[5,3,1]) (Route.start 14)
    routeAtom432x531 routeMove42x13 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[7,5,3,1,1,1]) H0
    routeAtom432x711 routeMove42x14 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x98 : Reach 32 [7,6,2,1,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,2,1,1]) (y:=[7,2]) (Route.start 14)
    routeAtom432x72 routeMove42x13 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[7,6,2,1,1,1]) H0
    routeAtom432x6111 routeMove42x14 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x99 : Reach 32 [8,3,2,2,2,1] := by
  have H0 := Route.step (v:=[10,8,6,5,2,1,1]) (y:=[8,1]) (Route.start 14)
    routeAtom432x81 routeMove42x13 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[8,3,2,2,2,1]) H0
    routeAtom432x3222 routeMove42x14 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove42x23 : ([7,5,4,4,2,1,1]++[3,3,2]).Perm [10,8,6,4,2,1,1] ∨ ShortTurn ([7,5,4,4,2,1,1]++[3,3,2]) [10,8,6,4,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove42x24 : ([10,8,6,4,2,1,1]++[5,3]).Perm [10,8,6,5,4,3,2,1,1] ∨ ShortTurn ([10,8,6,4,2,1,1]++[5,3]) [10,8,6,5,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route42x100 : Reach 32 [8,3,3,2,1,1] := by
  have H0 := Route.step (v:=[10,8,6,4,2,1,1]) (y:=[8]) (Route.start 14)
    routeAtom332x8 routeMove42x23 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,1,1]) (y:=[8,3,3,2]) H0
    routeAtom53x332 routeMove42x24 (by decide +kernel)
  have H2 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[8,3,3,2,1,1]) H1
    routeAtom2x11 routeMove42x3 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route42x101 : Reach 32 [8,4,2,2,1,1] := by
  have H0 := Route.step (v:=[10,8,6,4,2,1,1]) (y:=[8]) (Route.start 14)
    routeAtom332x8 routeMove42x23 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,1,1]) (y:=[8,4,2,2]) H0
    routeAtom53x422 routeMove42x24 (by decide +kernel)
  have H2 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[8,4,2,2,1,1]) H1
    routeAtom2x11 routeMove42x3 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route42x102 : Reach 32 [8,4,3,1,1,1] := by
  have H0 := Route.step (v:=[10,8,6,4,2,1,1]) (y:=[8]) (Route.start 14)
    routeAtom332x8 routeMove42x23 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,1,1]) (y:=[8,4,3,1]) H0
    routeAtom53x431 routeMove42x24 (by decide +kernel)
  have H2 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[8,4,3,1,1,1]) H1
    routeAtom2x11 routeMove42x3 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route42x103 : Reach 32 [8,5,2,1,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,2,1,1]) (y:=[8,1]) (Route.start 14)
    routeAtom432x81 routeMove42x13 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[8,5,2,1,1,1]) H0
    routeAtom432x5211 routeMove42x14 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove42x25 : ([6,5,4,4,2,1]++[3,3,2,1]).Perm [10,8,6,4,2,1] ∨ ShortTurn ([6,5,4,4,2,1]++[3,3,2,1]) [10,8,6,4,2,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove42x26 : ([10,8,6,4,2,1]++[5,3]).Perm [10,8,6,5,4,3,2,1] ∨ ShortTurn ([10,8,6,4,2,1]++[5,3]) [10,8,6,5,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem routeMove42x27 : ([10,8,6,5,4,3,2,1]++[2,1]).Perm [10,8,6,5,4,3,2,2,1,1] ∨ ShortTurn ([10,8,6,5,4,3,2,1]++[2,1]) [10,8,6,5,4,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route42x104 : Reach 32 [7,4,3,3,2,1] := by
  have H0 := Route.step (v:=[10,8,6,4,2,1]) (y:=[7,2]) (Route.start 12)
    routeAtom3321x72 routeMove42x25 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,1]) (y:=[7,4,3,2,1]) H0
    routeAtom53x431 routeMove42x26 (by decide +kernel)
  have H2 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[7,4,3,3,2,1]) H1
    routeAtom21x3 routeMove42x27 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route42x105 : Reach 32 [2,2,2,2,2,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,4,2,1,1]) (y:=[2,2,2,1]) (Route.start 20)
    routeAtom52x2221 routeMove42x15 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[2,2,2,2,2,1,1]) H0
    routeAtom32x221 routeMove42x16 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x106 : Reach 32 [3,2,2,2,1,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1,1]) (y:=[3,2,1]) (Route.start 20)
    routeAtom42x321 routeMove42x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[3,2,2,2,1,1,1]) H0
    routeAtom42x2211 routeMove42x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x107 : Reach 32 [5,2,2,2,1,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,3,2,1]) (y:=[5,2]) (Route.start 18)
    routeAtom421x52 routeMove42x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[5,2,2,2,1,1,1]) H0
    routeAtom421x22111 routeMove42x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x108 : Reach 32 [7,2,2,2,2,2,1] := by
  have H0 := Route.step (v:=[10,8,6,5,2,1,1]) (y:=[7,2]) (Route.start 14)
    routeAtom432x72 routeMove42x13 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[7,2,2,2,2,2,1]) H0
    routeAtom432x22221 routeMove42x14 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x109 : Reach 32 [7,3,2,2,2,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,2,1,1]) (y:=[7,2]) (Route.start 14)
    routeAtom432x72 routeMove42x13 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[7,3,2,2,2,1,1]) H0
    routeAtom432x32211 routeMove42x14 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route42x110 : Reach 32 [7,3,3,2,1,1,1] := by
  have H0 := Route.step (v:=[10,8,6,4,2,1,1]) (y:=[7,1]) (Route.start 14)
    routeAtom332x71 routeMove42x23 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,1,1]) (y:=[7,3,3,2,1]) H0
    routeAtom53x332 routeMove42x24 (by decide +kernel)
  have H2 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[7,3,3,2,1,1,1]) H1
    routeAtom2x11 routeMove42x3 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route42x111 : Reach 32 [7,4,2,2,1,1,1] := by
  have H0 := Route.step (v:=[10,8,6,4,2,1,1]) (y:=[7,1]) (Route.start 14)
    routeAtom332x71 routeMove42x23 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,1,1]) (y:=[7,4,2,2,1]) H0
    routeAtom53x422 routeMove42x24 (by decide +kernel)
  have H2 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[7,4,2,2,1,1,1]) H1
    routeAtom2x11 routeMove42x3 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route42x112 : Reach 32 [8,2,2,2,2,1,1] := by
  have H0 := Route.step (v:=[10,8,6,4,2,1,1]) (y:=[8]) (Route.start 14)
    routeAtom332x8 routeMove42x23 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,1,1]) (y:=[8,2,2,2,2]) H0
    routeAtom53x2222 routeMove42x24 (by decide +kernel)
  have H2 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[8,2,2,2,2,1,1]) H1
    routeAtom2x11 routeMove42x3 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route42x113 : Reach 32 [8,3,2,2,1,1,1] := by
  have H0 := Route.step (v:=[10,8,6,4,2,1,1]) (y:=[8]) (Route.start 14)
    routeAtom332x8 routeMove42x23 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,1,1]) (y:=[8,3,2,2,1]) H0
    routeAtom53x3221 routeMove42x24 (by decide +kernel)
  have H2 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[8,3,2,2,1,1,1]) H1
    routeAtom2x11 routeMove42x3 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route42x114 : Reach 32 [7,2,2,2,2,1,1,1] := by
  have H0 := Route.step (v:=[10,8,6,4,2,1,1]) (y:=[7,1]) (Route.start 14)
    routeAtom332x71 routeMove42x23 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,6,5,4,3,2,1,1]) (y:=[7,2,2,2,2,1]) H0
    routeAtom53x2222 routeMove42x24 (by decide +kernel)
  have H2 := Route.step (v:=[10,8,6,5,4,3,2,2,1,1]) (y:=[7,2,2,2,2,1,1,1]) H1
    routeAtom2x11 routeMove42x3 (by decide +kernel)
  exact Route.reach H2 (by decide)

def routeTable42 : List (List ℕ) := [
  [6,4,4],
  [6,5,3],
  [1,1,1,1],
  [3,3,3,3],
  [4,4,3,3],
  [4,4,4,2],
  [5,3,3,3],
  [5,4,3,2],
  [5,4,4,1],
  [5,5,2,2],
  [5,5,3,1],
  [6,3,3,2],
  [6,4,2,2],
  [6,4,3,1],
  [6,5,2,1],
  [6,6,1,1],
  [4,4,4,3],
  [4,4,4,4],
  [5,4,4,3],
  [5,5,3,3],
  [5,5,4,2],
  [6,4,3,3],
  [6,5,4,1],
  [6,6,2,2],
  [6,6,3,1],
  [5,5,4,4],
  [6,6,3,3],
  [7,5,4,2],
  [7,6,3,2],
  [7,7,2,2],
  [8,5,4,1],
  [8,6,3,1],
  [8,7,2,1],
  [8,8,1,1],
  [3,3,2,2,2],
  [3,3,3,2,1],
  [4,2,2,2,2],
  [4,3,2,2,1],
  [4,3,3,1,1],
  [3,3,3,2,2],
  [4,3,3,2,2],
  [4,3,3,3,1],
  [4,4,2,2,2],
  [4,4,3,2,1],
  [4,4,4,1,1],
  [5,3,2,2,2],
  [5,3,3,2,1],
  [5,4,2,2,1],
  [5,4,3,1,1],
  [5,5,2,1,1],
  [6,2,2,2,2],
  [6,3,2,2,1],
  [6,3,3,1,1],
  [6,4,2,1,1],
  [6,5,1,1,1],
  [4,3,3,3,2],
  [4,4,3,2,2],
  [5,4,3,3,1],
  [5,5,4,1,1],
  [6,3,3,3,1],
  [7,3,3,3,2],
  [7,4,3,2,2],
  [7,4,4,2,1],
  [7,5,2,2,2],
  [7,5,3,2,1],
  [7,5,4,1,1],
  [7,6,2,2,1],
  [7,6,3,1,1],
  [7,7,2,1,1],
  [8,3,3,3,1],
  [8,4,3,2,1],
  [8,4,4,1,1],
  [8,5,2,2,1],
  [8,5,3,1,1],
  [8,6,2,1,1],
  [8,7,1,1,1],
  [2,2,2,2,2,2],
  [3,2,2,2,2,1],
  [3,3,2,2,1,1],
  [3,3,3,1,1,1],
  [4,2,2,2,1,1],
  [4,3,2,1,1,1],
  [4,4,2,2,1,1],
  [4,4,3,1,1,1],
  [5,2,2,2,2,1],
  [5,3,2,2,1,1],
  [5,3,3,1,1,1],
  [5,4,2,1,1,1],
  [6,2,2,2,1,1],
  [6,3,2,1,1,1],
  [7,3,2,2,2,2],
  [7,3,3,2,2,1],
  [7,3,3,3,1,1],
  [7,4,2,2,2,1],
  [7,4,3,2,1,1],
  [7,4,4,1,1,1],
  [7,5,2,2,1,1],
  [7,5,3,1,1,1],
  [7,6,2,1,1,1],
  [8,3,2,2,2,1],
  [8,3,3,2,1,1],
  [8,4,2,2,1,1],
  [8,4,3,1,1,1],
  [8,5,2,1,1,1],
  [7,4,3,3,2,1],
  [2,2,2,2,2,1,1],
  [3,2,2,2,1,1,1],
  [5,2,2,2,1,1,1],
  [7,2,2,2,2,2,1],
  [7,3,2,2,2,1,1],
  [7,3,3,2,1,1,1],
  [7,4,2,2,1,1,1],
  [8,2,2,2,2,1,1],
  [8,3,2,2,1,1,1],
  [7,2,2,2,2,1,1,1]]

theorem routeTable42_valid : ∀ w ∈ routeTable42, Reach 32 w := by
  simp only [routeTable42,List.forall_mem_cons]
  exact ⟨route42x0,
    route42x1,
    route42x2,
    route42x3,
    route42x4,
    route42x5,
    route42x6,
    route42x7,
    route42x8,
    route42x9,
    route42x10,
    route42x11,
    route42x12,
    route42x13,
    route42x14,
    route42x15,
    route42x16,
    route42x17,
    route42x18,
    route42x19,
    route42x20,
    route42x21,
    route42x22,
    route42x23,
    route42x24,
    route42x25,
    route42x26,
    route42x27,
    route42x28,
    route42x29,
    route42x30,
    route42x31,
    route42x32,
    route42x33,
    route42x34,
    route42x35,
    route42x36,
    route42x37,
    route42x38,
    route42x39,
    route42x40,
    route42x41,
    route42x42,
    route42x43,
    route42x44,
    route42x45,
    route42x46,
    route42x47,
    route42x48,
    route42x49,
    route42x50,
    route42x51,
    route42x52,
    route42x53,
    route42x54,
    route42x55,
    route42x56,
    route42x57,
    route42x58,
    route42x59,
    route42x60,
    route42x61,
    route42x62,
    route42x63,
    route42x64,
    route42x65,
    route42x66,
    route42x67,
    route42x68,
    route42x69,
    route42x70,
    route42x71,
    route42x72,
    route42x73,
    route42x74,
    route42x75,
    route42x76,
    route42x77,
    route42x78,
    route42x79,
    route42x80,
    route42x81,
    route42x82,
    route42x83,
    route42x84,
    route42x85,
    route42x86,
    route42x87,
    route42x88,
    route42x89,
    route42x90,
    route42x91,
    route42x92,
    route42x93,
    route42x94,
    route42x95,
    route42x96,
    route42x97,
    route42x98,
    route42x99,
    route42x100,
    route42x101,
    route42x102,
    route42x103,
    route42x104,
    route42x105,
    route42x106,
    route42x107,
    route42x108,
    route42x109,
    route42x110,
    route42x111,
    route42x112,
    route42x113,
    route42x114,by simp⟩

#print axioms routeTable42_valid
end
end KiwiLean.S0047.FiniteCore
