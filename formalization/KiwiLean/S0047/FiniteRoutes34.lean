import KiwiLean.S0047.FiniteRouteAtoms27
import KiwiLean.S0047.FiniteRouteAtoms30

/-! Column patterns restored from earlier source degrees at degree 34. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem routeMove34x0 : ([7,6,5,4,3,2,1]++[2,1]).Perm [9,7,5,4,3,2,1] ∨ ShortTurn ([7,6,5,4,3,2,1]++[2,1]) [9,7,5,4,3,2,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove34x1 : ([9,7,5,4,3,2,1]++[2,1]).Perm [9,7,5,4,3,2,2,1,1] ∨ ShortTurn ([9,7,5,4,3,2,1]++[2,1]) [9,7,5,4,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route34x0 : Reach 24 [3,3] := by
  have H0 := Route.step (v:=[9,7,5,4,3,2,1]) (y:=[3]) (Route.start 18)
    routeAtom21x3 routeMove34x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[3,3]) H0
    routeAtom21x3 routeMove34x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove34x2 : ([6,5,4,4,2,1]++[3,2,1]).Perm [9,7,5,4,2,1] ∨ ShortTurn ([6,5,4,4,2,1]++[3,2,1]) [9,7,5,4,2,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove34x3 : ([9,7,5,4,2,1]++[3,2,1]).Perm [9,7,5,4,3,2,2,1,1] ∨ ShortTurn ([9,7,5,4,2,1]++[3,2,1]) [9,7,5,4,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route34x1 : Reach 24 [6,6] := by
  have H0 := Route.step (v:=[9,7,5,4,2,1]) (y:=[6]) (Route.start 12)
    routeAtom321x6 routeMove34x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[6,6]) H0
    routeAtom321x6 routeMove34x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x2 : Reach 24 [3,2,1] := by
  have H0 := Route.step (v:=[9,7,5,4,3,2,1]) (y:=[3]) (Route.start 18)
    routeAtom21x3 routeMove34x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[3,2,1]) H0
    routeAtom21x21 routeMove34x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x3 : Reach 24 [6,4,2] := by
  have H0 := Route.step (v:=[9,7,5,4,2,1]) (y:=[6]) (Route.start 12)
    routeAtom321x6 routeMove34x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[6,4,2]) H0
    routeAtom321x42 routeMove34x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x4 : Reach 24 [6,5,1] := by
  have H0 := Route.step (v:=[9,7,5,4,2,1]) (y:=[6]) (Route.start 12)
    routeAtom321x6 routeMove34x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[6,5,1]) H0
    routeAtom321x51 routeMove34x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove34x4 : ([6,5,3,2,2,1]++[4,4,1]).Perm [9,7,5,4,2,1] ∨ ShortTurn ([6,5,3,2,2,1]++[4,4,1]) [9,7,5,4,2,1] :=
  Or.inr (by decide +kernel)

private theorem route34x5 : Reach 24 [6,5,4] := by
  have H0 := Route.step (v:=[9,7,5,4,2,1]) (y:=[5,4]) (Route.start 9)
    routeAtom441x54 routeMove34x4 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[6,5,4]) H0
    routeAtom321x6 routeMove34x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove34x5 : ([6,4,3,2,1,1]++[3,3,2]).Perm [9,7,5,2,1,1] ∨ ShortTurn ([6,4,3,2,1,1]++[3,3,2]) [9,7,5,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove34x6 : ([9,7,5,2,1,1]++[4,3,2]).Perm [9,7,5,4,3,2,2,1,1] ∨ ShortTurn ([9,7,5,2,1,1]++[4,3,2]) [9,7,5,4,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route34x6 : Reach 24 [8,5,4] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[8]) (Route.start 7)
    routeAtom332x8 routeMove34x5 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,5,4]) H0
    routeAtom432x54 routeMove34x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x7 : Reach 24 [8,6,3] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[8]) (Route.start 7)
    routeAtom332x8 routeMove34x5 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,6,3]) H0
    routeAtom432x63 routeMove34x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x8 : Reach 24 [8,7,2] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[8]) (Route.start 7)
    routeAtom332x8 routeMove34x5 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,7,2]) H0
    routeAtom432x72 routeMove34x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x9 : Reach 24 [8,8,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[8]) (Route.start 7)
    routeAtom332x8 routeMove34x5 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,8,1]) H0
    routeAtom432x81 routeMove34x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove34x7 : ([6,4,2,2,1,1]++[3,3,3]).Perm [9,7,5,2,1,1] ∨ ShortTurn ([6,4,2,2,1,1]++[3,3,3]) [9,7,5,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem route34x10 : Reach 24 [9,5,4] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[9]) (Route.start 6)
    routeAtom333x9 routeMove34x7 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[9,5,4]) H0
    routeAtom432x54 routeMove34x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x11 : Reach 24 [9,6,3] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[9]) (Route.start 6)
    routeAtom333x9 routeMove34x7 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[9,6,3]) H0
    routeAtom432x63 routeMove34x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x12 : Reach 24 [9,7,2] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[9]) (Route.start 6)
    routeAtom333x9 routeMove34x7 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[9,7,2]) H0
    routeAtom432x72 routeMove34x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x13 : Reach 24 [9,8,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[9]) (Route.start 6)
    routeAtom333x9 routeMove34x7 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[9,8,1]) H0
    routeAtom432x81 routeMove34x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove34x8 : ([8,6,5,4,3,2,1,1]++[2]).Perm [9,7,5,4,3,2,1,1] ∨ ShortTurn ([8,6,5,4,3,2,1,1]++[2]) [9,7,5,4,3,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove34x9 : ([9,7,5,4,3,2,1,1]++[2]).Perm [9,7,5,4,3,2,2,1,1] ∨ ShortTurn ([9,7,5,4,3,2,1,1]++[2]) [9,7,5,4,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route34x14 : Reach 24 [1,1,1,1] := by
  have H0 := Route.step (v:=[9,7,5,4,3,2,1,1]) (y:=[1,1]) (Route.start 20)
    routeAtom2x11 routeMove34x8 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[1,1,1,1]) H0
    routeAtom2x11 routeMove34x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x15 : Reach 24 [2,2,1,1] := by
  have H0 := Route.step (v:=[9,7,5,4,3,2,1]) (y:=[2,1]) (Route.start 18)
    routeAtom21x21 routeMove34x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[2,2,1,1]) H0
    routeAtom21x21 routeMove34x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x16 : Reach 24 [3,1,1,1] := by
  have H0 := Route.step (v:=[9,7,5,4,3,2,1]) (y:=[3]) (Route.start 18)
    routeAtom21x3 routeMove34x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[3,1,1,1]) H0
    routeAtom21x111 routeMove34x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove34x10 : ([7,6,4,4,2,2,1]++[3,1]).Perm [9,7,5,4,2,2,1] ∨ ShortTurn ([7,6,4,4,2,2,1]++[3,1]) [9,7,5,4,2,2,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove34x11 : ([9,7,5,4,2,2,1]++[3,1]).Perm [9,7,5,4,3,2,2,1,1] ∨ ShortTurn ([9,7,5,4,2,2,1]++[3,1]) [9,7,5,4,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route34x17 : Reach 24 [2,2,2,2] := by
  have H0 := Route.step (v:=[9,7,5,4,2,2,1]) (y:=[2,2]) (Route.start 16)
    routeAtom31x22 routeMove34x10 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[2,2,2,2]) H0
    routeAtom31x22 routeMove34x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove34x12 : ([7,5,4,4,2,1,1]++[3,2]).Perm [9,7,5,4,2,1,1] ∨ ShortTurn ([7,5,4,4,2,1,1]++[3,2]) [9,7,5,4,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove34x13 : ([9,7,5,4,2,1,1]++[3,2]).Perm [9,7,5,4,3,2,2,1,1] ∨ ShortTurn ([9,7,5,4,2,1,1]++[3,2]) [9,7,5,4,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route34x18 : Reach 24 [4,4,1,1] := by
  have H0 := Route.step (v:=[9,7,5,4,2,1,1]) (y:=[4,1]) (Route.start 14)
    routeAtom32x41 routeMove34x12 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[4,4,1,1]) H0
    routeAtom32x41 routeMove34x13 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove34x14 : ([7,5,4,3,2,1,1]++[5,2]).Perm [9,7,5,4,3,1,1] ∨ ShortTurn ([7,5,4,3,2,1,1]++[5,2]) [9,7,5,4,3,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove34x15 : ([9,7,5,4,3,1,1]++[2,2]).Perm [9,7,5,4,3,2,2,1,1] ∨ ShortTurn ([9,7,5,4,3,1,1]++[2,2]) [9,7,5,4,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route34x19 : Reach 24 [4,3,2,2] := by
  have H0 := Route.step (v:=[9,7,5,4,3,1,1]) (y:=[3,2,2]) (Route.start 13)
    routeAtom52x322 routeMove34x14 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[4,3,2,2]) H0
    routeAtom22x4 routeMove34x15 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x20 : Reach 24 [4,4,2,2] := by
  have H0 := Route.step (v:=[9,7,5,4,2,1]) (y:=[4,2]) (Route.start 12)
    routeAtom321x42 routeMove34x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[4,4,2,2]) H0
    routeAtom321x42 routeMove34x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x21 : Reach 24 [5,4,2,1] := by
  have H0 := Route.step (v:=[9,7,5,4,2,1]) (y:=[4,2]) (Route.start 12)
    routeAtom321x42 routeMove34x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[5,4,2,1]) H0
    routeAtom321x51 routeMove34x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x22 : Reach 24 [5,5,1,1] := by
  have H0 := Route.step (v:=[9,7,5,4,2,1]) (y:=[5,1]) (Route.start 12)
    routeAtom321x51 routeMove34x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[5,5,1,1]) H0
    routeAtom321x51 routeMove34x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x23 : Reach 24 [6,2,2,2] := by
  have H0 := Route.step (v:=[9,7,5,4,2,1]) (y:=[6]) (Route.start 12)
    routeAtom321x6 routeMove34x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[6,2,2,2]) H0
    routeAtom321x222 routeMove34x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x24 : Reach 24 [6,4,1,1] := by
  have H0 := Route.step (v:=[9,7,5,4,2,1]) (y:=[6]) (Route.start 12)
    routeAtom321x6 routeMove34x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[6,4,1,1]) H0
    routeAtom321x411 routeMove34x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove34x16 : ([7,5,3,2,2,1,1]++[4,4]).Perm [9,7,5,4,2,1,1] ∨ ShortTurn ([7,5,3,2,2,1,1]++[4,4]) [9,7,5,4,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem route34x25 : Reach 24 [4,4,3,2] := by
  have H0 := Route.step (v:=[9,7,5,4,2,1,1]) (y:=[4,4]) (Route.start 11)
    routeAtom44x44 routeMove34x16 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[4,4,3,2]) H0
    routeAtom32x32 routeMove34x13 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x26 : Reach 24 [4,4,4,1] := by
  have H0 := Route.step (v:=[9,7,5,4,2,1,1]) (y:=[4,4]) (Route.start 11)
    routeAtom44x44 routeMove34x16 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[4,4,4,1]) H0
    routeAtom32x41 routeMove34x13 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove34x17 : ([6,5,3,2,2,1]++[4,3,1]).Perm [9,7,5,3,2,1] ∨ ShortTurn ([6,5,3,2,2,1]++[4,3,1]) [9,7,5,3,2,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove34x18 : ([9,7,5,3,2,1]++[4,2,1]).Perm [9,7,5,4,3,2,2,1,1] ∨ ShortTurn ([9,7,5,3,2,1]++[4,2,1]) [9,7,5,4,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route34x27 : Reach 24 [4,4,4,3] := by
  have H0 := Route.step (v:=[9,7,5,3,2,1]) (y:=[4,4]) (Route.start 9)
    routeAtom431x44 routeMove34x17 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[4,4,4,3]) H0
    routeAtom421x43 routeMove34x18 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x28 : Reach 24 [5,4,4,2] := by
  have H0 := Route.step (v:=[9,7,5,3,2,1]) (y:=[4,4]) (Route.start 9)
    routeAtom431x44 routeMove34x17 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[5,4,4,2]) H0
    routeAtom421x52 routeMove34x18 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x29 : Reach 24 [5,5,3,2] := by
  have H0 := Route.step (v:=[9,7,5,3,2,1]) (y:=[5,3]) (Route.start 9)
    routeAtom431x53 routeMove34x17 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[5,5,3,2]) H0
    routeAtom421x52 routeMove34x18 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x30 : Reach 24 [5,5,4,1] := by
  have H0 := Route.step (v:=[9,7,5,4,2,1]) (y:=[5,4]) (Route.start 9)
    routeAtom441x54 routeMove34x4 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[5,5,4,1]) H0
    routeAtom321x51 routeMove34x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x31 : Reach 24 [6,4,4,1] := by
  have H0 := Route.step (v:=[9,7,5,3,2,1]) (y:=[4,4]) (Route.start 9)
    routeAtom431x44 routeMove34x17 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[6,4,4,1]) H0
    routeAtom421x61 routeMove34x18 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x32 : Reach 24 [6,5,2,2] := by
  have H0 := Route.step (v:=[9,7,5,3,2,1]) (y:=[6,2]) (Route.start 9)
    routeAtom431x62 routeMove34x17 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[6,5,2,2]) H0
    routeAtom421x52 routeMove34x18 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove34x19 : ([6,4,3,2,1,1]++[4,3,2]).Perm [9,7,5,3,1,1] ∨ ShortTurn ([6,4,3,2,1,1]++[4,3,2]) [9,7,5,3,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove34x20 : ([9,7,5,3,1,1]++[4,2,2]).Perm [9,7,5,4,3,2,2,1,1] ∨ ShortTurn ([9,7,5,3,1,1]++[4,2,2]) [9,7,5,4,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route34x33 : Reach 24 [5,4,4,4] := by
  have H0 := Route.step (v:=[9,7,5,3,1,1]) (y:=[5,4]) (Route.start 7)
    routeAtom432x54 routeMove34x19 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[5,4,4,4]) H0
    routeAtom422x44 routeMove34x20 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x34 : Reach 24 [5,5,4,3] := by
  have H0 := Route.step (v:=[9,7,5,3,1,1]) (y:=[5,4]) (Route.start 7)
    routeAtom432x54 routeMove34x19 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[5,5,4,3]) H0
    routeAtom422x53 routeMove34x20 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x35 : Reach 24 [6,4,4,3] := by
  have H0 := Route.step (v:=[9,7,5,3,1,1]) (y:=[6,3]) (Route.start 7)
    routeAtom432x63 routeMove34x19 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[6,4,4,3]) H0
    routeAtom422x44 routeMove34x20 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x36 : Reach 24 [7,4,4,2] := by
  have H0 := Route.step (v:=[9,7,5,3,1,1]) (y:=[7,2]) (Route.start 7)
    routeAtom432x72 routeMove34x19 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[7,4,4,2]) H0
    routeAtom422x44 routeMove34x20 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x37 : Reach 24 [7,5,3,2] := by
  have H0 := Route.step (v:=[9,7,5,3,1,1]) (y:=[7,2]) (Route.start 7)
    routeAtom432x72 routeMove34x19 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[7,5,3,2]) H0
    routeAtom422x53 routeMove34x20 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x38 : Reach 24 [7,5,4,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[7,1]) (Route.start 7)
    routeAtom332x71 routeMove34x5 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[7,5,4,1]) H0
    routeAtom432x54 routeMove34x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x39 : Reach 24 [7,6,2,2] := by
  have H0 := Route.step (v:=[9,7,5,3,1,1]) (y:=[7,2]) (Route.start 7)
    routeAtom432x72 routeMove34x19 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[7,6,2,2]) H0
    routeAtom422x62 routeMove34x20 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x40 : Reach 24 [7,6,3,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[7,1]) (Route.start 7)
    routeAtom332x71 routeMove34x5 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[7,6,3,1]) H0
    routeAtom432x63 routeMove34x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x41 : Reach 24 [7,7,2,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[7,1]) (Route.start 7)
    routeAtom332x71 routeMove34x5 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[7,7,2,1]) H0
    routeAtom432x72 routeMove34x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x42 : Reach 24 [8,4,3,2] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[8]) (Route.start 7)
    routeAtom332x8 routeMove34x5 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,4,3,2]) H0
    routeAtom432x432 routeMove34x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x43 : Reach 24 [8,4,4,1] := by
  have H0 := Route.step (v:=[9,7,5,3,1,1]) (y:=[8,1]) (Route.start 7)
    routeAtom432x81 routeMove34x19 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,4,4,1]) H0
    routeAtom422x44 routeMove34x20 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x44 : Reach 24 [8,5,2,2] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[8]) (Route.start 7)
    routeAtom332x8 routeMove34x5 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,5,2,2]) H0
    routeAtom432x522 routeMove34x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x45 : Reach 24 [8,5,3,1] := by
  have H0 := Route.step (v:=[9,7,5,3,1,1]) (y:=[8,1]) (Route.start 7)
    routeAtom432x81 routeMove34x19 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,5,3,1]) H0
    routeAtom422x53 routeMove34x20 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x46 : Reach 24 [8,6,2,1] := by
  have H0 := Route.step (v:=[9,7,5,3,1,1]) (y:=[8,1]) (Route.start 7)
    routeAtom432x81 routeMove34x19 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,6,2,1]) H0
    routeAtom422x62 routeMove34x20 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x47 : Reach 24 [8,7,1,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[8]) (Route.start 7)
    routeAtom332x8 routeMove34x5 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,7,1,1]) H0
    routeAtom432x711 routeMove34x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove34x21 : ([6,4,2,2,1,1]++[4,3,2]).Perm [9,7,4,3,1,1] ∨ ShortTurn ([6,4,2,2,1,1]++[4,3,2]) [9,7,4,3,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove34x22 : ([9,7,4,3,1,1]++[5,2,2]).Perm [9,7,5,4,3,2,2,1,1] ∨ ShortTurn ([9,7,4,3,1,1]++[5,2,2]) [9,7,5,4,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route34x48 : Reach 24 [5,5,4,4] := by
  have H0 := Route.step (v:=[9,7,4,3,1,1]) (y:=[5,4]) (Route.start 6)
    routeAtom432x54 routeMove34x21 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[5,5,4,4]) H0
    routeAtom522x54 routeMove34x22 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x49 : Reach 24 [7,5,4,2] := by
  have H0 := Route.step (v:=[9,7,4,3,1,1]) (y:=[7,2]) (Route.start 6)
    routeAtom432x72 routeMove34x21 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[7,5,4,2]) H0
    routeAtom522x54 routeMove34x22 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x50 : Reach 24 [7,6,3,2] := by
  have H0 := Route.step (v:=[9,7,4,3,1,1]) (y:=[7,2]) (Route.start 6)
    routeAtom432x72 routeMove34x21 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[7,6,3,2]) H0
    routeAtom522x63 routeMove34x22 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x51 : Reach 24 [7,7,2,2] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[7,2]) (Route.start 6)
    routeAtom333x72 routeMove34x7 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[7,7,2,2]) H0
    routeAtom432x72 routeMove34x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x52 : Reach 24 [9,4,3,2] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[9]) (Route.start 6)
    routeAtom333x9 routeMove34x7 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[9,4,3,2]) H0
    routeAtom432x432 routeMove34x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x53 : Reach 24 [9,4,4,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[9]) (Route.start 6)
    routeAtom333x9 routeMove34x7 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[9,4,4,1]) H0
    routeAtom432x441 routeMove34x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x54 : Reach 24 [9,5,2,2] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[9]) (Route.start 6)
    routeAtom333x9 routeMove34x7 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[9,5,2,2]) H0
    routeAtom432x522 routeMove34x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x55 : Reach 24 [9,5,3,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[9]) (Route.start 6)
    routeAtom333x9 routeMove34x7 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[9,5,3,1]) H0
    routeAtom432x531 routeMove34x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x56 : Reach 24 [9,6,2,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[9]) (Route.start 6)
    routeAtom333x9 routeMove34x7 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[9,6,2,1]) H0
    routeAtom432x621 routeMove34x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x57 : Reach 24 [9,7,1,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[9]) (Route.start 6)
    routeAtom333x9 routeMove34x7 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[9,7,1,1]) H0
    routeAtom432x711 routeMove34x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x58 : Reach 24 [4,2,2,2,1] := by
  have H0 := Route.step (v:=[9,7,5,4,3,1,1]) (y:=[2,2,2,1]) (Route.start 13)
    routeAtom52x2221 routeMove34x14 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[4,2,2,2,1]) H0
    routeAtom22x4 routeMove34x15 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x59 : Reach 24 [5,2,2,2,1] := by
  have H0 := Route.step (v:=[9,7,5,4,2,1]) (y:=[5,1]) (Route.start 12)
    routeAtom321x51 routeMove34x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[5,2,2,2,1]) H0
    routeAtom321x222 routeMove34x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x60 : Reach 24 [5,4,1,1,1] := by
  have H0 := Route.step (v:=[9,7,5,4,2,1]) (y:=[5,1]) (Route.start 12)
    routeAtom321x51 routeMove34x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[5,4,1,1,1]) H0
    routeAtom321x411 routeMove34x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x61 : Reach 24 [5,4,2,2,2] := by
  have H0 := Route.step (v:=[9,7,5,3,2,1]) (y:=[4,2,2]) (Route.start 9)
    routeAtom431x422 routeMove34x17 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[5,4,2,2,2]) H0
    routeAtom421x52 routeMove34x18 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x62 : Reach 24 [5,5,2,2,1] := by
  have H0 := Route.step (v:=[9,7,5,3,2,1]) (y:=[5,2,1]) (Route.start 9)
    routeAtom431x521 routeMove34x17 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[5,5,2,2,1]) H0
    routeAtom421x52 routeMove34x18 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x63 : Reach 24 [5,4,4,3,1] := by
  have H0 := Route.step (v:=[9,7,5,3,1,1]) (y:=[5,4]) (Route.start 7)
    routeAtom432x54 routeMove34x19 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[5,4,4,3,1]) H0
    routeAtom422x431 routeMove34x20 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x64 : Reach 24 [7,4,2,2,2] := by
  have H0 := Route.step (v:=[9,7,5,3,1,1]) (y:=[7,2]) (Route.start 7)
    routeAtom432x72 routeMove34x19 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[7,4,2,2,2]) H0
    routeAtom422x422 routeMove34x20 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x65 : Reach 24 [7,5,2,2,1] := by
  have H0 := Route.step (v:=[9,7,5,3,1,1]) (y:=[7,2]) (Route.start 7)
    routeAtom432x72 routeMove34x19 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[7,5,2,2,1]) H0
    routeAtom422x521 routeMove34x20 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x66 : Reach 24 [7,5,3,1,1] := by
  have H0 := Route.step (v:=[9,7,5,3,1,1]) (y:=[7,1,1]) (Route.start 7)
    routeAtom432x711 routeMove34x19 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[7,5,3,1,1]) H0
    routeAtom422x53 routeMove34x20 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x67 : Reach 24 [7,6,2,1,1] := by
  have H0 := Route.step (v:=[9,7,5,3,1,1]) (y:=[7,2]) (Route.start 7)
    routeAtom432x72 routeMove34x19 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[7,6,2,1,1]) H0
    routeAtom422x611 routeMove34x20 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x68 : Reach 24 [7,7,1,1,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[7,1]) (Route.start 7)
    routeAtom332x71 routeMove34x5 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[7,7,1,1,1]) H0
    routeAtom432x711 routeMove34x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x69 : Reach 24 [8,3,2,2,2] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[8]) (Route.start 7)
    routeAtom332x8 routeMove34x5 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,3,2,2,2]) H0
    routeAtom432x3222 routeMove34x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x70 : Reach 24 [8,4,2,2,1] := by
  have H0 := Route.step (v:=[9,7,5,3,1,1]) (y:=[8,1]) (Route.start 7)
    routeAtom432x81 routeMove34x19 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,4,2,2,1]) H0
    routeAtom422x422 routeMove34x20 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove34x23 : ([9,7,5,2,1,1]++[4,3]).Perm [9,7,5,4,3,2,1,1] ∨ ShortTurn ([9,7,5,2,1,1]++[4,3]) [9,7,5,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route34x71 : Reach 24 [8,4,3,1,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[8]) (Route.start 7)
    routeAtom332x8 routeMove34x5 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,1,1]) (y:=[8,4,3]) H0
    routeAtom43x43 routeMove34x23 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,4,3,1,1]) H1
    routeAtom2x11 routeMove34x9 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route34x72 : Reach 24 [8,5,2,1,1] := by
  have H0 := Route.step (v:=[9,7,5,3,1,1]) (y:=[8,1]) (Route.start 7)
    routeAtom432x81 routeMove34x19 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,5,2,1,1]) H0
    routeAtom422x521 routeMove34x20 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x73 : Reach 24 [8,6,1,1,1] := by
  have H0 := Route.step (v:=[9,7,5,3,1,1]) (y:=[8,1]) (Route.start 7)
    routeAtom432x81 routeMove34x19 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,6,1,1,1]) H0
    routeAtom422x611 routeMove34x20 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x74 : Reach 24 [5,5,4,2,2] := by
  have H0 := Route.step (v:=[9,7,4,3,1,1]) (y:=[5,4]) (Route.start 6)
    routeAtom432x54 routeMove34x21 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[5,5,4,2,2]) H0
    routeAtom522x522 routeMove34x22 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x75 : Reach 24 [7,5,2,2,2] := by
  have H0 := Route.step (v:=[9,7,4,3,1,1]) (y:=[7,2]) (Route.start 6)
    routeAtom432x72 routeMove34x21 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[7,5,2,2,2]) H0
    routeAtom522x522 routeMove34x22 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x76 : Reach 24 [9,3,2,2,2] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[9]) (Route.start 6)
    routeAtom333x9 routeMove34x7 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[9,3,2,2,2]) H0
    routeAtom432x3222 routeMove34x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x77 : Reach 24 [9,4,2,2,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[9]) (Route.start 6)
    routeAtom333x9 routeMove34x7 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[9,4,2,2,1]) H0
    routeAtom432x4221 routeMove34x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x78 : Reach 24 [9,4,3,1,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[9]) (Route.start 6)
    routeAtom333x9 routeMove34x7 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[9,4,3,1,1]) H0
    routeAtom432x4311 routeMove34x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x79 : Reach 24 [9,5,2,1,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[9]) (Route.start 6)
    routeAtom333x9 routeMove34x7 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[9,5,2,1,1]) H0
    routeAtom432x5211 routeMove34x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x80 : Reach 24 [9,6,1,1,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[9]) (Route.start 6)
    routeAtom333x9 routeMove34x7 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[9,6,1,1,1]) H0
    routeAtom432x6111 routeMove34x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x81 : Reach 24 [7,5,2,1,1,1] := by
  have H0 := Route.step (v:=[9,7,5,3,1,1]) (y:=[7,2]) (Route.start 7)
    routeAtom432x72 routeMove34x19 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[7,5,2,1,1,1]) H0
    routeAtom422x5111 routeMove34x20 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route34x82 : Reach 24 [8,4,2,1,1,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[8]) (Route.start 7)
    routeAtom332x8 routeMove34x5 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,1,1]) (y:=[8,4,2,1]) H0
    routeAtom43x421 routeMove34x23 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[8,4,2,1,1,1]) H1
    routeAtom2x11 routeMove34x9 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route34x83 : Reach 24 [9,4,2,1,1,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[9]) (Route.start 6)
    routeAtom333x9 routeMove34x7 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,3,2,2,1,1]) (y:=[9,4,2,1,1,1]) H0
    routeAtom432x42111 routeMove34x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

def routeTable34 : List (List ℕ) := [
  [3,3],
  [6,6],
  [3,2,1],
  [6,4,2],
  [6,5,1],
  [6,5,4],
  [8,5,4],
  [8,6,3],
  [8,7,2],
  [8,8,1],
  [9,5,4],
  [9,6,3],
  [9,7,2],
  [9,8,1],
  [1,1,1,1],
  [2,2,1,1],
  [3,1,1,1],
  [2,2,2,2],
  [4,4,1,1],
  [4,3,2,2],
  [4,4,2,2],
  [5,4,2,1],
  [5,5,1,1],
  [6,2,2,2],
  [6,4,1,1],
  [4,4,3,2],
  [4,4,4,1],
  [4,4,4,3],
  [5,4,4,2],
  [5,5,3,2],
  [5,5,4,1],
  [6,4,4,1],
  [6,5,2,2],
  [5,4,4,4],
  [5,5,4,3],
  [6,4,4,3],
  [7,4,4,2],
  [7,5,3,2],
  [7,5,4,1],
  [7,6,2,2],
  [7,6,3,1],
  [7,7,2,1],
  [8,4,3,2],
  [8,4,4,1],
  [8,5,2,2],
  [8,5,3,1],
  [8,6,2,1],
  [8,7,1,1],
  [5,5,4,4],
  [7,5,4,2],
  [7,6,3,2],
  [7,7,2,2],
  [9,4,3,2],
  [9,4,4,1],
  [9,5,2,2],
  [9,5,3,1],
  [9,6,2,1],
  [9,7,1,1],
  [4,2,2,2,1],
  [5,2,2,2,1],
  [5,4,1,1,1],
  [5,4,2,2,2],
  [5,5,2,2,1],
  [5,4,4,3,1],
  [7,4,2,2,2],
  [7,5,2,2,1],
  [7,5,3,1,1],
  [7,6,2,1,1],
  [7,7,1,1,1],
  [8,3,2,2,2],
  [8,4,2,2,1],
  [8,4,3,1,1],
  [8,5,2,1,1],
  [8,6,1,1,1],
  [5,5,4,2,2],
  [7,5,2,2,2],
  [9,3,2,2,2],
  [9,4,2,2,1],
  [9,4,3,1,1],
  [9,5,2,1,1],
  [9,6,1,1,1],
  [7,5,2,1,1,1],
  [8,4,2,1,1,1],
  [9,4,2,1,1,1]]

theorem routeTable34_valid : ∀ w ∈ routeTable34, Reach 24 w := by
  simp only [routeTable34,List.forall_mem_cons]
  exact ⟨route34x0,
    route34x1,
    route34x2,
    route34x3,
    route34x4,
    route34x5,
    route34x6,
    route34x7,
    route34x8,
    route34x9,
    route34x10,
    route34x11,
    route34x12,
    route34x13,
    route34x14,
    route34x15,
    route34x16,
    route34x17,
    route34x18,
    route34x19,
    route34x20,
    route34x21,
    route34x22,
    route34x23,
    route34x24,
    route34x25,
    route34x26,
    route34x27,
    route34x28,
    route34x29,
    route34x30,
    route34x31,
    route34x32,
    route34x33,
    route34x34,
    route34x35,
    route34x36,
    route34x37,
    route34x38,
    route34x39,
    route34x40,
    route34x41,
    route34x42,
    route34x43,
    route34x44,
    route34x45,
    route34x46,
    route34x47,
    route34x48,
    route34x49,
    route34x50,
    route34x51,
    route34x52,
    route34x53,
    route34x54,
    route34x55,
    route34x56,
    route34x57,
    route34x58,
    route34x59,
    route34x60,
    route34x61,
    route34x62,
    route34x63,
    route34x64,
    route34x65,
    route34x66,
    route34x67,
    route34x68,
    route34x69,
    route34x70,
    route34x71,
    route34x72,
    route34x73,
    route34x74,
    route34x75,
    route34x76,
    route34x77,
    route34x78,
    route34x79,
    route34x80,
    route34x81,
    route34x82,
    route34x83,by simp⟩

#print axioms routeTable34_valid
end
end KiwiLean.S0047.FiniteCore
