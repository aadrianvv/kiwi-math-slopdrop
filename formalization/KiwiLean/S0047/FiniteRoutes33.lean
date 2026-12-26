import KiwiLean.S0047.FiniteRouteAtoms27
import KiwiLean.S0047.FiniteRouteAtoms30

/-! Column patterns restored from earlier source degrees at degree 33. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem routeMove33x0 : ([6,4,3,2,1,1]++[3,3,2]).Perm [9,7,5,2,1,1] ∨ ShortTurn ([6,4,3,2,1,1]++[3,3,2]) [9,7,5,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove33x1 : ([9,7,5,2,1,1]++[3,3,2]).Perm [9,7,5,3,3,2,2,1,1] ∨ ShortTurn ([9,7,5,2,1,1]++[3,3,2]) [9,7,5,3,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route33x0 : Reach 23 [8,8] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[8]) (Route.start 7)
    routeAtom332x8 routeMove33x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[8,8]) H0
    routeAtom332x8 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove33x2 : ([6,4,2,2,1,1]++[3,3,3]).Perm [9,7,5,2,1,1] ∨ ShortTurn ([6,4,2,2,1,1]++[3,3,3]) [9,7,5,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem route33x1 : Reach 23 [9,8] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[9]) (Route.start 6)
    routeAtom333x9 routeMove33x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[9,8]) H0
    routeAtom332x8 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove33x3 : ([6,5,3,2,2,1]++[4,3,1]).Perm [9,7,5,3,2,1] ∨ ShortTurn ([6,5,3,2,2,1]++[4,3,1]) [9,7,5,3,2,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove33x4 : ([9,7,5,3,2,1]++[3,2,1]).Perm [9,7,5,3,3,2,2,1,1] ∨ ShortTurn ([9,7,5,3,2,1]++[3,2,1]) [9,7,5,3,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route33x2 : Reach 23 [6,4,4] := by
  have H0 := Route.step (v:=[9,7,5,3,2,1]) (y:=[4,4]) (Route.start 9)
    routeAtom431x44 routeMove33x3 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[6,4,4]) H0
    routeAtom321x6 routeMove33x4 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x3 : Reach 23 [6,5,3] := by
  have H0 := Route.step (v:=[9,7,5,3,2,1]) (y:=[5,3]) (Route.start 9)
    routeAtom431x53 routeMove33x3 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[6,5,3]) H0
    routeAtom321x6 routeMove33x4 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x4 : Reach 23 [6,6,2] := by
  have H0 := Route.step (v:=[9,7,5,3,2,1]) (y:=[6,2]) (Route.start 9)
    routeAtom431x62 routeMove33x3 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[6,6,2]) H0
    routeAtom321x6 routeMove33x4 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x5 : Reach 23 [8,4,4] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[8]) (Route.start 7)
    routeAtom332x8 routeMove33x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[8,4,4]) H0
    routeAtom332x44 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x6 : Reach 23 [8,5,3] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[8]) (Route.start 7)
    routeAtom332x8 routeMove33x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[8,5,3]) H0
    routeAtom332x53 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x7 : Reach 23 [8,6,2] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[8]) (Route.start 7)
    routeAtom332x8 routeMove33x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[8,6,2]) H0
    routeAtom332x62 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x8 : Reach 23 [8,7,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[8]) (Route.start 7)
    routeAtom332x8 routeMove33x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[8,7,1]) H0
    routeAtom332x71 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x9 : Reach 23 [8,6,3] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[6,3]) (Route.start 6)
    routeAtom333x63 routeMove33x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[8,6,3]) H0
    routeAtom332x8 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x10 : Reach 23 [8,7,2] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[7,2]) (Route.start 6)
    routeAtom333x72 routeMove33x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[8,7,2]) H0
    routeAtom332x8 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x11 : Reach 23 [9,4,4] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[9]) (Route.start 6)
    routeAtom333x9 routeMove33x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[9,4,4]) H0
    routeAtom332x44 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x12 : Reach 23 [9,5,3] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[9]) (Route.start 6)
    routeAtom333x9 routeMove33x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[9,5,3]) H0
    routeAtom332x53 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x13 : Reach 23 [9,6,2] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[9]) (Route.start 6)
    routeAtom333x9 routeMove33x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[9,6,2]) H0
    routeAtom332x62 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x14 : Reach 23 [9,7,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[9]) (Route.start 6)
    routeAtom333x9 routeMove33x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[9,7,1]) H0
    routeAtom332x71 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove33x5 : ([8,6,5,3,3,2,1,1]++[2]).Perm [9,7,5,3,3,2,1,1] ∨ ShortTurn ([8,6,5,3,3,2,1,1]++[2]) [9,7,5,3,3,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove33x6 : ([9,7,5,3,3,2,1,1]++[2]).Perm [9,7,5,3,3,2,2,1,1] ∨ ShortTurn ([9,7,5,3,3,2,1,1]++[2]) [9,7,5,3,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route33x15 : Reach 23 [1,1,1,1] := by
  have H0 := Route.step (v:=[9,7,5,3,3,2,1,1]) (y:=[1,1]) (Route.start 19)
    routeAtom2x11 routeMove33x5 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[1,1,1,1]) H0
    routeAtom2x11 routeMove33x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove33x7 : ([7,5,4,3,2,1,1]++[3,2]).Perm [9,7,5,3,2,1,1] ∨ ShortTurn ([7,5,4,3,2,1,1]++[3,2]) [9,7,5,3,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove33x8 : ([9,7,5,3,2,1,1]++[3,2]).Perm [9,7,5,3,3,2,2,1,1] ∨ ShortTurn ([9,7,5,3,2,1,1]++[3,2]) [9,7,5,3,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route33x16 : Reach 23 [3,3,2,2] := by
  have H0 := Route.step (v:=[9,7,5,3,2,1,1]) (y:=[3,2]) (Route.start 13)
    routeAtom32x32 routeMove33x7 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[3,3,2,2]) H0
    routeAtom32x32 routeMove33x8 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x17 : Reach 23 [4,3,2,1] := by
  have H0 := Route.step (v:=[9,7,5,3,2,1,1]) (y:=[3,2]) (Route.start 13)
    routeAtom32x32 routeMove33x7 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[4,3,2,1]) H0
    routeAtom32x41 routeMove33x8 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x18 : Reach 23 [4,4,1,1] := by
  have H0 := Route.step (v:=[9,7,5,3,2,1,1]) (y:=[4,1]) (Route.start 13)
    routeAtom32x41 routeMove33x7 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[4,4,1,1]) H0
    routeAtom32x41 routeMove33x8 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove33x9 : ([7,5,3,2,2,1,1]++[3,3]).Perm [9,7,5,2,2,1,1] ∨ ShortTurn ([7,5,3,2,2,1,1]++[3,3]) [9,7,5,2,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove33x10 : ([9,7,5,2,2,1,1]++[3,3]).Perm [9,7,5,3,3,2,2,1,1] ∨ ShortTurn ([9,7,5,2,2,1,1]++[3,3]) [9,7,5,3,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route33x19 : Reach 23 [3,3,3,3] := by
  have H0 := Route.step (v:=[9,7,5,2,2,1,1]) (y:=[3,3]) (Route.start 11)
    routeAtom33x33 routeMove33x9 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[3,3,3,3]) H0
    routeAtom33x33 routeMove33x10 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove33x11 : ([7,5,3,2,2,1,1]++[4,3]).Perm [9,7,5,3,2,1,1] ∨ ShortTurn ([7,5,3,2,2,1,1]++[4,3]) [9,7,5,3,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem route33x20 : Reach 23 [4,3,3,2] := by
  have H0 := Route.step (v:=[9,7,5,3,2,1,1]) (y:=[4,3]) (Route.start 11)
    routeAtom43x43 routeMove33x11 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[4,3,3,2]) H0
    routeAtom32x32 routeMove33x8 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove33x12 : ([7,5,3,2,2,1,1]++[5,3]).Perm [9,7,5,3,3,1,1] ∨ ShortTurn ([7,5,3,2,2,1,1]++[5,3]) [9,7,5,3,3,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove33x13 : ([9,7,5,3,3,1,1]++[2,2]).Perm [9,7,5,3,3,2,2,1,1] ∨ ShortTurn ([9,7,5,3,3,1,1]++[2,2]) [9,7,5,3,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route33x21 : Reach 23 [4,4,2,2] := by
  have H0 := Route.step (v:=[9,7,5,3,3,1,1]) (y:=[4,2,2]) (Route.start 11)
    routeAtom53x422 routeMove33x12 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[4,4,2,2]) H0
    routeAtom22x4 routeMove33x13 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x22 : Reach 23 [4,4,3,1] := by
  have H0 := Route.step (v:=[9,7,5,3,2,1,1]) (y:=[4,3]) (Route.start 11)
    routeAtom43x43 routeMove33x11 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[4,4,3,1]) H0
    routeAtom32x41 routeMove33x8 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove33x14 : ([6,5,3,2,2,1]++[3,3,1]).Perm [9,7,5,2,2,1] ∨ ShortTurn ([6,5,3,2,2,1]++[3,3,1]) [9,7,5,2,2,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove33x15 : ([9,7,5,2,2,1]++[3,3,1]).Perm [9,7,5,3,3,2,2,1,1] ∨ ShortTurn ([9,7,5,2,2,1]++[3,3,1]) [9,7,5,3,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route33x23 : Reach 23 [4,4,3,3] := by
  have H0 := Route.step (v:=[9,7,5,2,2,1]) (y:=[4,3]) (Route.start 9)
    routeAtom331x43 routeMove33x14 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[4,4,3,3]) H0
    routeAtom331x43 routeMove33x15 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x24 : Reach 23 [4,4,4,2] := by
  have H0 := Route.step (v:=[9,7,5,3,2,1]) (y:=[4,4]) (Route.start 9)
    routeAtom431x44 routeMove33x3 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[4,4,4,2]) H0
    routeAtom321x42 routeMove33x4 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x25 : Reach 23 [5,3,3,3] := by
  have H0 := Route.step (v:=[9,7,5,3,2,1]) (y:=[5,3]) (Route.start 9)
    routeAtom431x53 routeMove33x3 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[5,3,3,3]) H0
    routeAtom321x33 routeMove33x4 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x26 : Reach 23 [5,4,3,2] := by
  have H0 := Route.step (v:=[9,7,5,2,2,1]) (y:=[4,3]) (Route.start 9)
    routeAtom331x43 routeMove33x14 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[5,4,3,2]) H0
    routeAtom331x52 routeMove33x15 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x27 : Reach 23 [5,4,4,1] := by
  have H0 := Route.step (v:=[9,7,5,3,2,1]) (y:=[4,4]) (Route.start 9)
    routeAtom431x44 routeMove33x3 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[5,4,4,1]) H0
    routeAtom321x51 routeMove33x4 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x28 : Reach 23 [5,5,2,2] := by
  have H0 := Route.step (v:=[9,7,5,2,2,1]) (y:=[5,2]) (Route.start 9)
    routeAtom331x52 routeMove33x14 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[5,5,2,2]) H0
    routeAtom331x52 routeMove33x15 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x29 : Reach 23 [5,5,3,1] := by
  have H0 := Route.step (v:=[9,7,5,3,2,1]) (y:=[5,3]) (Route.start 9)
    routeAtom431x53 routeMove33x3 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[5,5,3,1]) H0
    routeAtom321x51 routeMove33x4 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x30 : Reach 23 [6,3,3,2] := by
  have H0 := Route.step (v:=[9,7,5,3,2,1]) (y:=[6,2]) (Route.start 9)
    routeAtom431x62 routeMove33x3 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[6,3,3,2]) H0
    routeAtom321x33 routeMove33x4 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x31 : Reach 23 [6,4,2,2] := by
  have H0 := Route.step (v:=[9,7,5,3,2,1]) (y:=[6,2]) (Route.start 9)
    routeAtom431x62 routeMove33x3 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[6,4,2,2]) H0
    routeAtom321x42 routeMove33x4 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x32 : Reach 23 [6,4,3,1] := by
  have H0 := Route.step (v:=[9,7,5,2,2,1]) (y:=[4,3]) (Route.start 9)
    routeAtom331x43 routeMove33x14 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[6,4,3,1]) H0
    routeAtom331x61 routeMove33x15 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x33 : Reach 23 [6,5,2,1] := by
  have H0 := Route.step (v:=[9,7,5,2,2,1]) (y:=[5,2]) (Route.start 9)
    routeAtom331x52 routeMove33x14 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[6,5,2,1]) H0
    routeAtom331x61 routeMove33x15 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x34 : Reach 23 [6,6,1,1] := by
  have H0 := Route.step (v:=[9,7,5,2,2,1]) (y:=[6,1]) (Route.start 9)
    routeAtom331x61 routeMove33x14 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[6,6,1,1]) H0
    routeAtom331x61 routeMove33x15 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x35 : Reach 23 [4,4,4,4] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[4,4]) (Route.start 7)
    routeAtom332x44 routeMove33x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[4,4,4,4]) H0
    routeAtom332x44 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x36 : Reach 23 [5,4,4,3] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[4,4]) (Route.start 7)
    routeAtom332x44 routeMove33x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[5,4,4,3]) H0
    routeAtom332x53 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x37 : Reach 23 [5,5,3,3] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[5,3]) (Route.start 7)
    routeAtom332x53 routeMove33x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[5,5,3,3]) H0
    routeAtom332x53 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove33x16 : ([6,4,3,2,1,1]++[4,3,2]).Perm [9,7,5,3,1,1] ∨ ShortTurn ([6,4,3,2,1,1]++[4,3,2]) [9,7,5,3,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove33x17 : ([9,7,5,3,1,1]++[3,2,2]).Perm [9,7,5,3,3,2,2,1,1] ∨ ShortTurn ([9,7,5,3,1,1]++[3,2,2]) [9,7,5,3,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route33x38 : Reach 23 [5,5,4,2] := by
  have H0 := Route.step (v:=[9,7,5,3,1,1]) (y:=[5,4]) (Route.start 7)
    routeAtom432x54 routeMove33x16 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[5,5,4,2]) H0
    routeAtom322x52 routeMove33x17 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x39 : Reach 23 [6,4,3,3] := by
  have H0 := Route.step (v:=[9,7,5,3,1,1]) (y:=[6,3]) (Route.start 7)
    routeAtom432x63 routeMove33x16 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[6,4,3,3]) H0
    routeAtom322x43 routeMove33x17 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x40 : Reach 23 [6,5,4,1] := by
  have H0 := Route.step (v:=[9,7,5,3,1,1]) (y:=[5,4]) (Route.start 7)
    routeAtom432x54 routeMove33x16 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[6,5,4,1]) H0
    routeAtom322x61 routeMove33x17 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x41 : Reach 23 [6,6,3,1] := by
  have H0 := Route.step (v:=[9,7,5,3,1,1]) (y:=[6,3]) (Route.start 7)
    routeAtom432x63 routeMove33x16 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[6,6,3,1]) H0
    routeAtom322x61 routeMove33x17 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x42 : Reach 23 [7,4,3,2] := by
  have H0 := Route.step (v:=[9,7,5,3,1,1]) (y:=[7,2]) (Route.start 7)
    routeAtom432x72 routeMove33x16 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[7,4,3,2]) H0
    routeAtom322x43 routeMove33x17 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x43 : Reach 23 [7,4,4,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[4,4]) (Route.start 7)
    routeAtom332x44 routeMove33x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[7,4,4,1]) H0
    routeAtom332x71 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x44 : Reach 23 [7,5,2,2] := by
  have H0 := Route.step (v:=[9,7,5,3,1,1]) (y:=[7,2]) (Route.start 7)
    routeAtom432x72 routeMove33x16 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[7,5,2,2]) H0
    routeAtom322x52 routeMove33x17 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x45 : Reach 23 [7,5,3,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[5,3]) (Route.start 7)
    routeAtom332x53 routeMove33x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[7,5,3,1]) H0
    routeAtom332x71 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x46 : Reach 23 [7,6,2,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[6,2]) (Route.start 7)
    routeAtom332x62 routeMove33x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[7,6,2,1]) H0
    routeAtom332x71 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x47 : Reach 23 [7,7,1,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[7,1]) (Route.start 7)
    routeAtom332x71 routeMove33x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[7,7,1,1]) H0
    routeAtom332x71 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x48 : Reach 23 [8,3,3,2] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[8]) (Route.start 7)
    routeAtom332x8 routeMove33x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[8,3,3,2]) H0
    routeAtom332x332 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x49 : Reach 23 [8,4,2,2] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[8]) (Route.start 7)
    routeAtom332x8 routeMove33x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[8,4,2,2]) H0
    routeAtom332x422 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x50 : Reach 23 [8,4,3,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[8]) (Route.start 7)
    routeAtom332x8 routeMove33x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[8,4,3,1]) H0
    routeAtom332x431 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x51 : Reach 23 [8,5,2,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[8]) (Route.start 7)
    routeAtom332x8 routeMove33x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[8,5,2,1]) H0
    routeAtom332x521 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x52 : Reach 23 [8,6,1,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[8]) (Route.start 7)
    routeAtom332x8 routeMove33x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[8,6,1,1]) H0
    routeAtom332x611 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove33x18 : ([6,4,2,2,1,1]++[5,2,2]).Perm [9,7,3,3,2,1] ∨ ShortTurn ([6,4,2,2,1,1]++[5,2,2]) [9,7,3,3,2,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove33x19 : ([9,7,3,3,2,1]++[5,2,1]).Perm [9,7,5,3,3,2,2,1,1] ∨ ShortTurn ([9,7,3,3,2,1]++[5,2,1]) [9,7,5,3,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route33x53 : Reach 23 [5,4,4,4] := by
  have H0 := Route.step (v:=[9,7,3,3,2,1]) (y:=[5,4]) (Route.start 6)
    routeAtom522x54 routeMove33x18 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[5,4,4,4]) H0
    routeAtom521x44 routeMove33x19 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x54 : Reach 23 [5,5,4,3] := by
  have H0 := Route.step (v:=[9,7,3,3,2,1]) (y:=[5,4]) (Route.start 6)
    routeAtom522x54 routeMove33x18 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[5,5,4,3]) H0
    routeAtom521x53 routeMove33x19 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove33x20 : ([6,4,2,2,1,1]++[4,2,2]).Perm [9,7,3,3,1,1] ∨ ShortTurn ([6,4,2,2,1,1]++[4,2,2]) [9,7,3,3,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove33x21 : ([9,7,3,3,1,1]++[5,2,2]).Perm [9,7,5,3,3,2,2,1,1] ∨ ShortTurn ([9,7,3,3,1,1]++[5,2,2]) [9,7,5,3,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route33x55 : Reach 23 [6,5,4,2] := by
  have H0 := Route.step (v:=[9,7,3,3,1,1]) (y:=[6,2]) (Route.start 6)
    routeAtom422x62 routeMove33x20 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[6,5,4,2]) H0
    routeAtom522x54 routeMove33x21 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x56 : Reach 23 [7,4,4,2] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[7,2]) (Route.start 6)
    routeAtom333x72 routeMove33x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[7,4,4,2]) H0
    routeAtom332x44 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x57 : Reach 23 [7,5,3,2] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[7,2]) (Route.start 6)
    routeAtom333x72 routeMove33x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[7,5,3,2]) H0
    routeAtom332x53 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x58 : Reach 23 [7,6,2,2] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[7,2]) (Route.start 6)
    routeAtom333x72 routeMove33x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[7,6,2,2]) H0
    routeAtom332x62 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x59 : Reach 23 [7,6,3,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[6,3]) (Route.start 6)
    routeAtom333x63 routeMove33x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[7,6,3,1]) H0
    routeAtom332x71 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x60 : Reach 23 [7,7,2,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[7,2]) (Route.start 6)
    routeAtom333x72 routeMove33x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[7,7,2,1]) H0
    routeAtom332x71 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x61 : Reach 23 [8,3,3,3] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[3,3,3]) (Route.start 6)
    routeAtom333x333 routeMove33x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[8,3,3,3]) H0
    routeAtom332x8 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x62 : Reach 23 [8,5,2,2] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[5,2,2]) (Route.start 6)
    routeAtom333x522 routeMove33x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[8,5,2,2]) H0
    routeAtom332x8 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x63 : Reach 23 [9,3,3,2] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[9]) (Route.start 6)
    routeAtom333x9 routeMove33x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[9,3,3,2]) H0
    routeAtom332x332 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x64 : Reach 23 [9,4,2,2] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[9]) (Route.start 6)
    routeAtom333x9 routeMove33x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[9,4,2,2]) H0
    routeAtom332x422 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x65 : Reach 23 [9,4,3,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[9]) (Route.start 6)
    routeAtom333x9 routeMove33x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[9,4,3,1]) H0
    routeAtom332x431 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x66 : Reach 23 [9,5,2,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[9]) (Route.start 6)
    routeAtom333x9 routeMove33x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[9,5,2,1]) H0
    routeAtom332x521 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x67 : Reach 23 [9,6,1,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[9]) (Route.start 6)
    routeAtom333x9 routeMove33x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[9,6,1,1]) H0
    routeAtom332x611 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove33x22 : ([5,4,3,2,1]++[3,3,2,1]).Perm [9,7,5,2,1] ∨ ShortTurn ([5,4,3,2,1]++[3,3,2,1]) [9,7,5,2,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove33x23 : ([9,7,5,2,1]++[3,3,2,1]).Perm [9,7,5,3,3,2,2,1,1] ∨ ShortTurn ([9,7,5,2,1]++[3,3,2,1]) [9,7,5,3,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route33x68 : Reach 23 [5,5,4,4] := by
  have H0 := Route.step (v:=[9,7,5,2,1]) (y:=[5,4]) (Route.start 5)
    routeAtom3321x54 routeMove33x22 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[5,5,4,4]) H0
    routeAtom3321x54 routeMove33x23 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x69 : Reach 23 [6,6,3,3] := by
  have H0 := Route.step (v:=[9,7,5,2,1]) (y:=[6,3]) (Route.start 5)
    routeAtom3321x63 routeMove33x22 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[6,6,3,3]) H0
    routeAtom3321x63 routeMove33x23 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x70 : Reach 23 [7,5,4,2] := by
  have H0 := Route.step (v:=[9,7,5,2,1]) (y:=[5,4]) (Route.start 5)
    routeAtom3321x54 routeMove33x22 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[7,5,4,2]) H0
    routeAtom3321x72 routeMove33x23 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x71 : Reach 23 [7,6,3,2] := by
  have H0 := Route.step (v:=[9,7,5,2,1]) (y:=[6,3]) (Route.start 5)
    routeAtom3321x63 routeMove33x22 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[7,6,3,2]) H0
    routeAtom3321x72 routeMove33x23 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x72 : Reach 23 [7,7,2,2] := by
  have H0 := Route.step (v:=[9,7,5,2,1]) (y:=[7,2]) (Route.start 5)
    routeAtom3321x72 routeMove33x22 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[7,7,2,2]) H0
    routeAtom3321x72 routeMove33x23 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x73 : Reach 23 [8,5,4,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1]) (y:=[5,4]) (Route.start 5)
    routeAtom3321x54 routeMove33x22 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[8,5,4,1]) H0
    routeAtom3321x81 routeMove33x23 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x74 : Reach 23 [3,2,2,2,1] := by
  have H0 := Route.step (v:=[9,7,5,3,2,1,1]) (y:=[3,2]) (Route.start 13)
    routeAtom32x32 routeMove33x7 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[3,2,2,2,1]) H0
    routeAtom32x221 routeMove33x8 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x75 : Reach 23 [3,3,2,1,1] := by
  have H0 := Route.step (v:=[9,7,5,3,2,1,1]) (y:=[3,2]) (Route.start 13)
    routeAtom32x32 routeMove33x7 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[3,3,2,1,1]) H0
    routeAtom32x311 routeMove33x8 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x76 : Reach 23 [4,2,2,1,1] := by
  have H0 := Route.step (v:=[9,7,5,3,2,1,1]) (y:=[4,1]) (Route.start 13)
    routeAtom32x41 routeMove33x7 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[4,2,2,1,1]) H0
    routeAtom32x221 routeMove33x8 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x77 : Reach 23 [4,3,1,1,1] := by
  have H0 := Route.step (v:=[9,7,5,3,2,1,1]) (y:=[4,1]) (Route.start 13)
    routeAtom32x41 routeMove33x7 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[4,3,1,1,1]) H0
    routeAtom32x311 routeMove33x8 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x78 : Reach 23 [3,3,3,2,1] := by
  have H0 := Route.step (v:=[9,7,5,3,2,1,1]) (y:=[3,3,1]) (Route.start 11)
    routeAtom43x331 routeMove33x11 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[3,3,3,2,1]) H0
    routeAtom32x32 routeMove33x8 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x79 : Reach 23 [4,2,2,2,2] := by
  have H0 := Route.step (v:=[9,7,5,3,3,1,1]) (y:=[4,2,2]) (Route.start 11)
    routeAtom53x422 routeMove33x12 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[4,2,2,2,2]) H0
    routeAtom22x22 routeMove33x13 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x80 : Reach 23 [4,3,3,1,1] := by
  have H0 := Route.step (v:=[9,7,5,2,2,1,1]) (y:=[3,3]) (Route.start 11)
    routeAtom33x33 routeMove33x9 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[4,3,3,1,1]) H0
    routeAtom33x411 routeMove33x10 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove33x24 : ([7,5,2,2,2,1,1]++[3,2]).Perm [9,7,3,2,2,1,1] ∨ ShortTurn ([7,5,2,2,2,1,1]++[3,2]) [9,7,3,2,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove33x25 : ([9,7,3,2,2,1,1]++[5,3]).Perm [9,7,5,3,3,2,2,1,1] ∨ ShortTurn ([9,7,3,2,2,1,1]++[5,3]) [9,7,5,3,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route33x81 : Reach 23 [4,3,2,2,2] := by
  have H0 := Route.step (v:=[9,7,3,2,2,1,1]) (y:=[3,2]) (Route.start 10)
    routeAtom32x32 routeMove33x24 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[4,3,2,2,2]) H0
    routeAtom53x422 routeMove33x25 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x82 : Reach 23 [4,3,3,3,1] := by
  have H0 := Route.step (v:=[9,7,5,2,2,1]) (y:=[4,3]) (Route.start 9)
    routeAtom331x43 routeMove33x14 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[4,3,3,3,1]) H0
    routeAtom331x331 routeMove33x15 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x83 : Reach 23 [5,3,2,2,2] := by
  have H0 := Route.step (v:=[9,7,5,2,2,1]) (y:=[5,2]) (Route.start 9)
    routeAtom331x52 routeMove33x14 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[5,3,2,2,2]) H0
    routeAtom331x322 routeMove33x15 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x84 : Reach 23 [5,3,3,2,1] := by
  have H0 := Route.step (v:=[9,7,5,2,2,1]) (y:=[5,2]) (Route.start 9)
    routeAtom331x52 routeMove33x14 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[5,3,3,2,1]) H0
    routeAtom331x331 routeMove33x15 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x85 : Reach 23 [5,4,2,2,1] := by
  have H0 := Route.step (v:=[9,7,5,2,2,1]) (y:=[5,2]) (Route.start 9)
    routeAtom331x52 routeMove33x14 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[5,4,2,2,1]) H0
    routeAtom331x421 routeMove33x15 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x86 : Reach 23 [5,4,3,1,1] := by
  have H0 := Route.step (v:=[9,7,5,2,2,1]) (y:=[4,3]) (Route.start 9)
    routeAtom331x43 routeMove33x14 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[5,4,3,1,1]) H0
    routeAtom331x511 routeMove33x15 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x87 : Reach 23 [5,5,2,1,1] := by
  have H0 := Route.step (v:=[9,7,5,2,2,1]) (y:=[5,2]) (Route.start 9)
    routeAtom331x52 routeMove33x14 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[5,5,2,1,1]) H0
    routeAtom331x511 routeMove33x15 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x88 : Reach 23 [6,2,2,2,2] := by
  have H0 := Route.step (v:=[9,7,5,3,2,1]) (y:=[6,2]) (Route.start 9)
    routeAtom431x62 routeMove33x3 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[6,2,2,2,2]) H0
    routeAtom321x222 routeMove33x4 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x89 : Reach 23 [6,3,2,2,1] := by
  have H0 := Route.step (v:=[9,7,5,2,2,1]) (y:=[6,1]) (Route.start 9)
    routeAtom331x61 routeMove33x14 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[6,3,2,2,1]) H0
    routeAtom331x322 routeMove33x15 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x90 : Reach 23 [6,3,3,1,1] := by
  have H0 := Route.step (v:=[9,7,5,2,2,1]) (y:=[6,1]) (Route.start 9)
    routeAtom331x61 routeMove33x14 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[6,3,3,1,1]) H0
    routeAtom331x331 routeMove33x15 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x91 : Reach 23 [6,4,2,1,1] := by
  have H0 := Route.step (v:=[9,7,5,2,2,1]) (y:=[6,1]) (Route.start 9)
    routeAtom331x61 routeMove33x14 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[6,4,2,1,1]) H0
    routeAtom331x421 routeMove33x15 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x92 : Reach 23 [6,5,1,1,1] := by
  have H0 := Route.step (v:=[9,7,5,2,2,1]) (y:=[6,1]) (Route.start 9)
    routeAtom331x61 routeMove33x14 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[6,5,1,1,1]) H0
    routeAtom331x511 routeMove33x15 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x93 : Reach 23 [5,4,3,3,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[5,3]) (Route.start 7)
    routeAtom332x53 routeMove33x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[5,4,3,3,1]) H0
    routeAtom332x431 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x94 : Reach 23 [5,5,4,1,1] := by
  have H0 := Route.step (v:=[9,7,5,3,1,1]) (y:=[5,4]) (Route.start 7)
    routeAtom432x54 routeMove33x16 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[5,5,4,1,1]) H0
    routeAtom322x511 routeMove33x17 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x95 : Reach 23 [6,3,3,3,1] := by
  have H0 := Route.step (v:=[9,7,5,3,1,1]) (y:=[6,3]) (Route.start 7)
    routeAtom432x63 routeMove33x16 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[6,3,3,3,1]) H0
    routeAtom322x331 routeMove33x17 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x96 : Reach 23 [7,3,2,2,2] := by
  have H0 := Route.step (v:=[9,7,5,3,1,1]) (y:=[7,2]) (Route.start 7)
    routeAtom432x72 routeMove33x16 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[7,3,2,2,2]) H0
    routeAtom322x322 routeMove33x17 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x97 : Reach 23 [7,3,3,2,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[7,1]) (Route.start 7)
    routeAtom332x71 routeMove33x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[7,3,3,2,1]) H0
    routeAtom332x332 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x98 : Reach 23 [7,4,2,2,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[7,1]) (Route.start 7)
    routeAtom332x71 routeMove33x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[7,4,2,2,1]) H0
    routeAtom332x422 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x99 : Reach 23 [7,4,3,1,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[7,1]) (Route.start 7)
    routeAtom332x71 routeMove33x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[7,4,3,1,1]) H0
    routeAtom332x431 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x100 : Reach 23 [7,5,2,1,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[7,1]) (Route.start 7)
    routeAtom332x71 routeMove33x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[7,5,2,1,1]) H0
    routeAtom332x521 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x101 : Reach 23 [7,6,1,1,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[7,1]) (Route.start 7)
    routeAtom332x71 routeMove33x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[7,6,1,1,1]) H0
    routeAtom332x611 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x102 : Reach 23 [8,2,2,2,2] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[8]) (Route.start 7)
    routeAtom332x8 routeMove33x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[8,2,2,2,2]) H0
    routeAtom332x2222 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x103 : Reach 23 [8,3,2,2,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[8]) (Route.start 7)
    routeAtom332x8 routeMove33x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[8,3,2,2,1]) H0
    routeAtom332x3221 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x104 : Reach 23 [8,3,3,1,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[8]) (Route.start 7)
    routeAtom332x8 routeMove33x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[8,3,3,1,1]) H0
    routeAtom332x3311 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x105 : Reach 23 [8,4,2,1,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[8]) (Route.start 7)
    routeAtom332x8 routeMove33x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[8,4,2,1,1]) H0
    routeAtom332x4211 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x106 : Reach 23 [8,5,1,1,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[8]) (Route.start 7)
    routeAtom332x8 routeMove33x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[8,5,1,1,1]) H0
    routeAtom332x5111 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x107 : Reach 23 [6,5,2,2,2] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[5,2,2]) (Route.start 6)
    routeAtom333x522 routeMove33x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[6,5,2,2,2]) H0
    routeAtom332x62 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x108 : Reach 23 [7,3,3,3,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[3,3,3]) (Route.start 6)
    routeAtom333x333 routeMove33x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[7,3,3,3,1]) H0
    routeAtom332x71 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x109 : Reach 23 [7,4,2,2,2] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[7,2]) (Route.start 6)
    routeAtom333x72 routeMove33x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[7,4,2,2,2]) H0
    routeAtom332x422 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x110 : Reach 23 [8,3,2,2,2] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[3,2,2,2]) (Route.start 6)
    routeAtom333x3222 routeMove33x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[8,3,2,2,2]) H0
    routeAtom332x8 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x111 : Reach 23 [9,2,2,2,2] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[9]) (Route.start 6)
    routeAtom333x9 routeMove33x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[9,2,2,2,2]) H0
    routeAtom332x2222 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x112 : Reach 23 [9,3,2,2,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[9]) (Route.start 6)
    routeAtom333x9 routeMove33x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[9,3,2,2,1]) H0
    routeAtom332x3221 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x113 : Reach 23 [9,3,3,1,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[9]) (Route.start 6)
    routeAtom333x9 routeMove33x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[9,3,3,1,1]) H0
    routeAtom332x3311 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x114 : Reach 23 [9,4,2,1,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[9]) (Route.start 6)
    routeAtom333x9 routeMove33x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[9,4,2,1,1]) H0
    routeAtom332x4211 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x115 : Reach 23 [9,5,1,1,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[9]) (Route.start 6)
    routeAtom333x9 routeMove33x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[9,5,1,1,1]) H0
    routeAtom332x5111 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x116 : Reach 23 [7,3,3,3,2] := by
  have H0 := Route.step (v:=[9,7,5,2,1]) (y:=[7,2]) (Route.start 5)
    routeAtom3321x72 routeMove33x22 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[7,3,3,3,2]) H0
    routeAtom3321x333 routeMove33x23 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x117 : Reach 23 [7,5,4,1,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1]) (y:=[5,4]) (Route.start 5)
    routeAtom3321x54 routeMove33x22 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[7,5,4,1,1]) H0
    routeAtom3321x711 routeMove33x23 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x118 : Reach 23 [2,2,2,2,1,1] := by
  have H0 := Route.step (v:=[9,7,5,3,2,1,1]) (y:=[2,2,1]) (Route.start 13)
    routeAtom32x221 routeMove33x7 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[2,2,2,2,1,1]) H0
    routeAtom32x221 routeMove33x8 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x119 : Reach 23 [3,2,2,1,1,1] := by
  have H0 := Route.step (v:=[9,7,5,3,2,1,1]) (y:=[3,2]) (Route.start 13)
    routeAtom32x32 routeMove33x7 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[3,2,2,1,1,1]) H0
    routeAtom32x2111 routeMove33x8 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x120 : Reach 23 [2,2,2,2,2,2] := by
  have H0 := Route.step (v:=[9,7,5,3,3,1,1]) (y:=[2,2,2,2]) (Route.start 11)
    routeAtom53x2222 routeMove33x12 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[2,2,2,2,2,2]) H0
    routeAtom22x22 routeMove33x13 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x121 : Reach 23 [3,3,3,1,1,1] := by
  have H0 := Route.step (v:=[9,7,5,3,2,1,1]) (y:=[3,3,1]) (Route.start 11)
    routeAtom43x331 routeMove33x11 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[3,3,3,1,1,1]) H0
    routeAtom32x311 routeMove33x8 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x122 : Reach 23 [3,2,2,2,2,2] := by
  have H0 := Route.step (v:=[9,7,3,2,2,1,1]) (y:=[3,2]) (Route.start 10)
    routeAtom32x32 routeMove33x24 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[3,2,2,2,2,2]) H0
    routeAtom53x2222 routeMove33x25 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x123 : Reach 23 [5,2,2,2,2,1] := by
  have H0 := Route.step (v:=[9,7,5,2,2,1]) (y:=[5,2]) (Route.start 9)
    routeAtom331x52 routeMove33x14 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[5,2,2,2,2,1]) H0
    routeAtom331x2221 routeMove33x15 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x124 : Reach 23 [5,3,2,2,1,1] := by
  have H0 := Route.step (v:=[9,7,5,2,2,1]) (y:=[5,2]) (Route.start 9)
    routeAtom331x52 routeMove33x14 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[5,3,2,2,1,1]) H0
    routeAtom331x3211 routeMove33x15 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x125 : Reach 23 [5,3,3,1,1,1] := by
  have H0 := Route.step (v:=[9,7,5,2,2,1]) (y:=[5,1,1]) (Route.start 9)
    routeAtom331x511 routeMove33x14 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[5,3,3,1,1,1]) H0
    routeAtom331x331 routeMove33x15 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x126 : Reach 23 [5,4,2,1,1,1] := by
  have H0 := Route.step (v:=[9,7,5,2,2,1]) (y:=[5,2]) (Route.start 9)
    routeAtom331x52 routeMove33x14 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[5,4,2,1,1,1]) H0
    routeAtom331x4111 routeMove33x15 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x127 : Reach 23 [6,2,2,2,1,1] := by
  have H0 := Route.step (v:=[9,7,5,2,2,1]) (y:=[6,1]) (Route.start 9)
    routeAtom331x61 routeMove33x14 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[6,2,2,2,1,1]) H0
    routeAtom331x2221 routeMove33x15 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x128 : Reach 23 [6,3,2,1,1,1] := by
  have H0 := Route.step (v:=[9,7,5,2,2,1]) (y:=[6,1]) (Route.start 9)
    routeAtom331x61 routeMove33x14 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[6,3,2,1,1,1]) H0
    routeAtom331x3211 routeMove33x15 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x129 : Reach 23 [7,2,2,2,2,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[7,1]) (Route.start 7)
    routeAtom332x71 routeMove33x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[7,2,2,2,2,1]) H0
    routeAtom332x2222 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x130 : Reach 23 [7,3,2,2,1,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[7,1]) (Route.start 7)
    routeAtom332x71 routeMove33x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[7,3,2,2,1,1]) H0
    routeAtom332x3221 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x131 : Reach 23 [7,3,3,1,1,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[7,1]) (Route.start 7)
    routeAtom332x71 routeMove33x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[7,3,3,1,1,1]) H0
    routeAtom332x3311 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x132 : Reach 23 [7,4,2,1,1,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[7,1]) (Route.start 7)
    routeAtom332x71 routeMove33x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[7,4,2,1,1,1]) H0
    routeAtom332x4211 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x133 : Reach 23 [8,2,2,2,1,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[8]) (Route.start 7)
    routeAtom332x8 routeMove33x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[8,2,2,2,1,1]) H0
    routeAtom332x22211 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x134 : Reach 23 [8,3,2,1,1,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[8]) (Route.start 7)
    routeAtom332x8 routeMove33x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[8,3,2,1,1,1]) H0
    routeAtom332x32111 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x135 : Reach 23 [7,2,2,2,2,2] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[7,2]) (Route.start 6)
    routeAtom333x72 routeMove33x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[7,2,2,2,2,2]) H0
    routeAtom332x2222 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x136 : Reach 23 [9,2,2,2,1,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[9]) (Route.start 6)
    routeAtom333x9 routeMove33x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[9,2,2,2,1,1]) H0
    routeAtom332x22211 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x137 : Reach 23 [9,3,2,1,1,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[9]) (Route.start 6)
    routeAtom333x9 routeMove33x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[9,3,2,1,1,1]) H0
    routeAtom332x32111 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x138 : Reach 23 [5,2,2,2,1,1,1] := by
  have H0 := Route.step (v:=[9,7,5,2,2,1]) (y:=[5,2]) (Route.start 9)
    routeAtom331x52 routeMove33x14 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[5,2,2,2,1,1,1]) H0
    routeAtom331x22111 routeMove33x15 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route33x139 : Reach 23 [7,2,2,2,1,1,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[7,1]) (Route.start 7)
    routeAtom332x71 routeMove33x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,2,2,1,1]) (y:=[7,2,2,2,1,1,1]) H0
    routeAtom332x22211 routeMove33x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

def routeTable33 : List (List ℕ) := [
  [8,8],
  [9,8],
  [6,4,4],
  [6,5,3],
  [6,6,2],
  [8,4,4],
  [8,5,3],
  [8,6,2],
  [8,7,1],
  [8,6,3],
  [8,7,2],
  [9,4,4],
  [9,5,3],
  [9,6,2],
  [9,7,1],
  [1,1,1,1],
  [3,3,2,2],
  [4,3,2,1],
  [4,4,1,1],
  [3,3,3,3],
  [4,3,3,2],
  [4,4,2,2],
  [4,4,3,1],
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
  [4,4,4,4],
  [5,4,4,3],
  [5,5,3,3],
  [5,5,4,2],
  [6,4,3,3],
  [6,5,4,1],
  [6,6,3,1],
  [7,4,3,2],
  [7,4,4,1],
  [7,5,2,2],
  [7,5,3,1],
  [7,6,2,1],
  [7,7,1,1],
  [8,3,3,2],
  [8,4,2,2],
  [8,4,3,1],
  [8,5,2,1],
  [8,6,1,1],
  [5,4,4,4],
  [5,5,4,3],
  [6,5,4,2],
  [7,4,4,2],
  [7,5,3,2],
  [7,6,2,2],
  [7,6,3,1],
  [7,7,2,1],
  [8,3,3,3],
  [8,5,2,2],
  [9,3,3,2],
  [9,4,2,2],
  [9,4,3,1],
  [9,5,2,1],
  [9,6,1,1],
  [5,5,4,4],
  [6,6,3,3],
  [7,5,4,2],
  [7,6,3,2],
  [7,7,2,2],
  [8,5,4,1],
  [3,2,2,2,1],
  [3,3,2,1,1],
  [4,2,2,1,1],
  [4,3,1,1,1],
  [3,3,3,2,1],
  [4,2,2,2,2],
  [4,3,3,1,1],
  [4,3,2,2,2],
  [4,3,3,3,1],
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
  [5,4,3,3,1],
  [5,5,4,1,1],
  [6,3,3,3,1],
  [7,3,2,2,2],
  [7,3,3,2,1],
  [7,4,2,2,1],
  [7,4,3,1,1],
  [7,5,2,1,1],
  [7,6,1,1,1],
  [8,2,2,2,2],
  [8,3,2,2,1],
  [8,3,3,1,1],
  [8,4,2,1,1],
  [8,5,1,1,1],
  [6,5,2,2,2],
  [7,3,3,3,1],
  [7,4,2,2,2],
  [8,3,2,2,2],
  [9,2,2,2,2],
  [9,3,2,2,1],
  [9,3,3,1,1],
  [9,4,2,1,1],
  [9,5,1,1,1],
  [7,3,3,3,2],
  [7,5,4,1,1],
  [2,2,2,2,1,1],
  [3,2,2,1,1,1],
  [2,2,2,2,2,2],
  [3,3,3,1,1,1],
  [3,2,2,2,2,2],
  [5,2,2,2,2,1],
  [5,3,2,2,1,1],
  [5,3,3,1,1,1],
  [5,4,2,1,1,1],
  [6,2,2,2,1,1],
  [6,3,2,1,1,1],
  [7,2,2,2,2,1],
  [7,3,2,2,1,1],
  [7,3,3,1,1,1],
  [7,4,2,1,1,1],
  [8,2,2,2,1,1],
  [8,3,2,1,1,1],
  [7,2,2,2,2,2],
  [9,2,2,2,1,1],
  [9,3,2,1,1,1],
  [5,2,2,2,1,1,1],
  [7,2,2,2,1,1,1]]

theorem routeTable33_valid : ∀ w ∈ routeTable33, Reach 23 w := by
  simp only [routeTable33,List.forall_mem_cons]
  exact ⟨route33x0,
    route33x1,
    route33x2,
    route33x3,
    route33x4,
    route33x5,
    route33x6,
    route33x7,
    route33x8,
    route33x9,
    route33x10,
    route33x11,
    route33x12,
    route33x13,
    route33x14,
    route33x15,
    route33x16,
    route33x17,
    route33x18,
    route33x19,
    route33x20,
    route33x21,
    route33x22,
    route33x23,
    route33x24,
    route33x25,
    route33x26,
    route33x27,
    route33x28,
    route33x29,
    route33x30,
    route33x31,
    route33x32,
    route33x33,
    route33x34,
    route33x35,
    route33x36,
    route33x37,
    route33x38,
    route33x39,
    route33x40,
    route33x41,
    route33x42,
    route33x43,
    route33x44,
    route33x45,
    route33x46,
    route33x47,
    route33x48,
    route33x49,
    route33x50,
    route33x51,
    route33x52,
    route33x53,
    route33x54,
    route33x55,
    route33x56,
    route33x57,
    route33x58,
    route33x59,
    route33x60,
    route33x61,
    route33x62,
    route33x63,
    route33x64,
    route33x65,
    route33x66,
    route33x67,
    route33x68,
    route33x69,
    route33x70,
    route33x71,
    route33x72,
    route33x73,
    route33x74,
    route33x75,
    route33x76,
    route33x77,
    route33x78,
    route33x79,
    route33x80,
    route33x81,
    route33x82,
    route33x83,
    route33x84,
    route33x85,
    route33x86,
    route33x87,
    route33x88,
    route33x89,
    route33x90,
    route33x91,
    route33x92,
    route33x93,
    route33x94,
    route33x95,
    route33x96,
    route33x97,
    route33x98,
    route33x99,
    route33x100,
    route33x101,
    route33x102,
    route33x103,
    route33x104,
    route33x105,
    route33x106,
    route33x107,
    route33x108,
    route33x109,
    route33x110,
    route33x111,
    route33x112,
    route33x113,
    route33x114,
    route33x115,
    route33x116,
    route33x117,
    route33x118,
    route33x119,
    route33x120,
    route33x121,
    route33x122,
    route33x123,
    route33x124,
    route33x125,
    route33x126,
    route33x127,
    route33x128,
    route33x129,
    route33x130,
    route33x131,
    route33x132,
    route33x133,
    route33x134,
    route33x135,
    route33x136,
    route33x137,
    route33x138,
    route33x139,by simp⟩

#print axioms routeTable33_valid
end
end KiwiLean.S0047.FiniteCore
