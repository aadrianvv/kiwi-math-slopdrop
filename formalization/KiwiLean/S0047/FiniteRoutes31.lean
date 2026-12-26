import KiwiLean.S0047.FiniteRouteAtoms27
import KiwiLean.S0047.FiniteRouteAtoms30

/-! Column patterns restored from earlier source degrees at degree 31. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem routeMove31x0 : ([8,6,5,3,3,2,1,1]++[1]).Perm [9,6,5,3,3,2,1,1] ∨ ShortTurn ([8,6,5,3,3,2,1,1]++[1]) [9,6,5,3,3,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove31x1 : ([9,6,5,3,3,2,1,1]++[1]).Perm [9,6,5,3,3,2,1,1,1] ∨ ShortTurn ([9,6,5,3,3,2,1,1]++[1]) [9,6,5,3,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route31x0 : Reach 21 [1,1] := by
  have H0 := Route.step (v:=[9,6,5,3,3,2,1,1]) (y:=[1]) (Route.start 19)
    routeAtom1x1 routeMove31x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,3,3,2,1,1,1]) (y:=[1,1]) H0
    routeAtom1x1 routeMove31x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove31x2 : ([6,4,3,2,1,1]++[5,3,1]).Perm [9,6,5,3,2,1] ∨ ShortTurn ([6,4,3,2,1,1]++[5,3,1]) [9,6,5,3,2,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove31x3 : ([9,6,5,3,2,1]++[3,1,1]).Perm [9,6,5,3,3,2,1,1,1] ∨ ShortTurn ([9,6,5,3,2,1]++[3,1,1]) [9,6,5,3,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route31x1 : Reach 21 [5,5,4] := by
  have H0 := Route.step (v:=[9,6,5,3,2,1]) (y:=[5,4]) (Route.start 7)
    routeAtom531x54 routeMove31x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,3,3,2,1,1,1]) (y:=[5,5,4]) H0
    routeAtom311x5 routeMove31x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove31x4 : ([6,4,3,2,1,1]++[4,3,1]).Perm [9,6,5,3,1,1] ∨ ShortTurn ([6,4,3,2,1,1]++[4,3,1]) [9,6,5,3,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove31x5 : ([9,6,5,3,1,1]++[3,2,1]).Perm [9,6,5,3,3,2,1,1,1] ∨ ShortTurn ([9,6,5,3,1,1]++[3,2,1]) [9,6,5,3,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route31x2 : Reach 21 [6,4,4] := by
  have H0 := Route.step (v:=[9,6,5,3,1,1]) (y:=[4,4]) (Route.start 7)
    routeAtom431x44 routeMove31x4 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,3,3,2,1,1,1]) (y:=[6,4,4]) H0
    routeAtom321x6 routeMove31x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route31x3 : Reach 21 [6,5,3] := by
  have H0 := Route.step (v:=[9,6,5,3,1,1]) (y:=[5,3]) (Route.start 7)
    routeAtom431x53 routeMove31x4 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,3,3,2,1,1,1]) (y:=[6,5,3]) H0
    routeAtom321x6 routeMove31x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route31x4 : Reach 21 [6,6,2] := by
  have H0 := Route.step (v:=[9,6,5,3,1,1]) (y:=[6,2]) (Route.start 7)
    routeAtom431x62 routeMove31x4 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,3,3,2,1,1,1]) (y:=[6,6,2]) H0
    routeAtom321x6 routeMove31x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove31x6 : ([6,4,2,2,1,1]++[3,2,1]).Perm [9,6,3,2,1,1] ∨ ShortTurn ([6,4,2,2,1,1]++[3,2,1]) [9,6,3,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove31x7 : ([9,6,3,2,1,1]++[5,3,1]).Perm [9,6,5,3,3,2,1,1,1] ∨ ShortTurn ([9,6,3,2,1,1]++[5,3,1]) [9,6,5,3,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route31x5 : Reach 21 [6,5,4] := by
  have H0 := Route.step (v:=[9,6,3,2,1,1]) (y:=[6]) (Route.start 6)
    routeAtom321x6 routeMove31x6 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,3,3,2,1,1,1]) (y:=[6,5,4]) H0
    routeAtom531x54 routeMove31x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route31x6 : Reach 21 [6,6,3] := by
  have H0 := Route.step (v:=[9,6,3,2,1,1]) (y:=[6]) (Route.start 6)
    routeAtom321x6 routeMove31x6 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,3,3,2,1,1,1]) (y:=[6,6,3]) H0
    routeAtom531x63 routeMove31x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove31x8 : ([7,5,4,3,2,1,1]++[3,1]).Perm [9,6,5,3,2,1,1] ∨ ShortTurn ([7,5,4,3,2,1,1]++[3,1]) [9,6,5,3,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove31x9 : ([9,6,5,3,2,1,1]++[3,1]).Perm [9,6,5,3,3,2,1,1,1] ∨ ShortTurn ([9,6,5,3,2,1,1]++[3,1]) [9,6,5,3,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route31x7 : Reach 21 [2,2,2,2] := by
  have H0 := Route.step (v:=[9,6,5,3,2,1,1]) (y:=[2,2]) (Route.start 13)
    routeAtom31x22 routeMove31x8 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,3,3,2,1,1,1]) (y:=[2,2,2,2]) H0
    routeAtom31x22 routeMove31x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route31x8 : Reach 21 [3,2,2,1] := by
  have H0 := Route.step (v:=[9,6,5,3,2,1,1]) (y:=[2,2]) (Route.start 13)
    routeAtom31x22 routeMove31x8 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,3,3,2,1,1,1]) (y:=[3,2,2,1]) H0
    routeAtom31x31 routeMove31x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove31x10 : ([6,4,3,2,1,1]++[3,3,1]).Perm [9,6,5,2,1,1] ∨ ShortTurn ([6,4,3,2,1,1]++[3,3,1]) [9,6,5,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove31x11 : ([9,6,5,2,1,1]++[3,3,1]).Perm [9,6,5,3,3,2,1,1,1] ∨ ShortTurn ([9,6,5,2,1,1]++[3,3,1]) [9,6,5,3,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route31x9 : Reach 21 [4,4,3,3] := by
  have H0 := Route.step (v:=[9,6,5,2,1,1]) (y:=[4,3]) (Route.start 7)
    routeAtom331x43 routeMove31x10 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,3,3,2,1,1,1]) (y:=[4,4,3,3]) H0
    routeAtom331x43 routeMove31x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route31x10 : Reach 21 [4,4,4,2] := by
  have H0 := Route.step (v:=[9,6,5,3,1,1]) (y:=[4,4]) (Route.start 7)
    routeAtom431x44 routeMove31x4 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,3,3,2,1,1,1]) (y:=[4,4,4,2]) H0
    routeAtom321x42 routeMove31x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route31x11 : Reach 21 [5,3,3,3] := by
  have H0 := Route.step (v:=[9,6,5,3,1,1]) (y:=[5,3]) (Route.start 7)
    routeAtom431x53 routeMove31x4 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,3,3,2,1,1,1]) (y:=[5,3,3,3]) H0
    routeAtom321x33 routeMove31x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route31x12 : Reach 21 [5,4,3,2] := by
  have H0 := Route.step (v:=[9,6,5,2,1,1]) (y:=[4,3]) (Route.start 7)
    routeAtom331x43 routeMove31x10 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,3,3,2,1,1,1]) (y:=[5,4,3,2]) H0
    routeAtom331x52 routeMove31x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route31x13 : Reach 21 [5,4,4,1] := by
  have H0 := Route.step (v:=[9,6,5,3,1,1]) (y:=[4,4]) (Route.start 7)
    routeAtom431x44 routeMove31x4 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,3,3,2,1,1,1]) (y:=[5,4,4,1]) H0
    routeAtom321x51 routeMove31x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route31x14 : Reach 21 [5,5,2,2] := by
  have H0 := Route.step (v:=[9,6,5,2,1,1]) (y:=[5,2]) (Route.start 7)
    routeAtom331x52 routeMove31x10 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,3,3,2,1,1,1]) (y:=[5,5,2,2]) H0
    routeAtom331x52 routeMove31x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route31x15 : Reach 21 [5,5,3,1] := by
  have H0 := Route.step (v:=[9,6,5,3,1,1]) (y:=[5,3]) (Route.start 7)
    routeAtom431x53 routeMove31x4 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,3,3,2,1,1,1]) (y:=[5,5,3,1]) H0
    routeAtom321x51 routeMove31x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route31x16 : Reach 21 [6,3,3,2] := by
  have H0 := Route.step (v:=[9,6,5,3,1,1]) (y:=[6,2]) (Route.start 7)
    routeAtom431x62 routeMove31x4 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,3,3,2,1,1,1]) (y:=[6,3,3,2]) H0
    routeAtom321x33 routeMove31x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route31x17 : Reach 21 [6,4,2,2] := by
  have H0 := Route.step (v:=[9,6,5,3,1,1]) (y:=[6,2]) (Route.start 7)
    routeAtom431x62 routeMove31x4 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,3,3,2,1,1,1]) (y:=[6,4,2,2]) H0
    routeAtom321x42 routeMove31x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route31x18 : Reach 21 [6,4,3,1] := by
  have H0 := Route.step (v:=[9,6,5,2,1,1]) (y:=[4,3]) (Route.start 7)
    routeAtom331x43 routeMove31x10 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,3,3,2,1,1,1]) (y:=[6,4,3,1]) H0
    routeAtom331x61 routeMove31x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route31x19 : Reach 21 [6,5,2,1] := by
  have H0 := Route.step (v:=[9,6,5,2,1,1]) (y:=[5,2]) (Route.start 7)
    routeAtom331x52 routeMove31x10 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,3,3,2,1,1,1]) (y:=[6,5,2,1]) H0
    routeAtom331x61 routeMove31x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove31x12 : ([6,4,2,2,1,1]++[4,2,1]).Perm [9,6,3,3,1,1] ∨ ShortTurn ([6,4,2,2,1,1]++[4,2,1]) [9,6,3,3,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove31x13 : ([9,6,3,3,1,1]++[5,2,1]).Perm [9,6,5,3,3,2,1,1,1] ∨ ShortTurn ([9,6,3,3,1,1]++[5,2,1]) [9,6,5,3,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route31x20 : Reach 21 [4,4,4,3] := by
  have H0 := Route.step (v:=[9,6,3,3,1,1]) (y:=[4,3]) (Route.start 6)
    routeAtom421x43 routeMove31x12 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,3,3,2,1,1,1]) (y:=[4,4,4,3]) H0
    routeAtom521x44 routeMove31x13 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route31x21 : Reach 21 [5,4,3,3] := by
  have H0 := Route.step (v:=[9,6,3,3,1,1]) (y:=[4,3]) (Route.start 6)
    routeAtom421x43 routeMove31x12 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,3,3,2,1,1,1]) (y:=[5,4,3,3]) H0
    routeAtom521x53 routeMove31x13 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route31x22 : Reach 21 [5,4,4,2] := by
  have H0 := Route.step (v:=[9,6,3,3,1,1]) (y:=[5,2]) (Route.start 6)
    routeAtom421x52 routeMove31x12 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,3,3,2,1,1,1]) (y:=[5,4,4,2]) H0
    routeAtom521x44 routeMove31x13 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route31x23 : Reach 21 [5,5,3,2] := by
  have H0 := Route.step (v:=[9,6,3,3,1,1]) (y:=[5,2]) (Route.start 6)
    routeAtom421x52 routeMove31x12 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,3,3,2,1,1,1]) (y:=[5,5,3,2]) H0
    routeAtom521x53 routeMove31x13 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route31x24 : Reach 21 [6,3,3,3] := by
  have H0 := Route.step (v:=[9,6,3,2,1,1]) (y:=[6]) (Route.start 6)
    routeAtom321x6 routeMove31x6 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,3,3,2,1,1,1]) (y:=[6,3,3,3]) H0
    routeAtom531x333 routeMove31x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route31x25 : Reach 21 [6,4,3,2] := by
  have H0 := Route.step (v:=[9,6,3,2,1,1]) (y:=[6]) (Route.start 6)
    routeAtom321x6 routeMove31x6 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,3,3,2,1,1,1]) (y:=[6,4,3,2]) H0
    routeAtom531x432 routeMove31x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route31x26 : Reach 21 [6,5,2,2] := by
  have H0 := Route.step (v:=[9,6,3,2,1,1]) (y:=[6]) (Route.start 6)
    routeAtom321x6 routeMove31x6 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,3,3,2,1,1,1]) (y:=[6,5,2,2]) H0
    routeAtom531x522 routeMove31x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove31x14 : ([5,4,3,2,1]++[3,3,1,1]).Perm [9,6,5,2,1] ∨ ShortTurn ([5,4,3,2,1]++[3,3,1,1]) [9,6,5,2,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove31x15 : ([9,6,5,2,1]++[3,3,1,1]).Perm [9,6,5,3,3,2,1,1,1] ∨ ShortTurn ([9,6,5,2,1]++[3,3,1,1]) [9,6,5,3,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route31x27 : Reach 21 [4,4,4,4] := by
  have H0 := Route.step (v:=[9,6,5,2,1]) (y:=[4,4]) (Route.start 5)
    routeAtom3311x44 routeMove31x14 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,3,3,2,1,1,1]) (y:=[4,4,4,4]) H0
    routeAtom3311x44 routeMove31x15 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route31x28 : Reach 21 [5,4,4,3] := by
  have H0 := Route.step (v:=[9,6,5,2,1]) (y:=[4,4]) (Route.start 5)
    routeAtom3311x44 routeMove31x14 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,3,3,2,1,1,1]) (y:=[5,4,4,3]) H0
    routeAtom3311x53 routeMove31x15 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route31x29 : Reach 21 [5,5,3,3] := by
  have H0 := Route.step (v:=[9,6,5,2,1]) (y:=[5,3]) (Route.start 5)
    routeAtom3311x53 routeMove31x14 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,3,3,2,1,1,1]) (y:=[5,5,3,3]) H0
    routeAtom3311x53 routeMove31x15 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove31x16 : ([5,4,3,2,1]++[4,3,1,1]).Perm [9,6,5,3,1] ∨ ShortTurn ([5,4,3,2,1]++[4,3,1,1]) [9,6,5,3,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove31x17 : ([9,6,5,3,1]++[3,2,1,1]).Perm [9,6,5,3,3,2,1,1,1] ∨ ShortTurn ([9,6,5,3,1]++[3,2,1,1]) [9,6,5,3,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route31x30 : Reach 21 [6,4,3,3] := by
  have H0 := Route.step (v:=[9,6,5,3,1]) (y:=[6,3]) (Route.start 5)
    routeAtom4311x63 routeMove31x16 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,3,3,2,1,1,1]) (y:=[6,4,3,3]) H0
    routeAtom3211x43 routeMove31x17 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route31x31 : Reach 21 [7,4,3,2] := by
  have H0 := Route.step (v:=[9,6,5,3,1]) (y:=[7,2]) (Route.start 5)
    routeAtom4311x72 routeMove31x16 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,3,3,2,1,1,1]) (y:=[7,4,3,2]) H0
    routeAtom3211x43 routeMove31x17 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route31x32 : Reach 21 [7,5,2,2] := by
  have H0 := Route.step (v:=[9,6,5,3,1]) (y:=[7,2]) (Route.start 5)
    routeAtom4311x72 routeMove31x16 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,3,3,2,1,1,1]) (y:=[7,5,2,2]) H0
    routeAtom3211x52 routeMove31x17 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route31x33 : Reach 21 [7,6,2,1] := by
  have H0 := Route.step (v:=[9,6,5,3,1]) (y:=[7,2]) (Route.start 5)
    routeAtom4311x72 routeMove31x16 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,3,3,2,1,1,1]) (y:=[7,6,2,1]) H0
    routeAtom3211x61 routeMove31x17 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route31x34 : Reach 21 [8,4,3,1] := by
  have H0 := Route.step (v:=[9,6,5,3,1]) (y:=[8,1]) (Route.start 5)
    routeAtom4311x81 routeMove31x16 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,3,3,2,1,1,1]) (y:=[8,4,3,1]) H0
    routeAtom3211x43 routeMove31x17 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route31x35 : Reach 21 [8,5,2,1] := by
  have H0 := Route.step (v:=[9,6,5,3,1]) (y:=[8,1]) (Route.start 5)
    routeAtom4311x81 routeMove31x16 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,3,3,2,1,1,1]) (y:=[8,5,2,1]) H0
    routeAtom3211x52 routeMove31x17 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove31x18 : ([7,4,2,2,1,1,1]++[4,2]).Perm [9,6,3,3,1,1,1] ∨ ShortTurn ([7,4,2,2,1,1,1]++[4,2]) [9,6,3,3,1,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove31x19 : ([9,6,3,3,1,1,1]++[5,2]).Perm [9,6,5,3,3,2,1,1,1] ∨ ShortTurn ([9,6,3,3,1,1,1]++[5,2]) [9,6,5,3,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route31x36 : Reach 21 [3,3,3,2,2] := by
  have H0 := Route.step (v:=[9,6,3,3,1,1,1]) (y:=[3,3]) (Route.start 8)
    routeAtom42x33 routeMove31x18 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,3,3,2,1,1,1]) (y:=[3,3,3,2,2]) H0
    routeAtom52x322 routeMove31x19 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route31x37 : Reach 21 [3,3,3,3,1] := by
  have H0 := Route.step (v:=[9,6,3,3,1,1,1]) (y:=[3,3]) (Route.start 8)
    routeAtom42x33 routeMove31x18 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,3,3,2,1,1,1]) (y:=[3,3,3,3,1]) H0
    routeAtom52x331 routeMove31x19 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove31x20 : ([7,4,2,2,1,1,1]++[3,2]).Perm [9,6,3,2,1,1,1] ∨ ShortTurn ([7,4,2,2,1,1,1]++[3,2]) [9,6,3,2,1,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove31x21 : ([9,6,3,2,1,1,1]++[5,3]).Perm [9,6,5,3,3,2,1,1,1] ∨ ShortTurn ([9,6,3,2,1,1,1]++[5,3]) [9,6,5,3,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route31x38 : Reach 21 [4,3,2,2,2] := by
  have H0 := Route.step (v:=[9,6,3,2,1,1,1]) (y:=[3,2]) (Route.start 8)
    routeAtom32x32 routeMove31x20 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,3,3,2,1,1,1]) (y:=[4,3,2,2,2]) H0
    routeAtom53x422 routeMove31x21 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route31x39 : Reach 21 [4,3,3,2,1] := by
  have H0 := Route.step (v:=[9,6,3,2,1,1,1]) (y:=[3,2]) (Route.start 8)
    routeAtom32x32 routeMove31x20 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,3,3,2,1,1,1]) (y:=[4,3,3,2,1]) H0
    routeAtom53x431 routeMove31x21 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route31x40 : Reach 21 [4,4,2,2,1] := by
  have H0 := Route.step (v:=[9,6,3,2,1,1,1]) (y:=[4,1]) (Route.start 8)
    routeAtom32x41 routeMove31x20 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,3,3,2,1,1,1]) (y:=[4,4,2,2,1]) H0
    routeAtom53x422 routeMove31x21 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route31x41 : Reach 21 [3,3,3,3,2] := by
  have H0 := Route.step (v:=[9,6,5,3,1,1]) (y:=[3,3,2]) (Route.start 7)
    routeAtom431x332 routeMove31x4 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,3,3,2,1,1,1]) (y:=[3,3,3,3,2]) H0
    routeAtom321x33 routeMove31x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route31x42 : Reach 21 [4,3,3,2,2] := by
  have H0 := Route.step (v:=[9,6,5,2,1,1]) (y:=[4,3]) (Route.start 7)
    routeAtom331x43 routeMove31x10 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,3,3,2,1,1,1]) (y:=[4,3,3,2,2]) H0
    routeAtom331x322 routeMove31x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route31x43 : Reach 21 [4,3,3,3,1] := by
  have H0 := Route.step (v:=[9,6,5,2,1,1]) (y:=[4,3]) (Route.start 7)
    routeAtom331x43 routeMove31x10 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,3,3,2,1,1,1]) (y:=[4,3,3,3,1]) H0
    routeAtom331x331 routeMove31x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route31x44 : Reach 21 [4,4,2,2,2] := by
  have H0 := Route.step (v:=[9,6,5,3,1,1]) (y:=[4,4]) (Route.start 7)
    routeAtom431x44 routeMove31x4 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,3,3,2,1,1,1]) (y:=[4,4,2,2,2]) H0
    routeAtom321x222 routeMove31x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route31x45 : Reach 21 [4,4,3,2,1] := by
  have H0 := Route.step (v:=[9,6,5,2,1,1]) (y:=[4,3]) (Route.start 7)
    routeAtom331x43 routeMove31x10 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,3,3,2,1,1,1]) (y:=[4,4,3,2,1]) H0
    routeAtom331x421 routeMove31x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route31x46 : Reach 21 [5,3,2,2,2] := by
  have H0 := Route.step (v:=[9,6,5,2,1,1]) (y:=[5,2]) (Route.start 7)
    routeAtom331x52 routeMove31x10 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,3,3,2,1,1,1]) (y:=[5,3,2,2,2]) H0
    routeAtom331x322 routeMove31x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route31x47 : Reach 21 [5,3,3,2,1] := by
  have H0 := Route.step (v:=[9,6,5,2,1,1]) (y:=[5,2]) (Route.start 7)
    routeAtom331x52 routeMove31x10 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,3,3,2,1,1,1]) (y:=[5,3,3,2,1]) H0
    routeAtom331x331 routeMove31x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route31x48 : Reach 21 [5,4,2,2,1] := by
  have H0 := Route.step (v:=[9,6,5,2,1,1]) (y:=[5,2]) (Route.start 7)
    routeAtom331x52 routeMove31x10 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,3,3,2,1,1,1]) (y:=[5,4,2,2,1]) H0
    routeAtom331x421 routeMove31x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route31x49 : Reach 21 [3,3,3,3,3] := by
  have H0 := Route.step (v:=[9,6,3,2,1,1]) (y:=[3,3]) (Route.start 6)
    routeAtom321x33 routeMove31x6 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,3,3,2,1,1,1]) (y:=[3,3,3,3,3]) H0
    routeAtom531x333 routeMove31x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route31x50 : Reach 21 [4,3,3,3,2] := by
  have H0 := Route.step (v:=[9,6,3,3,1,1]) (y:=[4,3]) (Route.start 6)
    routeAtom421x43 routeMove31x12 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,3,3,2,1,1,1]) (y:=[4,3,3,3,2]) H0
    routeAtom521x332 routeMove31x13 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route31x51 : Reach 21 [4,4,3,2,2] := by
  have H0 := Route.step (v:=[9,6,3,3,1,1]) (y:=[4,3]) (Route.start 6)
    routeAtom421x43 routeMove31x12 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,3,3,2,1,1,1]) (y:=[4,4,3,2,2]) H0
    routeAtom521x422 routeMove31x13 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route31x52 : Reach 21 [5,3,3,2,2] := by
  have H0 := Route.step (v:=[9,6,3,3,1,1]) (y:=[5,2]) (Route.start 6)
    routeAtom421x52 routeMove31x12 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,3,3,2,1,1,1]) (y:=[5,3,3,2,2]) H0
    routeAtom521x332 routeMove31x13 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route31x53 : Reach 21 [5,4,2,2,2] := by
  have H0 := Route.step (v:=[9,6,3,3,1,1]) (y:=[5,2]) (Route.start 6)
    routeAtom421x52 routeMove31x12 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,3,3,2,1,1,1]) (y:=[5,4,2,2,2]) H0
    routeAtom521x422 routeMove31x13 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route31x54 : Reach 21 [6,3,2,2,2] := by
  have H0 := Route.step (v:=[9,6,3,2,1,1]) (y:=[6]) (Route.start 6)
    routeAtom321x6 routeMove31x6 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,3,3,2,1,1,1]) (y:=[6,3,2,2,2]) H0
    routeAtom531x3222 routeMove31x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route31x55 : Reach 21 [4,3,3,3,3] := by
  have H0 := Route.step (v:=[9,6,5,3,1]) (y:=[3,3,3]) (Route.start 5)
    routeAtom4311x333 routeMove31x16 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,3,3,2,1,1,1]) (y:=[4,3,3,3,3]) H0
    routeAtom3211x43 routeMove31x17 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route31x56 : Reach 21 [7,3,2,2,2] := by
  have H0 := Route.step (v:=[9,6,5,3,1]) (y:=[7,2]) (Route.start 5)
    routeAtom4311x72 routeMove31x16 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,3,3,2,1,1,1]) (y:=[7,3,2,2,2]) H0
    routeAtom3211x322 routeMove31x17 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route31x57 : Reach 21 [7,3,3,2,1] := by
  have H0 := Route.step (v:=[9,6,5,3,1]) (y:=[7,2]) (Route.start 5)
    routeAtom4311x72 routeMove31x16 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,3,3,2,1,1,1]) (y:=[7,3,3,2,1]) H0
    routeAtom3211x331 routeMove31x17 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route31x58 : Reach 21 [7,4,2,2,1] := by
  have H0 := Route.step (v:=[9,6,5,3,1]) (y:=[7,2]) (Route.start 5)
    routeAtom4311x72 routeMove31x16 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,3,3,2,1,1,1]) (y:=[7,4,2,2,1]) H0
    routeAtom3211x421 routeMove31x17 (by decide +kernel)
  exact Route.reach H1 (by decide)

def routeTable31 : List (List ℕ) := [
  [1,1],
  [5,5,4],
  [6,4,4],
  [6,5,3],
  [6,6,2],
  [6,5,4],
  [6,6,3],
  [2,2,2,2],
  [3,2,2,1],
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
  [4,4,4,3],
  [5,4,3,3],
  [5,4,4,2],
  [5,5,3,2],
  [6,3,3,3],
  [6,4,3,2],
  [6,5,2,2],
  [4,4,4,4],
  [5,4,4,3],
  [5,5,3,3],
  [6,4,3,3],
  [7,4,3,2],
  [7,5,2,2],
  [7,6,2,1],
  [8,4,3,1],
  [8,5,2,1],
  [3,3,3,2,2],
  [3,3,3,3,1],
  [4,3,2,2,2],
  [4,3,3,2,1],
  [4,4,2,2,1],
  [3,3,3,3,2],
  [4,3,3,2,2],
  [4,3,3,3,1],
  [4,4,2,2,2],
  [4,4,3,2,1],
  [5,3,2,2,2],
  [5,3,3,2,1],
  [5,4,2,2,1],
  [3,3,3,3,3],
  [4,3,3,3,2],
  [4,4,3,2,2],
  [5,3,3,2,2],
  [5,4,2,2,2],
  [6,3,2,2,2],
  [4,3,3,3,3],
  [7,3,2,2,2],
  [7,3,3,2,1],
  [7,4,2,2,1]]

theorem routeTable31_valid : ∀ w ∈ routeTable31, Reach 21 w := by
  simp only [routeTable31,List.forall_mem_cons]
  exact ⟨route31x0,
    route31x1,
    route31x2,
    route31x3,
    route31x4,
    route31x5,
    route31x6,
    route31x7,
    route31x8,
    route31x9,
    route31x10,
    route31x11,
    route31x12,
    route31x13,
    route31x14,
    route31x15,
    route31x16,
    route31x17,
    route31x18,
    route31x19,
    route31x20,
    route31x21,
    route31x22,
    route31x23,
    route31x24,
    route31x25,
    route31x26,
    route31x27,
    route31x28,
    route31x29,
    route31x30,
    route31x31,
    route31x32,
    route31x33,
    route31x34,
    route31x35,
    route31x36,
    route31x37,
    route31x38,
    route31x39,
    route31x40,
    route31x41,
    route31x42,
    route31x43,
    route31x44,
    route31x45,
    route31x46,
    route31x47,
    route31x48,
    route31x49,
    route31x50,
    route31x51,
    route31x52,
    route31x53,
    route31x54,
    route31x55,
    route31x56,
    route31x57,
    route31x58,by simp⟩

#print axioms routeTable31_valid
end
end KiwiLean.S0047.FiniteCore
