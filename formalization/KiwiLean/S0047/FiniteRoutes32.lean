import KiwiLean.S0047.FiniteRouteAtoms27
import KiwiLean.S0047.FiniteRouteAtoms30

/-! Column patterns restored from earlier source degrees at degree 32. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem routeMove32x0 : ([8,6,5,4,3,2,1,1]++[1]).Perm [9,6,5,4,3,2,1,1] ∨ ShortTurn ([8,6,5,4,3,2,1,1]++[1]) [9,6,5,4,3,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove32x1 : ([9,6,5,4,3,2,1,1]++[1]).Perm [9,6,5,4,3,2,1,1,1] ∨ ShortTurn ([9,6,5,4,3,2,1,1]++[1]) [9,6,5,4,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route32x0 : Reach 22 [1,1] := by
  have H0 := Route.step (v:=[9,6,5,4,3,2,1,1]) (y:=[1]) (Route.start 20)
    routeAtom1x1 routeMove32x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[1,1]) H0
    routeAtom1x1 routeMove32x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove32x2 : ([6,5,4,4,2,1]++[3,1,1]).Perm [9,6,5,4,2,1] ∨ ShortTurn ([6,5,4,4,2,1]++[3,1,1]) [9,6,5,4,2,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove32x3 : ([9,6,5,4,2,1]++[3,1,1]).Perm [9,6,5,4,3,2,1,1,1] ∨ ShortTurn ([9,6,5,4,2,1]++[3,1,1]) [9,6,5,4,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route32x1 : Reach 22 [5,5] := by
  have H0 := Route.step (v:=[9,6,5,4,2,1]) (y:=[5]) (Route.start 12)
    routeAtom311x5 routeMove32x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[5,5]) H0
    routeAtom311x5 routeMove32x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route32x2 : Reach 22 [5,3,2] := by
  have H0 := Route.step (v:=[9,6,5,4,2,1]) (y:=[5]) (Route.start 12)
    routeAtom311x5 routeMove32x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[5,3,2]) H0
    routeAtom311x32 routeMove32x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route32x3 : Reach 22 [5,4,1] := by
  have H0 := Route.step (v:=[9,6,5,4,2,1]) (y:=[5]) (Route.start 12)
    routeAtom311x5 routeMove32x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[5,4,1]) H0
    routeAtom311x41 routeMove32x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove32x4 : ([6,4,3,2,1,1]++[4,4,1]).Perm [9,6,5,4,1,1] ∨ ShortTurn ([6,4,3,2,1,1]++[4,4,1]) [9,6,5,4,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove32x5 : ([9,6,5,4,1,1]++[3,2,1]).Perm [9,6,5,4,3,2,1,1,1] ∨ ShortTurn ([9,6,5,4,1,1]++[3,2,1]) [9,6,5,4,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route32x4 : Reach 22 [6,5,4] := by
  have H0 := Route.step (v:=[9,6,5,4,1,1]) (y:=[5,4]) (Route.start 7)
    routeAtom441x54 routeMove32x4 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[6,5,4]) H0
    routeAtom321x6 routeMove32x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route32x5 : Reach 22 [6,6,3] := by
  have H0 := Route.step (v:=[9,6,5,4,1,1]) (y:=[6,3]) (Route.start 7)
    routeAtom441x63 routeMove32x4 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[6,6,3]) H0
    routeAtom321x6 routeMove32x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove32x6 : ([5,4,3,2,1]++[4,3,1,1]).Perm [9,6,5,3,1] ∨ ShortTurn ([5,4,3,2,1]++[4,3,1,1]) [9,6,5,3,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove32x7 : ([9,6,5,3,1]++[4,2,1,1]).Perm [9,6,5,4,3,2,1,1,1] ∨ ShortTurn ([9,6,5,3,1]++[4,2,1,1]) [9,6,5,4,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route32x6 : Reach 22 [8,5,4] := by
  have H0 := Route.step (v:=[9,6,5,3,1]) (y:=[5,4]) (Route.start 5)
    routeAtom4311x54 routeMove32x6 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[8,5,4]) H0
    routeAtom4211x8 routeMove32x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route32x7 : Reach 22 [8,6,3] := by
  have H0 := Route.step (v:=[9,6,5,3,1]) (y:=[6,3]) (Route.start 5)
    routeAtom4311x63 routeMove32x6 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[8,6,3]) H0
    routeAtom4211x8 routeMove32x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route32x8 : Reach 22 [8,7,2] := by
  have H0 := Route.step (v:=[9,6,5,3,1]) (y:=[7,2]) (Route.start 5)
    routeAtom4311x72 routeMove32x6 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[8,7,2]) H0
    routeAtom4211x8 routeMove32x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route32x9 : Reach 22 [8,8,1] := by
  have H0 := Route.step (v:=[9,6,5,3,1]) (y:=[8,1]) (Route.start 5)
    routeAtom4311x81 routeMove32x6 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[8,8,1]) H0
    routeAtom4211x8 routeMove32x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove32x8 : ([7,5,4,4,2,1,1]++[3,1]).Perm [9,6,5,4,2,1,1] ∨ ShortTurn ([7,5,4,4,2,1,1]++[3,1]) [9,6,5,4,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove32x9 : ([9,6,5,4,2,1,1]++[3,1]).Perm [9,6,5,4,3,2,1,1,1] ∨ ShortTurn ([9,6,5,4,2,1,1]++[3,1]) [9,6,5,4,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route32x10 : Reach 22 [2,2,2,2] := by
  have H0 := Route.step (v:=[9,6,5,4,2,1,1]) (y:=[2,2]) (Route.start 14)
    routeAtom31x22 routeMove32x8 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[2,2,2,2]) H0
    routeAtom31x22 routeMove32x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route32x11 : Reach 22 [3,2,2,1] := by
  have H0 := Route.step (v:=[9,6,5,4,2,1,1]) (y:=[2,2]) (Route.start 14)
    routeAtom31x22 routeMove32x8 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[3,2,2,1]) H0
    routeAtom31x31 routeMove32x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route32x12 : Reach 22 [3,3,2,2] := by
  have H0 := Route.step (v:=[9,6,5,4,2,1]) (y:=[3,2]) (Route.start 12)
    routeAtom311x32 routeMove32x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[3,3,2,2]) H0
    routeAtom311x32 routeMove32x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route32x13 : Reach 22 [4,3,2,1] := by
  have H0 := Route.step (v:=[9,6,5,4,2,1]) (y:=[3,2]) (Route.start 12)
    routeAtom311x32 routeMove32x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[4,3,2,1]) H0
    routeAtom311x41 routeMove32x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route32x14 : Reach 22 [5,2,2,1] := by
  have H0 := Route.step (v:=[9,6,5,4,2,1]) (y:=[5]) (Route.start 12)
    routeAtom311x5 routeMove32x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[5,2,2,1]) H0
    routeAtom311x221 routeMove32x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove32x10 : ([6,4,3,2,1,1]++[4,3,1]).Perm [9,6,5,3,1,1] ∨ ShortTurn ([6,4,3,2,1,1]++[4,3,1]) [9,6,5,3,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove32x11 : ([9,6,5,3,1,1]++[4,2,1]).Perm [9,6,5,4,3,2,1,1,1] ∨ ShortTurn ([9,6,5,3,1,1]++[4,2,1]) [9,6,5,4,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route32x15 : Reach 22 [4,4,4,3] := by
  have H0 := Route.step (v:=[9,6,5,3,1,1]) (y:=[4,4]) (Route.start 7)
    routeAtom431x44 routeMove32x10 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[4,4,4,3]) H0
    routeAtom421x43 routeMove32x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route32x16 : Reach 22 [5,4,3,3] := by
  have H0 := Route.step (v:=[9,6,5,3,1,1]) (y:=[5,3]) (Route.start 7)
    routeAtom431x53 routeMove32x10 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[5,4,3,3]) H0
    routeAtom421x43 routeMove32x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route32x17 : Reach 22 [5,4,4,2] := by
  have H0 := Route.step (v:=[9,6,5,3,1,1]) (y:=[4,4]) (Route.start 7)
    routeAtom431x44 routeMove32x10 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[5,4,4,2]) H0
    routeAtom421x52 routeMove32x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove32x12 : ([6,4,3,2,1,1]++[5,3,1]).Perm [9,6,5,3,2,1] ∨ ShortTurn ([6,4,3,2,1,1]++[5,3,1]) [9,6,5,3,2,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove32x13 : ([9,6,5,3,2,1]++[4,1,1]).Perm [9,6,5,4,3,2,1,1,1] ∨ ShortTurn ([9,6,5,3,2,1]++[4,1,1]) [9,6,5,4,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route32x18 : Reach 22 [6,3,3,3] := by
  have H0 := Route.step (v:=[9,6,5,3,2,1]) (y:=[6,3]) (Route.start 7)
    routeAtom531x63 routeMove32x12 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[6,3,3,3]) H0
    routeAtom411x33 routeMove32x13 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route32x19 : Reach 22 [6,4,3,2] := by
  have H0 := Route.step (v:=[9,6,5,3,1,1]) (y:=[6,2]) (Route.start 7)
    routeAtom431x62 routeMove32x10 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[6,4,3,2]) H0
    routeAtom421x43 routeMove32x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route32x20 : Reach 22 [6,4,4,1] := by
  have H0 := Route.step (v:=[9,6,5,3,1,1]) (y:=[4,4]) (Route.start 7)
    routeAtom431x44 routeMove32x10 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[6,4,4,1]) H0
    routeAtom421x61 routeMove32x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route32x21 : Reach 22 [6,5,2,2] := by
  have H0 := Route.step (v:=[9,6,5,3,1,1]) (y:=[6,2]) (Route.start 7)
    routeAtom431x62 routeMove32x10 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[6,5,2,2]) H0
    routeAtom421x52 routeMove32x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route32x22 : Reach 22 [6,5,3,1] := by
  have H0 := Route.step (v:=[9,6,5,3,1,1]) (y:=[5,3]) (Route.start 7)
    routeAtom431x53 routeMove32x10 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[6,5,3,1]) H0
    routeAtom421x61 routeMove32x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route32x23 : Reach 22 [6,6,2,1] := by
  have H0 := Route.step (v:=[9,6,5,3,1,1]) (y:=[6,2]) (Route.start 7)
    routeAtom431x62 routeMove32x10 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[6,6,2,1]) H0
    routeAtom421x61 routeMove32x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove32x14 : ([6,4,2,2,1,1]++[4,3,1]).Perm [9,6,4,3,1,1] ∨ ShortTurn ([6,4,2,2,1,1]++[4,3,1]) [9,6,4,3,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove32x15 : ([9,6,4,3,1,1]++[5,2,1]).Perm [9,6,5,4,3,2,1,1,1] ∨ ShortTurn ([9,6,4,3,1,1]++[5,2,1]) [9,6,5,4,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route32x24 : Reach 22 [4,4,4,4] := by
  have H0 := Route.step (v:=[9,6,4,3,1,1]) (y:=[4,4]) (Route.start 6)
    routeAtom431x44 routeMove32x14 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[4,4,4,4]) H0
    routeAtom521x44 routeMove32x15 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route32x25 : Reach 22 [5,4,4,3] := by
  have H0 := Route.step (v:=[9,6,4,3,1,1]) (y:=[4,4]) (Route.start 6)
    routeAtom431x44 routeMove32x14 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[5,4,4,3]) H0
    routeAtom521x53 routeMove32x15 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove32x16 : ([6,4,2,2,1,1]++[3,3,1]).Perm [9,6,4,2,1,1] ∨ ShortTurn ([6,4,2,2,1,1]++[3,3,1]) [9,6,4,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove32x17 : ([9,6,4,2,1,1]++[5,3,1]).Perm [9,6,5,4,3,2,1,1,1] ∨ ShortTurn ([9,6,4,2,1,1]++[5,3,1]) [9,6,5,4,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route32x26 : Reach 22 [6,4,3,3] := by
  have H0 := Route.step (v:=[9,6,4,2,1,1]) (y:=[4,3]) (Route.start 6)
    routeAtom331x43 routeMove32x16 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[6,4,3,3]) H0
    routeAtom531x63 routeMove32x17 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route32x27 : Reach 22 [6,4,4,2] := by
  have H0 := Route.step (v:=[9,6,4,3,1,1]) (y:=[6,2]) (Route.start 6)
    routeAtom431x62 routeMove32x14 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[6,4,4,2]) H0
    routeAtom521x44 routeMove32x15 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove32x18 : ([5,4,3,2,1]++[5,2,1,1]).Perm [9,6,4,3,2] ∨ ShortTurn ([5,4,3,2,1]++[5,2,1,1]) [9,6,4,3,2] :=
  Or.inr (by decide +kernel)

private theorem routeMove32x19 : ([9,6,4,3,2]++[5,1,1,1]).Perm [9,6,5,4,3,2,1,1,1] ∨ ShortTurn ([9,6,4,3,2]++[5,1,1,1]) [9,6,5,4,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route32x28 : Reach 22 [5,4,4,4] := by
  have H0 := Route.step (v:=[9,6,4,3,2]) (y:=[5,4]) (Route.start 5)
    routeAtom5211x54 routeMove32x18 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[5,4,4,4]) H0
    routeAtom5111x44 routeMove32x19 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route32x29 : Reach 22 [6,4,4,3] := by
  have H0 := Route.step (v:=[9,6,4,3,2]) (y:=[6,3]) (Route.start 5)
    routeAtom5211x63 routeMove32x18 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[6,4,4,3]) H0
    routeAtom5111x44 routeMove32x19 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route32x30 : Reach 22 [6,5,3,3] := by
  have H0 := Route.step (v:=[9,6,4,3,2]) (y:=[6,3]) (Route.start 5)
    routeAtom5211x63 routeMove32x18 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[6,5,3,3]) H0
    routeAtom5111x53 routeMove32x19 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route32x31 : Reach 22 [7,4,4,2] := by
  have H0 := Route.step (v:=[9,6,4,3,2]) (y:=[7,2]) (Route.start 5)
    routeAtom5211x72 routeMove32x18 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[7,4,4,2]) H0
    routeAtom5111x44 routeMove32x19 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route32x32 : Reach 22 [7,6,2,2] := by
  have H0 := Route.step (v:=[9,6,4,3,2]) (y:=[7,2]) (Route.start 5)
    routeAtom5211x72 routeMove32x18 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[7,6,2,2]) H0
    routeAtom5111x62 routeMove32x19 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route32x33 : Reach 22 [7,6,3,1] := by
  have H0 := Route.step (v:=[9,6,4,3,2]) (y:=[6,3]) (Route.start 5)
    routeAtom5211x63 routeMove32x18 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[7,6,3,1]) H0
    routeAtom5111x71 routeMove32x19 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route32x34 : Reach 22 [7,7,2,1] := by
  have H0 := Route.step (v:=[9,6,4,3,2]) (y:=[7,2]) (Route.start 5)
    routeAtom5211x72 routeMove32x18 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[7,7,2,1]) H0
    routeAtom5111x71 routeMove32x19 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route32x35 : Reach 22 [8,3,3,3] := by
  have H0 := Route.step (v:=[9,6,5,3,1]) (y:=[3,3,3]) (Route.start 5)
    routeAtom4311x333 routeMove32x6 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[8,3,3,3]) H0
    routeAtom4211x8 routeMove32x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route32x36 : Reach 22 [8,4,3,2] := by
  have H0 := Route.step (v:=[9,6,5,3,1]) (y:=[4,3,2]) (Route.start 5)
    routeAtom4311x432 routeMove32x6 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[8,4,3,2]) H0
    routeAtom4211x8 routeMove32x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove32x20 : ([5,4,3,2,1]++[4,2,1,1]).Perm [9,6,4,3,1] ∨ ShortTurn ([5,4,3,2,1]++[4,2,1,1]) [9,6,4,3,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove32x21 : ([9,6,4,3,1]++[5,2,1]).Perm [9,6,5,4,3,2,1,1] ∨ ShortTurn ([9,6,4,3,1]++[5,2,1]) [9,6,5,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route32x37 : Reach 22 [8,4,4,1] := by
  have H0 := Route.step (v:=[9,6,4,3,1]) (y:=[8]) (Route.start 5)
    routeAtom4211x8 routeMove32x20 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1]) (y:=[8,4,4]) H0
    routeAtom521x44 routeMove32x21 (by decide +kernel)
  have H2 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[8,4,4,1]) H1
    routeAtom1x1 routeMove32x1 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route32x38 : Reach 22 [8,5,2,2] := by
  have H0 := Route.step (v:=[9,6,5,3,1]) (y:=[5,2,2]) (Route.start 5)
    routeAtom4311x522 routeMove32x6 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[8,5,2,2]) H0
    routeAtom4211x8 routeMove32x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route32x39 : Reach 22 [8,5,3,1] := by
  have H0 := Route.step (v:=[9,6,4,3,1]) (y:=[8]) (Route.start 5)
    routeAtom4211x8 routeMove32x20 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1]) (y:=[8,5,3]) H0
    routeAtom521x53 routeMove32x21 (by decide +kernel)
  have H2 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[8,5,3,1]) H1
    routeAtom1x1 routeMove32x1 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem routeMove32x22 : ([5,4,3,2,1]++[4,3,1]).Perm [8,6,5,3,1] ∨ ShortTurn ([5,4,3,2,1]++[4,3,1]) [8,6,5,3,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove32x23 : ([8,6,5,3,1]++[4,2,1,1]).Perm [9,6,5,4,3,2,1,1] ∨ ShortTurn ([8,6,5,3,1]++[4,2,1,1]) [9,6,5,4,3,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem route32x40 : Reach 22 [8,6,2,1] := by
  have H0 := Route.step (v:=[8,6,5,3,1]) (y:=[6,2]) (Route.start 5)
    routeAtom431x62 routeMove32x22 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1]) (y:=[8,6,2]) H0
    routeAtom4211x8 routeMove32x23 (by decide +kernel)
  have H2 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[8,6,2,1]) H1
    routeAtom1x1 routeMove32x1 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem routeMove32x24 : ([6,5,3,2,2,1]++[4,1,1]).Perm [9,6,4,3,2,1] ∨ ShortTurn ([6,5,3,2,2,1]++[4,1,1]) [9,6,4,3,2,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove32x25 : ([9,6,4,3,2,1]++[5,1,1]).Perm [9,6,5,4,3,2,1,1,1] ∨ ShortTurn ([9,6,4,3,2,1]++[5,1,1]) [9,6,5,4,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route32x41 : Reach 22 [3,3,3,3,1] := by
  have H0 := Route.step (v:=[9,6,4,3,2,1]) (y:=[3,3]) (Route.start 9)
    routeAtom411x33 routeMove32x24 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[3,3,3,3,1]) H0
    routeAtom511x331 routeMove32x25 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route32x42 : Reach 22 [4,4,2,2,1] := by
  have H0 := Route.step (v:=[9,6,4,3,2,1]) (y:=[4,2]) (Route.start 9)
    routeAtom411x42 routeMove32x24 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[4,4,2,2,1]) H0
    routeAtom511x421 routeMove32x25 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove32x26 : ([7,4,2,2,1,1,1]++[3,3]).Perm [9,6,4,2,1,1,1] ∨ ShortTurn ([7,4,2,2,1,1,1]++[3,3]) [9,6,4,2,1,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove32x27 : ([9,6,4,2,1,1,1]++[5,3]).Perm [9,6,5,4,3,2,1,1,1] ∨ ShortTurn ([9,6,4,2,1,1,1]++[5,3]) [9,6,5,4,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route32x43 : Reach 22 [3,3,3,3,2] := by
  have H0 := Route.step (v:=[9,6,4,2,1,1,1]) (y:=[3,3]) (Route.start 8)
    routeAtom33x33 routeMove32x26 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[3,3,3,3,2]) H0
    routeAtom53x332 routeMove32x27 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove32x28 : ([7,4,2,2,1,1,1]++[4,3]).Perm [9,6,4,3,1,1,1] ∨ ShortTurn ([7,4,2,2,1,1,1]++[4,3]) [9,6,4,3,1,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove32x29 : ([9,6,4,3,1,1,1]++[5,2]).Perm [9,6,5,4,3,2,1,1,1] ∨ ShortTurn ([9,6,4,3,1,1,1]++[5,2]) [9,6,5,4,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route32x44 : Reach 22 [4,3,3,3,1] := by
  have H0 := Route.step (v:=[9,6,4,3,1,1,1]) (y:=[4,3]) (Route.start 8)
    routeAtom43x43 routeMove32x28 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[4,3,3,3,1]) H0
    routeAtom52x331 routeMove32x29 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route32x45 : Reach 22 [3,3,3,3,3] := by
  have H0 := Route.step (v:=[9,6,5,3,2,1]) (y:=[3,3,3]) (Route.start 7)
    routeAtom531x333 routeMove32x12 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[3,3,3,3,3]) H0
    routeAtom411x33 routeMove32x13 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route32x46 : Reach 22 [4,3,3,3,2] := by
  have H0 := Route.step (v:=[9,6,5,3,1,1]) (y:=[3,3,2]) (Route.start 7)
    routeAtom431x332 routeMove32x10 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[4,3,3,3,2]) H0
    routeAtom421x43 routeMove32x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route32x47 : Reach 22 [4,4,3,2,2] := by
  have H0 := Route.step (v:=[9,6,5,3,1,1]) (y:=[4,4]) (Route.start 7)
    routeAtom431x44 routeMove32x10 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[4,4,3,2,2]) H0
    routeAtom421x322 routeMove32x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove32x30 : ([6,4,3,2,1,1]++[3,3,1]).Perm [9,6,5,2,1,1] ∨ ShortTurn ([6,4,3,2,1,1]++[3,3,1]) [9,6,5,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove32x31 : ([9,6,5,2,1,1]++[4,3]).Perm [9,6,5,4,3,2,1,1] ∨ ShortTurn ([9,6,5,2,1,1]++[4,3]) [9,6,5,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route32x48 : Reach 22 [4,4,3,3,1] := by
  have H0 := Route.step (v:=[9,6,5,2,1,1]) (y:=[4,3]) (Route.start 7)
    routeAtom331x43 routeMove32x30 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1]) (y:=[4,4,3,3]) H0
    routeAtom43x43 routeMove32x31 (by decide +kernel)
  have H2 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[4,4,3,3,1]) H1
    routeAtom1x1 routeMove32x1 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem routeMove32x32 : ([6,4,3,2,1,1]++[5,2,1]).Perm [9,6,4,3,2,1] ∨ ShortTurn ([6,4,3,2,1,1]++[5,2,1]) [9,6,4,3,2,1] :=
  Or.inr (by decide +kernel)

private theorem route32x49 : Reach 22 [4,4,4,2,1] := by
  have H0 := Route.step (v:=[9,6,4,3,2,1]) (y:=[4,4]) (Route.start 7)
    routeAtom521x44 routeMove32x32 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[4,4,4,2,1]) H0
    routeAtom511x421 routeMove32x25 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route32x50 : Reach 22 [5,3,3,3,1] := by
  have H0 := Route.step (v:=[9,6,4,3,2,1]) (y:=[5,3]) (Route.start 7)
    routeAtom521x53 routeMove32x32 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[5,3,3,3,1]) H0
    routeAtom511x331 routeMove32x25 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route32x51 : Reach 22 [5,4,2,2,2] := by
  have H0 := Route.step (v:=[9,6,5,3,1,1]) (y:=[4,2,2]) (Route.start 7)
    routeAtom431x422 routeMove32x10 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[5,4,2,2,2]) H0
    routeAtom421x52 routeMove32x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route32x52 : Reach 22 [6,3,2,2,2] := by
  have H0 := Route.step (v:=[9,6,5,3,1,1]) (y:=[6,2]) (Route.start 7)
    routeAtom431x62 routeMove32x10 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[6,3,2,2,2]) H0
    routeAtom421x322 routeMove32x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route32x53 : Reach 22 [6,3,3,2,1] := by
  have H0 := Route.step (v:=[9,6,5,3,1,1]) (y:=[6,2]) (Route.start 7)
    routeAtom431x62 routeMove32x10 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[6,3,3,2,1]) H0
    routeAtom421x331 routeMove32x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route32x54 : Reach 22 [6,4,2,2,1] := by
  have H0 := Route.step (v:=[9,6,5,3,1,1]) (y:=[6,2]) (Route.start 7)
    routeAtom431x62 routeMove32x10 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[6,4,2,2,1]) H0
    routeAtom421x421 routeMove32x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route32x55 : Reach 22 [4,3,3,3,3] := by
  have H0 := Route.step (v:=[9,6,4,2,1,1]) (y:=[4,3]) (Route.start 6)
    routeAtom331x43 routeMove32x16 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[4,3,3,3,3]) H0
    routeAtom531x333 routeMove32x17 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route32x56 : Reach 22 [4,4,3,3,2] := by
  have H0 := Route.step (v:=[9,6,4,3,1,1]) (y:=[4,4]) (Route.start 6)
    routeAtom431x44 routeMove32x14 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[4,4,3,3,2]) H0
    routeAtom521x332 routeMove32x15 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route32x57 : Reach 22 [4,4,4,2,2] := by
  have H0 := Route.step (v:=[9,6,4,3,1,1]) (y:=[4,4]) (Route.start 6)
    routeAtom431x44 routeMove32x14 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[4,4,4,2,2]) H0
    routeAtom521x422 routeMove32x15 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route32x58 : Reach 22 [6,4,2,2,2] := by
  have H0 := Route.step (v:=[9,6,4,3,1,1]) (y:=[6,2]) (Route.start 6)
    routeAtom431x62 routeMove32x14 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[6,4,2,2,2]) H0
    routeAtom521x422 routeMove32x15 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route32x59 : Reach 22 [4,4,3,3,3] := by
  have H0 := Route.step (v:=[9,6,4,3,2]) (y:=[3,3,3]) (Route.start 5)
    routeAtom5211x333 routeMove32x18 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[4,4,3,3,3]) H0
    routeAtom5111x44 routeMove32x19 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route32x60 : Reach 22 [5,3,3,3,3] := by
  have H0 := Route.step (v:=[9,6,4,3,2]) (y:=[3,3,3]) (Route.start 5)
    routeAtom5211x333 routeMove32x18 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[5,3,3,3,3]) H0
    routeAtom5111x53 routeMove32x19 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route32x61 : Reach 22 [7,3,3,3,1] := by
  have H0 := Route.step (v:=[9,6,4,3,2]) (y:=[3,3,3]) (Route.start 5)
    routeAtom5211x333 routeMove32x18 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[7,3,3,3,1]) H0
    routeAtom5111x71 routeMove32x19 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route32x62 : Reach 22 [7,4,2,2,2] := by
  have H0 := Route.step (v:=[9,6,4,3,2]) (y:=[7,2]) (Route.start 5)
    routeAtom5211x72 routeMove32x18 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[7,4,2,2,2]) H0
    routeAtom5111x422 routeMove32x19 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route32x63 : Reach 22 [8,3,2,2,2] := by
  have H0 := Route.step (v:=[9,6,5,3,1]) (y:=[3,2,2,2]) (Route.start 5)
    routeAtom4311x3222 routeMove32x6 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[8,3,2,2,2]) H0
    routeAtom4211x8 routeMove32x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route32x64 : Reach 22 [8,3,3,2,1] := by
  have H0 := Route.step (v:=[9,6,4,3,1]) (y:=[8]) (Route.start 5)
    routeAtom4211x8 routeMove32x20 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1]) (y:=[8,3,3,2]) H0
    routeAtom521x332 routeMove32x21 (by decide +kernel)
  have H2 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[8,3,3,2,1]) H1
    routeAtom1x1 routeMove32x1 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route32x65 : Reach 22 [8,4,2,2,1] := by
  have H0 := Route.step (v:=[9,6,4,3,1]) (y:=[8]) (Route.start 5)
    routeAtom4211x8 routeMove32x20 (by decide +kernel)
  have H1 := Route.step (v:=[9,6,5,4,3,2,1,1]) (y:=[8,4,2,2]) H0
    routeAtom521x422 routeMove32x21 (by decide +kernel)
  have H2 := Route.step (v:=[9,6,5,4,3,2,1,1,1]) (y:=[8,4,2,2,1]) H1
    routeAtom1x1 routeMove32x1 (by decide +kernel)
  exact Route.reach H2 (by decide)

def routeTable32 : List (List ℕ) := [
  [1,1],
  [5,5],
  [5,3,2],
  [5,4,1],
  [6,5,4],
  [6,6,3],
  [8,5,4],
  [8,6,3],
  [8,7,2],
  [8,8,1],
  [2,2,2,2],
  [3,2,2,1],
  [3,3,2,2],
  [4,3,2,1],
  [5,2,2,1],
  [4,4,4,3],
  [5,4,3,3],
  [5,4,4,2],
  [6,3,3,3],
  [6,4,3,2],
  [6,4,4,1],
  [6,5,2,2],
  [6,5,3,1],
  [6,6,2,1],
  [4,4,4,4],
  [5,4,4,3],
  [6,4,3,3],
  [6,4,4,2],
  [5,4,4,4],
  [6,4,4,3],
  [6,5,3,3],
  [7,4,4,2],
  [7,6,2,2],
  [7,6,3,1],
  [7,7,2,1],
  [8,3,3,3],
  [8,4,3,2],
  [8,4,4,1],
  [8,5,2,2],
  [8,5,3,1],
  [8,6,2,1],
  [3,3,3,3,1],
  [4,4,2,2,1],
  [3,3,3,3,2],
  [4,3,3,3,1],
  [3,3,3,3,3],
  [4,3,3,3,2],
  [4,4,3,2,2],
  [4,4,3,3,1],
  [4,4,4,2,1],
  [5,3,3,3,1],
  [5,4,2,2,2],
  [6,3,2,2,2],
  [6,3,3,2,1],
  [6,4,2,2,1],
  [4,3,3,3,3],
  [4,4,3,3,2],
  [4,4,4,2,2],
  [6,4,2,2,2],
  [4,4,3,3,3],
  [5,3,3,3,3],
  [7,3,3,3,1],
  [7,4,2,2,2],
  [8,3,2,2,2],
  [8,3,3,2,1],
  [8,4,2,2,1]]

theorem routeTable32_valid : ∀ w ∈ routeTable32, Reach 22 w := by
  simp only [routeTable32,List.forall_mem_cons]
  exact ⟨route32x0,
    route32x1,
    route32x2,
    route32x3,
    route32x4,
    route32x5,
    route32x6,
    route32x7,
    route32x8,
    route32x9,
    route32x10,
    route32x11,
    route32x12,
    route32x13,
    route32x14,
    route32x15,
    route32x16,
    route32x17,
    route32x18,
    route32x19,
    route32x20,
    route32x21,
    route32x22,
    route32x23,
    route32x24,
    route32x25,
    route32x26,
    route32x27,
    route32x28,
    route32x29,
    route32x30,
    route32x31,
    route32x32,
    route32x33,
    route32x34,
    route32x35,
    route32x36,
    route32x37,
    route32x38,
    route32x39,
    route32x40,
    route32x41,
    route32x42,
    route32x43,
    route32x44,
    route32x45,
    route32x46,
    route32x47,
    route32x48,
    route32x49,
    route32x50,
    route32x51,
    route32x52,
    route32x53,
    route32x54,
    route32x55,
    route32x56,
    route32x57,
    route32x58,
    route32x59,
    route32x60,
    route32x61,
    route32x62,
    route32x63,
    route32x64,
    route32x65,by simp⟩

#print axioms routeTable32_valid
end
end KiwiLean.S0047.FiniteCore
