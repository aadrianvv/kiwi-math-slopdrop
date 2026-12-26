import KiwiLean.S0047.FiniteRouteAtoms27
import KiwiLean.S0047.FiniteRouteAtoms30
import KiwiLean.S0047.FiniteRouteAtoms37
import KiwiLean.S0047.FiniteRouteAtoms46

/-! Column patterns restored from earlier source degrees at degree 46. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem routeMove46x0 : ([9,7,6,5,4,3,2,1,1]++[3,1]).Perm [11,8,7,5,4,3,2,1,1] ∨ ShortTurn ([9,7,6,5,4,3,2,1,1]++[3,1]) [11,8,7,5,4,3,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove46x1 : ([11,8,7,5,4,3,2,1,1]++[3,1]).Perm [11,8,7,5,4,3,3,2,1,1,1] ∨ ShortTurn ([11,8,7,5,4,3,2,1,1]++[3,1]) [11,8,7,5,4,3,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route46x0 : Reach 36 [2,2,2,2] := by
  have H0 := Route.step (v:=[11,8,7,5,4,3,2,1,1]) (y:=[2,2]) (Route.start 28)
    routeAtom31x22 routeMove46x0 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[2,2,2,2]) H0
    routeAtom31x22 routeMove46x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x1 : Reach 36 [3,2,2,1] := by
  have H0 := Route.step (v:=[11,8,7,5,4,3,2,1,1]) (y:=[2,2]) (Route.start 28)
    routeAtom31x22 routeMove46x0 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[3,2,2,1]) H0
    routeAtom31x31 routeMove46x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x2 : Reach 36 [3,3,1,1] := by
  have H0 := Route.step (v:=[11,8,7,5,4,3,2,1,1]) (y:=[3,1]) (Route.start 28)
    routeAtom31x31 routeMove46x0 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[3,3,1,1]) H0
    routeAtom31x31 routeMove46x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove46x2 : ([9,6,5,4,3,2,1,1,1]++[4,3]).Perm [11,8,7,5,3,2,1,1,1] ∨ ShortTurn ([9,6,5,4,3,2,1,1,1]++[4,3]) [11,8,7,5,3,2,1,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove46x3 : ([11,8,7,5,3,2,1,1,1]++[4,3]).Perm [11,8,7,5,4,3,3,2,1,1,1] ∨ ShortTurn ([11,8,7,5,3,2,1,1,1]++[4,3]) [11,8,7,5,4,3,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route46x3 : Reach 36 [4,4,3,3] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1,1,1]) (y:=[4,3]) (Route.start 22)
    routeAtom43x43 routeMove46x2 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[4,4,3,3]) H0
    routeAtom43x43 routeMove46x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove46x4 : ([8,6,5,4,3,2,1,1]++[4,3,1]).Perm [11,8,7,5,3,2,1,1] ∨ ShortTurn ([8,6,5,4,3,2,1,1]++[4,3,1]) [11,8,7,5,3,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove46x5 : ([11,8,7,5,3,2,1,1]++[4,3,1]).Perm [11,8,7,5,4,3,3,2,1,1,1] ∨ ShortTurn ([11,8,7,5,3,2,1,1]++[4,3,1]) [11,8,7,5,4,3,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route46x4 : Reach 36 [4,4,4,4] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1,1]) (y:=[4,4]) (Route.start 20)
    routeAtom431x44 routeMove46x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[4,4,4,4]) H0
    routeAtom431x44 routeMove46x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x5 : Reach 36 [5,4,4,3] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1,1]) (y:=[4,4]) (Route.start 20)
    routeAtom431x44 routeMove46x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[5,4,4,3]) H0
    routeAtom431x53 routeMove46x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x6 : Reach 36 [5,5,3,3] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1,1]) (y:=[5,3]) (Route.start 20)
    routeAtom431x53 routeMove46x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[5,5,3,3]) H0
    routeAtom431x53 routeMove46x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove46x6 : ([8,6,5,4,3,2,1,1]++[5,3,1]).Perm [11,8,7,5,4,2,1,1] ∨ ShortTurn ([8,6,5,4,3,2,1,1]++[5,3,1]) [11,8,7,5,4,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove46x7 : ([11,8,7,5,4,2,1,1]++[3,3,1]).Perm [11,8,7,5,4,3,3,2,1,1,1] ∨ ShortTurn ([11,8,7,5,4,2,1,1]++[3,3,1]) [11,8,7,5,4,3,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route46x7 : Reach 36 [5,5,4,2] := by
  have H0 := Route.step (v:=[11,8,7,5,4,2,1,1]) (y:=[5,4]) (Route.start 20)
    routeAtom531x54 routeMove46x6 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[5,5,4,2]) H0
    routeAtom331x52 routeMove46x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x8 : Reach 36 [6,4,3,3] := by
  have H0 := Route.step (v:=[11,8,7,5,4,2,1,1]) (y:=[6,3]) (Route.start 20)
    routeAtom531x63 routeMove46x6 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[6,4,3,3]) H0
    routeAtom331x43 routeMove46x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x9 : Reach 36 [6,4,4,2] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1,1]) (y:=[4,4]) (Route.start 20)
    routeAtom431x44 routeMove46x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[6,4,4,2]) H0
    routeAtom431x62 routeMove46x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x10 : Reach 36 [6,5,3,2] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1,1]) (y:=[5,3]) (Route.start 20)
    routeAtom431x53 routeMove46x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[6,5,3,2]) H0
    routeAtom431x62 routeMove46x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x11 : Reach 36 [6,5,4,1] := by
  have H0 := Route.step (v:=[11,8,7,5,4,2,1,1]) (y:=[5,4]) (Route.start 20)
    routeAtom531x54 routeMove46x6 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[6,5,4,1]) H0
    routeAtom331x61 routeMove46x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x12 : Reach 36 [6,6,2,2] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1,1]) (y:=[6,2]) (Route.start 20)
    routeAtom431x62 routeMove46x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[6,6,2,2]) H0
    routeAtom431x62 routeMove46x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x13 : Reach 36 [6,6,3,1] := by
  have H0 := Route.step (v:=[11,8,7,5,4,2,1,1]) (y:=[6,3]) (Route.start 20)
    routeAtom531x63 routeMove46x6 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[6,6,3,1]) H0
    routeAtom331x61 routeMove46x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove46x8 : ([7,6,5,4,3,2,1]++[4,3,1,1]).Perm [11,8,7,5,3,2,1] ∨ ShortTurn ([7,6,5,4,3,2,1]++[4,3,1,1]) [11,8,7,5,3,2,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove46x9 : ([11,8,7,5,3,2,1]++[4,3,1,1]).Perm [11,8,7,5,4,3,3,2,1,1,1] ∨ ShortTurn ([11,8,7,5,3,2,1]++[4,3,1,1]) [11,8,7,5,4,3,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route46x14 : Reach 36 [5,5,4,4] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1]) (y:=[5,4]) (Route.start 18)
    routeAtom4311x54 routeMove46x8 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[5,5,4,4]) H0
    routeAtom4311x54 routeMove46x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x15 : Reach 36 [6,5,4,3] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1]) (y:=[5,4]) (Route.start 18)
    routeAtom4311x54 routeMove46x8 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[6,5,4,3]) H0
    routeAtom4311x63 routeMove46x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x16 : Reach 36 [6,6,3,3] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1]) (y:=[6,3]) (Route.start 18)
    routeAtom4311x63 routeMove46x8 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[6,6,3,3]) H0
    routeAtom4311x63 routeMove46x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x17 : Reach 36 [7,5,4,2] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1]) (y:=[5,4]) (Route.start 18)
    routeAtom4311x54 routeMove46x8 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[7,5,4,2]) H0
    routeAtom4311x72 routeMove46x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x18 : Reach 36 [7,6,3,2] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1]) (y:=[6,3]) (Route.start 18)
    routeAtom4311x63 routeMove46x8 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[7,6,3,2]) H0
    routeAtom4311x72 routeMove46x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x19 : Reach 36 [7,7,2,2] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1]) (y:=[7,2]) (Route.start 18)
    routeAtom4311x72 routeMove46x8 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[7,7,2,2]) H0
    routeAtom4311x72 routeMove46x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x20 : Reach 36 [8,5,4,1] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1]) (y:=[5,4]) (Route.start 18)
    routeAtom4311x54 routeMove46x8 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[8,5,4,1]) H0
    routeAtom4311x81 routeMove46x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x21 : Reach 36 [8,6,3,1] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1]) (y:=[6,3]) (Route.start 18)
    routeAtom4311x63 routeMove46x8 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[8,6,3,1]) H0
    routeAtom4311x81 routeMove46x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x22 : Reach 36 [8,7,2,1] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1]) (y:=[7,2]) (Route.start 18)
    routeAtom4311x72 routeMove46x8 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[8,7,2,1]) H0
    routeAtom4311x81 routeMove46x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x23 : Reach 36 [8,8,1,1] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1]) (y:=[8,1]) (Route.start 18)
    routeAtom4311x81 routeMove46x8 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[8,8,1,1]) H0
    routeAtom4311x81 routeMove46x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x24 : Reach 36 [2,2,2,1,1] := by
  have H0 := Route.step (v:=[11,8,7,5,4,3,2,1,1]) (y:=[2,2]) (Route.start 28)
    routeAtom31x22 routeMove46x0 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[2,2,2,1,1]) H0
    routeAtom31x211 routeMove46x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x25 : Reach 36 [3,2,1,1,1] := by
  have H0 := Route.step (v:=[11,8,7,5,4,3,2,1,1]) (y:=[3,1]) (Route.start 28)
    routeAtom31x31 routeMove46x0 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[3,2,1,1,1]) H0
    routeAtom31x211 routeMove46x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove46x10 : ([9,6,5,4,3,2,1,1,1]++[5,3]).Perm [11,8,7,5,4,2,1,1,1] ∨ ShortTurn ([9,6,5,4,3,2,1,1,1]++[5,3]) [11,8,7,5,4,2,1,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove46x11 : ([11,8,7,5,4,2,1,1,1]++[3,3]).Perm [11,8,7,5,4,3,3,2,1,1,1] ∨ ShortTurn ([11,8,7,5,4,2,1,1,1]++[3,3]) [11,8,7,5,4,3,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route46x26 : Reach 36 [3,3,3,3,2] := by
  have H0 := Route.step (v:=[11,8,7,5,4,2,1,1,1]) (y:=[3,3,2]) (Route.start 22)
    routeAtom53x332 routeMove46x10 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[3,3,3,3,2]) H0
    routeAtom33x33 routeMove46x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x27 : Reach 36 [4,3,3,2,2] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1,1,1]) (y:=[4,3]) (Route.start 22)
    routeAtom43x43 routeMove46x2 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[4,3,3,2,2]) H0
    routeAtom43x322 routeMove46x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x28 : Reach 36 [4,3,3,3,1] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1,1,1]) (y:=[4,3]) (Route.start 22)
    routeAtom43x43 routeMove46x2 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[4,3,3,3,1]) H0
    routeAtom43x331 routeMove46x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x29 : Reach 36 [4,4,3,2,1] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1,1,1]) (y:=[4,3]) (Route.start 22)
    routeAtom43x43 routeMove46x2 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[4,4,3,2,1]) H0
    routeAtom43x421 routeMove46x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x30 : Reach 36 [4,3,3,3,3] := by
  have H0 := Route.step (v:=[11,8,7,5,4,2,1,1]) (y:=[3,3,3]) (Route.start 20)
    routeAtom531x333 routeMove46x6 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[4,3,3,3,3]) H0
    routeAtom331x43 routeMove46x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x31 : Reach 36 [4,4,4,2,2] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1,1]) (y:=[4,4]) (Route.start 20)
    routeAtom431x44 routeMove46x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[4,4,4,2,2]) H0
    routeAtom431x422 routeMove46x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x32 : Reach 36 [5,3,3,3,2] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1,1]) (y:=[5,3]) (Route.start 20)
    routeAtom431x53 routeMove46x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[5,3,3,3,2]) H0
    routeAtom431x332 routeMove46x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x33 : Reach 36 [5,4,3,2,2] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1,1]) (y:=[5,3]) (Route.start 20)
    routeAtom431x53 routeMove46x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[5,4,3,2,2]) H0
    routeAtom431x422 routeMove46x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x34 : Reach 36 [5,4,3,3,1] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1,1]) (y:=[5,3]) (Route.start 20)
    routeAtom431x53 routeMove46x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[5,4,3,3,1]) H0
    routeAtom431x431 routeMove46x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x35 : Reach 36 [5,4,4,2,1] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1,1]) (y:=[4,4]) (Route.start 20)
    routeAtom431x44 routeMove46x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[5,4,4,2,1]) H0
    routeAtom431x521 routeMove46x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x36 : Reach 36 [5,5,2,2,2] := by
  have H0 := Route.step (v:=[11,8,7,5,4,2,1,1]) (y:=[5,2,2]) (Route.start 20)
    routeAtom531x522 routeMove46x6 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[5,5,2,2,2]) H0
    routeAtom331x52 routeMove46x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x37 : Reach 36 [5,5,3,2,1] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1,1]) (y:=[5,3]) (Route.start 20)
    routeAtom431x53 routeMove46x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[5,5,3,2,1]) H0
    routeAtom431x521 routeMove46x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x38 : Reach 36 [5,5,4,1,1] := by
  have H0 := Route.step (v:=[11,8,7,5,4,2,1,1]) (y:=[5,4]) (Route.start 20)
    routeAtom531x54 routeMove46x6 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[5,5,4,1,1]) H0
    routeAtom331x511 routeMove46x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x39 : Reach 36 [6,3,3,2,2] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1,1]) (y:=[6,2]) (Route.start 20)
    routeAtom431x62 routeMove46x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[6,3,3,2,2]) H0
    routeAtom431x332 routeMove46x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x40 : Reach 36 [6,3,3,3,1] := by
  have H0 := Route.step (v:=[11,8,7,5,4,2,1,1]) (y:=[6,3]) (Route.start 20)
    routeAtom531x63 routeMove46x6 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[6,3,3,3,1]) H0
    routeAtom331x331 routeMove46x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x41 : Reach 36 [6,4,2,2,2] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1,1]) (y:=[6,2]) (Route.start 20)
    routeAtom431x62 routeMove46x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[6,4,2,2,2]) H0
    routeAtom431x422 routeMove46x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x42 : Reach 36 [6,4,3,2,1] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1,1]) (y:=[6,2]) (Route.start 20)
    routeAtom431x62 routeMove46x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[6,4,3,2,1]) H0
    routeAtom431x431 routeMove46x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x43 : Reach 36 [6,4,4,1,1] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1,1]) (y:=[4,4]) (Route.start 20)
    routeAtom431x44 routeMove46x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[6,4,4,1,1]) H0
    routeAtom431x611 routeMove46x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x44 : Reach 36 [6,5,2,2,1] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1,1]) (y:=[6,2]) (Route.start 20)
    routeAtom431x62 routeMove46x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[6,5,2,2,1]) H0
    routeAtom431x521 routeMove46x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x45 : Reach 36 [6,5,3,1,1] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1,1]) (y:=[5,3]) (Route.start 20)
    routeAtom431x53 routeMove46x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[6,5,3,1,1]) H0
    routeAtom431x611 routeMove46x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x46 : Reach 36 [6,6,2,1,1] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1,1]) (y:=[6,2]) (Route.start 20)
    routeAtom431x62 routeMove46x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[6,6,2,1,1]) H0
    routeAtom431x611 routeMove46x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x47 : Reach 36 [5,4,3,3,3] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1]) (y:=[5,4]) (Route.start 18)
    routeAtom4311x54 routeMove46x8 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[5,4,3,3,3]) H0
    routeAtom4311x333 routeMove46x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x48 : Reach 36 [6,3,3,3,3] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1]) (y:=[6,3]) (Route.start 18)
    routeAtom4311x63 routeMove46x8 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[6,3,3,3,3]) H0
    routeAtom4311x333 routeMove46x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x49 : Reach 36 [7,3,3,3,2] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1]) (y:=[7,2]) (Route.start 18)
    routeAtom4311x72 routeMove46x8 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[7,3,3,3,2]) H0
    routeAtom4311x333 routeMove46x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x50 : Reach 36 [7,4,3,2,2] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1]) (y:=[7,2]) (Route.start 18)
    routeAtom4311x72 routeMove46x8 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[7,4,3,2,2]) H0
    routeAtom4311x432 routeMove46x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x51 : Reach 36 [7,4,4,2,1] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1]) (y:=[7,2]) (Route.start 18)
    routeAtom4311x72 routeMove46x8 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[7,4,4,2,1]) H0
    routeAtom4311x441 routeMove46x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x52 : Reach 36 [7,5,2,2,2] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1]) (y:=[7,2]) (Route.start 18)
    routeAtom4311x72 routeMove46x8 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[7,5,2,2,2]) H0
    routeAtom4311x522 routeMove46x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x53 : Reach 36 [7,5,3,2,1] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1]) (y:=[7,2]) (Route.start 18)
    routeAtom4311x72 routeMove46x8 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[7,5,3,2,1]) H0
    routeAtom4311x531 routeMove46x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x54 : Reach 36 [7,5,4,1,1] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1]) (y:=[5,4]) (Route.start 18)
    routeAtom4311x54 routeMove46x8 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[7,5,4,1,1]) H0
    routeAtom4311x711 routeMove46x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x55 : Reach 36 [7,6,2,2,1] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1]) (y:=[7,2]) (Route.start 18)
    routeAtom4311x72 routeMove46x8 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[7,6,2,2,1]) H0
    routeAtom4311x621 routeMove46x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x56 : Reach 36 [7,6,3,1,1] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1]) (y:=[6,3]) (Route.start 18)
    routeAtom4311x63 routeMove46x8 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[7,6,3,1,1]) H0
    routeAtom4311x711 routeMove46x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x57 : Reach 36 [7,7,2,1,1] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1]) (y:=[7,2]) (Route.start 18)
    routeAtom4311x72 routeMove46x8 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[7,7,2,1,1]) H0
    routeAtom4311x711 routeMove46x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x58 : Reach 36 [8,3,3,3,1] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1]) (y:=[8,1]) (Route.start 18)
    routeAtom4311x81 routeMove46x8 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[8,3,3,3,1]) H0
    routeAtom4311x333 routeMove46x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x59 : Reach 36 [8,4,3,2,1] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1]) (y:=[8,1]) (Route.start 18)
    routeAtom4311x81 routeMove46x8 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[8,4,3,2,1]) H0
    routeAtom4311x432 routeMove46x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x60 : Reach 36 [8,4,4,1,1] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1]) (y:=[8,1]) (Route.start 18)
    routeAtom4311x81 routeMove46x8 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[8,4,4,1,1]) H0
    routeAtom4311x441 routeMove46x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x61 : Reach 36 [8,5,2,2,1] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1]) (y:=[8,1]) (Route.start 18)
    routeAtom4311x81 routeMove46x8 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[8,5,2,2,1]) H0
    routeAtom4311x522 routeMove46x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x62 : Reach 36 [8,5,3,1,1] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1]) (y:=[8,1]) (Route.start 18)
    routeAtom4311x81 routeMove46x8 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[8,5,3,1,1]) H0
    routeAtom4311x531 routeMove46x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x63 : Reach 36 [8,6,2,1,1] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1]) (y:=[8,1]) (Route.start 18)
    routeAtom4311x81 routeMove46x8 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[8,6,2,1,1]) H0
    routeAtom4311x621 routeMove46x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x64 : Reach 36 [8,7,1,1,1] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1]) (y:=[8,1]) (Route.start 18)
    routeAtom4311x81 routeMove46x8 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[8,7,1,1,1]) H0
    routeAtom4311x711 routeMove46x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove46x12 : ([10,7,6,5,4,3,2,1,1,1]++[3]).Perm [11,8,7,5,4,3,2,1,1,1] ∨ ShortTurn ([10,7,6,5,4,3,2,1,1,1]++[3]) [11,8,7,5,4,3,2,1,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove46x13 : ([11,8,7,5,4,3,2,1,1,1]++[3]).Perm [11,8,7,5,4,3,3,2,1,1,1] ∨ ShortTurn ([11,8,7,5,4,3,2,1,1,1]++[3]) [11,8,7,5,4,3,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route46x65 : Reach 36 [1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[11,8,7,5,4,3,2,1,1,1]) (y:=[1,1,1]) (Route.start 30)
    routeAtom3x111 routeMove46x12 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[1,1,1,1,1,1]) H0
    routeAtom3x111 routeMove46x13 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x66 : Reach 36 [2,2,1,1,1,1] := by
  have H0 := Route.step (v:=[11,8,7,5,4,3,2,1,1]) (y:=[2,2]) (Route.start 28)
    routeAtom31x22 routeMove46x0 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[2,2,1,1,1,1]) H0
    routeAtom31x1111 routeMove46x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x67 : Reach 36 [3,1,1,1,1,1] := by
  have H0 := Route.step (v:=[11,8,7,5,4,3,2,1,1]) (y:=[3,1]) (Route.start 28)
    routeAtom31x31 routeMove46x0 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[3,1,1,1,1,1]) H0
    routeAtom31x1111 routeMove46x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x68 : Reach 36 [4,4,2,2,1,1] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1,1,1]) (y:=[4,2,1]) (Route.start 22)
    routeAtom43x421 routeMove46x2 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[4,4,2,2,1,1]) H0
    routeAtom43x421 routeMove46x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x69 : Reach 36 [4,4,3,1,1,1] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1,1,1]) (y:=[4,3]) (Route.start 22)
    routeAtom43x43 routeMove46x2 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[4,4,3,1,1,1]) H0
    routeAtom43x4111 routeMove46x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x70 : Reach 36 [5,4,2,2,2,1] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1,1]) (y:=[4,2,2]) (Route.start 20)
    routeAtom431x422 routeMove46x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[5,4,2,2,2,1]) H0
    routeAtom431x521 routeMove46x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x71 : Reach 36 [5,4,3,2,1,1] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1,1]) (y:=[5,3]) (Route.start 20)
    routeAtom431x53 routeMove46x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[5,4,3,2,1,1]) H0
    routeAtom431x4211 routeMove46x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x72 : Reach 36 [5,4,4,1,1,1] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1,1]) (y:=[4,4]) (Route.start 20)
    routeAtom431x44 routeMove46x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[5,4,4,1,1,1]) H0
    routeAtom431x5111 routeMove46x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x73 : Reach 36 [5,5,2,2,1,1] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1,1]) (y:=[5,2,1]) (Route.start 20)
    routeAtom431x521 routeMove46x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[5,5,2,2,1,1]) H0
    routeAtom431x521 routeMove46x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x74 : Reach 36 [5,5,3,1,1,1] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1,1]) (y:=[5,3]) (Route.start 20)
    routeAtom431x53 routeMove46x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[5,5,3,1,1,1]) H0
    routeAtom431x5111 routeMove46x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x75 : Reach 36 [6,4,2,2,1,1] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1,1]) (y:=[6,2]) (Route.start 20)
    routeAtom431x62 routeMove46x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[6,4,2,2,1,1]) H0
    routeAtom431x4211 routeMove46x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x76 : Reach 36 [6,4,3,1,1,1] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1,1]) (y:=[6,1,1]) (Route.start 20)
    routeAtom431x611 routeMove46x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[6,4,3,1,1,1]) H0
    routeAtom431x431 routeMove46x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x77 : Reach 36 [6,5,2,1,1,1] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1,1]) (y:=[6,2]) (Route.start 20)
    routeAtom431x62 routeMove46x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[6,5,2,1,1,1]) H0
    routeAtom431x5111 routeMove46x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x78 : Reach 36 [6,6,1,1,1,1] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1,1]) (y:=[6,1,1]) (Route.start 20)
    routeAtom431x611 routeMove46x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[6,6,1,1,1,1]) H0
    routeAtom431x611 routeMove46x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x79 : Reach 36 [7,4,2,2,2,1] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1]) (y:=[7,2]) (Route.start 18)
    routeAtom4311x72 routeMove46x8 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[7,4,2,2,2,1]) H0
    routeAtom4311x4221 routeMove46x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x80 : Reach 36 [7,4,3,2,1,1] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1]) (y:=[7,2]) (Route.start 18)
    routeAtom4311x72 routeMove46x8 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[7,4,3,2,1,1]) H0
    routeAtom4311x4311 routeMove46x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x81 : Reach 36 [7,4,4,1,1,1] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1]) (y:=[7,1,1]) (Route.start 18)
    routeAtom4311x711 routeMove46x8 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[7,4,4,1,1,1]) H0
    routeAtom4311x441 routeMove46x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x82 : Reach 36 [7,5,2,2,1,1] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1]) (y:=[7,2]) (Route.start 18)
    routeAtom4311x72 routeMove46x8 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[7,5,2,2,1,1]) H0
    routeAtom4311x5211 routeMove46x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x83 : Reach 36 [7,5,3,1,1,1] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1]) (y:=[7,1,1]) (Route.start 18)
    routeAtom4311x711 routeMove46x8 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[7,5,3,1,1,1]) H0
    routeAtom4311x531 routeMove46x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x84 : Reach 36 [7,6,2,1,1,1] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1]) (y:=[7,2]) (Route.start 18)
    routeAtom4311x72 routeMove46x8 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[7,6,2,1,1,1]) H0
    routeAtom4311x6111 routeMove46x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x85 : Reach 36 [7,7,1,1,1,1] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1]) (y:=[7,1,1]) (Route.start 18)
    routeAtom4311x711 routeMove46x8 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[7,7,1,1,1,1]) H0
    routeAtom4311x711 routeMove46x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x86 : Reach 36 [8,4,2,2,1,1] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1]) (y:=[8,1]) (Route.start 18)
    routeAtom4311x81 routeMove46x8 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[8,4,2,2,1,1]) H0
    routeAtom4311x4221 routeMove46x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x87 : Reach 36 [8,4,3,1,1,1] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1]) (y:=[8,1]) (Route.start 18)
    routeAtom4311x81 routeMove46x8 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[8,4,3,1,1,1]) H0
    routeAtom4311x4311 routeMove46x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x88 : Reach 36 [8,5,2,1,1,1] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1]) (y:=[8,1]) (Route.start 18)
    routeAtom4311x81 routeMove46x8 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[8,5,2,1,1,1]) H0
    routeAtom4311x5211 routeMove46x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x89 : Reach 36 [8,6,1,1,1,1] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1]) (y:=[8,1]) (Route.start 18)
    routeAtom4311x81 routeMove46x8 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[8,6,1,1,1,1]) H0
    routeAtom4311x6111 routeMove46x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x90 : Reach 36 [4,4,2,1,1,1,1] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1,1,1]) (y:=[4,2,1]) (Route.start 22)
    routeAtom43x421 routeMove46x2 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[4,4,2,1,1,1,1]) H0
    routeAtom43x4111 routeMove46x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x91 : Reach 36 [5,4,2,2,1,1,1] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1,1]) (y:=[4,2,2]) (Route.start 20)
    routeAtom431x422 routeMove46x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[5,4,2,2,1,1,1]) H0
    routeAtom431x5111 routeMove46x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x92 : Reach 36 [5,4,3,1,1,1,1] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1,1]) (y:=[5,3]) (Route.start 20)
    routeAtom431x53 routeMove46x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[5,4,3,1,1,1,1]) H0
    routeAtom431x41111 routeMove46x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x93 : Reach 36 [5,5,2,1,1,1,1] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1,1]) (y:=[5,2,1]) (Route.start 20)
    routeAtom431x521 routeMove46x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[5,5,2,1,1,1,1]) H0
    routeAtom431x5111 routeMove46x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x94 : Reach 36 [6,4,2,1,1,1,1] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1,1]) (y:=[6,2]) (Route.start 20)
    routeAtom431x62 routeMove46x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[6,4,2,1,1,1,1]) H0
    routeAtom431x41111 routeMove46x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x95 : Reach 36 [6,5,1,1,1,1,1] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1,1]) (y:=[6,1,1]) (Route.start 20)
    routeAtom431x611 routeMove46x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[6,5,1,1,1,1,1]) H0
    routeAtom431x5111 routeMove46x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x96 : Reach 36 [7,4,2,2,1,1,1] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1]) (y:=[7,2]) (Route.start 18)
    routeAtom4311x72 routeMove46x8 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[7,4,2,2,1,1,1]) H0
    routeAtom4311x42111 routeMove46x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x97 : Reach 36 [7,4,3,1,1,1,1] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1]) (y:=[7,1,1]) (Route.start 18)
    routeAtom4311x711 routeMove46x8 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[7,4,3,1,1,1,1]) H0
    routeAtom4311x4311 routeMove46x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x98 : Reach 36 [7,5,2,1,1,1,1] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1]) (y:=[7,2]) (Route.start 18)
    routeAtom4311x72 routeMove46x8 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[7,5,2,1,1,1,1]) H0
    routeAtom4311x51111 routeMove46x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x99 : Reach 36 [7,6,1,1,1,1,1] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1]) (y:=[7,1,1]) (Route.start 18)
    routeAtom4311x711 routeMove46x8 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[7,6,1,1,1,1,1]) H0
    routeAtom4311x6111 routeMove46x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x100 : Reach 36 [8,4,2,1,1,1,1] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1]) (y:=[8,1]) (Route.start 18)
    routeAtom4311x81 routeMove46x8 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[8,4,2,1,1,1,1]) H0
    routeAtom4311x42111 routeMove46x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x101 : Reach 36 [8,5,1,1,1,1,1] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1]) (y:=[8,1]) (Route.start 18)
    routeAtom4311x81 routeMove46x8 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[8,5,1,1,1,1,1]) H0
    routeAtom4311x51111 routeMove46x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove46x14 : ([8,5,4,3,2,1,1,1]++[3,3,3]).Perm [11,8,7,3,2,1,1,1] ∨ ShortTurn ([8,5,4,3,2,1,1,1]++[3,3,3]) [11,8,7,3,2,1,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove46x15 : ([11,8,7,3,2,1,1,1]++[5,4]).Perm [11,8,7,5,4,3,2,1,1,1] ∨ ShortTurn ([11,8,7,3,2,1,1,1]++[5,4]) [11,8,7,5,4,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route46x102 : Reach 36 [9,4,4,1,1,1,1] := by
  have H0 := Route.step (v:=[11,8,7,3,2,1,1,1]) (y:=[9]) (Route.start 15)
    routeAtom333x9 routeMove46x14 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,2,1,1,1]) (y:=[9,4,4,1]) H0
    routeAtom54x441 routeMove46x15 (by decide +kernel)
  have H2 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[9,4,4,1,1,1,1]) H1
    routeAtom3x111 routeMove46x13 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem routeMove46x16 : ([7,5,4,4,2,1,1]++[3,3,3]).Perm [10,8,7,4,2,1,1] ∨ ShortTurn ([7,5,4,4,2,1,1]++[3,3,3]) [10,8,7,4,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove46x17 : ([10,8,7,4,2,1,1]++[5,3,1]).Perm [10,8,7,5,4,3,2,1,1,1] ∨ ShortTurn ([10,8,7,4,2,1,1]++[5,3,1]) [10,8,7,5,4,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem routeMove46x18 : ([10,8,7,5,4,3,2,1,1,1]++[3]).Perm [11,8,7,5,4,3,3,2,1,1] ∨ ShortTurn ([10,8,7,5,4,3,2,1,1,1]++[3]) [11,8,7,5,4,3,3,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove46x19 : ([11,8,7,5,4,3,3,2,1,1]++[1]).Perm [11,8,7,5,4,3,3,2,1,1,1] ∨ ShortTurn ([11,8,7,5,4,3,3,2,1,1]++[1]) [11,8,7,5,4,3,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route46x103 : Reach 36 [9,5,4,1,1,1,1] := by
  have H0 := Route.step (v:=[10,8,7,4,2,1,1]) (y:=[9]) (Route.start 14)
    routeAtom333x9 routeMove46x16 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,7,5,4,3,2,1,1,1]) (y:=[9,5,4]) H0
    routeAtom531x54 routeMove46x17 (by decide +kernel)
  have H2 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1]) (y:=[9,5,4,1,1,1]) H1
    routeAtom3x111 routeMove46x18 (by decide +kernel)
  have H3 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[9,5,4,1,1,1,1]) H2
    routeAtom1x1 routeMove46x19 (by decide +kernel)
  exact Route.reach H3 (by decide)

private theorem route46x104 : Reach 36 [9,6,3,1,1,1,1] := by
  have H0 := Route.step (v:=[10,8,7,4,2,1,1]) (y:=[9]) (Route.start 14)
    routeAtom333x9 routeMove46x16 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,7,5,4,3,2,1,1,1]) (y:=[9,6,3]) H0
    routeAtom531x63 routeMove46x17 (by decide +kernel)
  have H2 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1]) (y:=[9,6,3,1,1,1]) H1
    routeAtom3x111 routeMove46x18 (by decide +kernel)
  have H3 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[9,6,3,1,1,1,1]) H2
    routeAtom1x1 routeMove46x19 (by decide +kernel)
  exact Route.reach H3 (by decide)

private theorem routeMove46x20 : ([6,5,4,4,2,1]++[3,3,3]).Perm [9,8,7,4,2,1] ∨ ShortTurn ([6,5,4,4,2,1]++[3,3,3]) [9,8,7,4,2,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove46x21 : ([9,8,7,4,2,1]++[5,3,1]).Perm [9,8,7,5,4,3,2,1,1] ∨ ShortTurn ([9,8,7,4,2,1]++[5,3,1]) [9,8,7,5,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem routeMove46x22 : ([9,8,7,5,4,3,2,1,1]++[3,1]).Perm [11,8,7,5,4,3,3,2,1] ∨ ShortTurn ([9,8,7,5,4,3,2,1,1]++[3,1]) [11,8,7,5,4,3,3,2,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove46x23 : ([11,8,7,5,4,3,3,2,1]++[1,1]).Perm [11,8,7,5,4,3,3,2,1,1,1] ∨ ShortTurn ([11,8,7,5,4,3,3,2,1]++[1,1]) [11,8,7,5,4,3,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route46x105 : Reach 36 [9,5,4,2,2,1,1] := by
  have H0 := Route.step (v:=[9,8,7,4,2,1]) (y:=[9]) (Route.start 12)
    routeAtom333x9 routeMove46x20 (by decide +kernel)
  have H1 := Route.step (v:=[9,8,7,5,4,3,2,1,1]) (y:=[9,5,4]) H0
    routeAtom531x54 routeMove46x21 (by decide +kernel)
  have H2 := Route.step (v:=[11,8,7,5,4,3,3,2,1]) (y:=[9,5,4,2,2]) H1
    routeAtom31x22 routeMove46x22 (by decide +kernel)
  have H3 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[9,5,4,2,2,1,1]) H2
    routeAtom11x11 routeMove46x23 (by decide +kernel)
  exact Route.reach H3 (by decide)

private theorem route46x106 : Reach 36 [9,5,4,3,1,1,1] := by
  have H0 := Route.step (v:=[9,8,7,4,2,1]) (y:=[9]) (Route.start 12)
    routeAtom333x9 routeMove46x20 (by decide +kernel)
  have H1 := Route.step (v:=[9,8,7,5,4,3,2,1,1]) (y:=[9,5,4]) H0
    routeAtom531x54 routeMove46x21 (by decide +kernel)
  have H2 := Route.step (v:=[11,8,7,5,4,3,3,2,1]) (y:=[9,5,4,3,1]) H1
    routeAtom31x31 routeMove46x22 (by decide +kernel)
  have H3 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[9,5,4,3,1,1,1]) H2
    routeAtom11x11 routeMove46x23 (by decide +kernel)
  exact Route.reach H3 (by decide)

private theorem routeMove46x24 : ([5,4,3,2,1]++[3,3,3]).Perm [8,7,6,2,1] ∨ ShortTurn ([5,4,3,2,1]++[3,3,3]) [8,7,6,2,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove46x25 : ([8,7,6,2,1]++[4,3,1,1]).Perm [8,7,6,4,3,2,1,1,1] ∨ ShortTurn ([8,7,6,2,1]++[4,3,1,1]) [8,7,6,4,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem routeMove46x26 : ([8,7,6,4,3,2,1,1,1]++[5,3]).Perm [11,8,7,5,4,3,2,1] ∨ ShortTurn ([8,7,6,4,3,2,1,1,1]++[5,3]) [11,8,7,5,4,3,2,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove46x27 : ([11,8,7,5,4,3,2,1]++[3,1,1]).Perm [11,8,7,5,4,3,3,2,1,1,1] ∨ ShortTurn ([11,8,7,5,4,3,2,1]++[3,1,1]) [11,8,7,5,4,3,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route46x107 : Reach 36 [9,7,5,3,3,2,2] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove46x24 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,4,3,2,1,1,1]) (y:=[9,7,2]) H0
    routeAtom4311x72 routeMove46x25 (by decide +kernel)
  have H2 := Route.step (v:=[11,8,7,5,4,3,2,1]) (y:=[9,7,3,3,2,2]) H1
    routeAtom53x332 routeMove46x26 (by decide +kernel)
  have H3 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[9,7,5,3,3,2,2]) H2
    routeAtom311x5 routeMove46x27 (by decide +kernel)
  exact Route.reach H3 (by decide)

private theorem routeMove46x28 : ([5,4,3,2,1]++[3,3,3]).Perm [5,4,3,3,3,3,2,1] ∨ ShortTurn ([5,4,3,2,1]++[3,3,3]) [5,4,3,3,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem routeMove46x29 : ([5,4,3,3,3,3,2,1]++[4,1,1]).Perm [11,8,7,3,1] ∨ ShortTurn ([5,4,3,3,3,3,2,1]++[4,1,1]) [11,8,7,3,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove46x30 : ([11,8,7,3,1]++[4,2,1,1]).Perm [11,8,7,4,3,2,1,1,1] ∨ ShortTurn ([11,8,7,3,1]++[4,2,1,1]) [11,8,7,4,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem routeMove46x31 : ([11,8,7,4,3,2,1,1,1]++[5,3]).Perm [11,8,7,5,4,3,3,2,1,1,1] ∨ ShortTurn ([11,8,7,4,3,2,1,1,1]++[5,3]) [11,8,7,5,4,3,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route46x108 : Reach 36 [9,8,4,4,2,2,2] := by
  have H0 := Route.step (v:=[5,4,3,3,3,3,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove46x28 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,3,1]) (y:=[9,4,2]) H0
    routeAtom411x42 routeMove46x29 (by decide +kernel)
  have H2 := Route.step (v:=[11,8,7,4,3,2,1,1,1]) (y:=[9,8,4,2]) H1
    routeAtom4211x8 routeMove46x30 (by decide +kernel)
  have H3 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[9,8,4,4,2,2,2]) H2
    routeAtom53x422 routeMove46x31 (by decide +kernel)
  exact Route.reach H3 (by decide)

private theorem route46x109 : Reach 36 [9,8,5,3,3,2,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove46x24 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,4,3,2,1,1,1]) (y:=[9,8,1]) H0
    routeAtom4311x81 routeMove46x25 (by decide +kernel)
  have H2 := Route.step (v:=[11,8,7,5,4,3,2,1]) (y:=[9,8,3,3,2,1]) H1
    routeAtom53x332 routeMove46x26 (by decide +kernel)
  have H3 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[9,8,5,3,3,2,1]) H2
    routeAtom311x5 routeMove46x27 (by decide +kernel)
  exact Route.reach H3 (by decide)

private theorem routeMove46x32 : ([8,7,6,2,1]++[3,3,3]).Perm [8,7,6,3,3,3,2,1] ∨ ShortTurn ([8,7,6,2,1]++[3,3,3]) [8,7,6,3,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem routeMove46x33 : ([8,7,6,3,3,3,2,1]++[4,1,1]).Perm [11,8,7,4,3,3,2,1] ∨ ShortTurn ([8,7,6,3,3,3,2,1]++[4,1,1]) [11,8,7,4,3,3,2,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove46x34 : ([11,8,7,4,3,3,2,1]++[5,1,1]).Perm [11,8,7,5,4,3,3,2,1,1,1] ∨ ShortTurn ([11,8,7,4,3,3,2,1]++[5,1,1]) [11,8,7,5,4,3,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route46x110 : Reach 36 [9,9,3,3,3,3,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove46x24 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove46x32 (by decide +kernel)
  have H2 := Route.step (v:=[11,8,7,4,3,3,2,1]) (y:=[9,9,3,3]) H1
    routeAtom411x33 routeMove46x33 (by decide +kernel)
  have H3 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[9,9,3,3,3,3,1]) H2
    routeAtom511x331 routeMove46x34 (by decide +kernel)
  exact Route.reach H3 (by decide)

private theorem route46x111 : Reach 36 [9,9,4,3,3,2,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove46x24 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove46x32 (by decide +kernel)
  have H2 := Route.step (v:=[11,8,7,4,3,3,2,1]) (y:=[9,9,3,3]) H1
    routeAtom411x33 routeMove46x33 (by decide +kernel)
  have H3 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[9,9,4,3,3,2,1]) H2
    routeAtom511x421 routeMove46x34 (by decide +kernel)
  exact Route.reach H3 (by decide)

private theorem route46x112 : Reach 36 [9,9,4,4,2,2,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove46x24 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove46x32 (by decide +kernel)
  have H2 := Route.step (v:=[11,8,7,4,3,3,2,1]) (y:=[9,9,4,2]) H1
    routeAtom411x42 routeMove46x33 (by decide +kernel)
  have H3 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[9,9,4,4,2,2,1]) H2
    routeAtom511x421 routeMove46x34 (by decide +kernel)
  exact Route.reach H3 (by decide)

private theorem route46x113 : Reach 36 [9,9,5,4,2,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove46x24 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove46x32 (by decide +kernel)
  have H2 := Route.step (v:=[11,8,7,4,3,3,2,1]) (y:=[9,9,4,2]) H1
    routeAtom411x42 routeMove46x33 (by decide +kernel)
  have H3 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[9,9,5,4,2,1,1]) H2
    routeAtom511x511 routeMove46x34 (by decide +kernel)
  exact Route.reach H3 (by decide)

private theorem route46x114 : Reach 36 [9,9,5,5,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove46x24 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove46x32 (by decide +kernel)
  have H2 := Route.step (v:=[11,8,7,4,3,3,2,1]) (y:=[9,9,5,1]) H1
    routeAtom411x51 routeMove46x33 (by decide +kernel)
  have H3 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[9,9,5,5,1,1,1]) H2
    routeAtom511x511 routeMove46x34 (by decide +kernel)
  exact Route.reach H3 (by decide)

private theorem route46x115 : Reach 36 [5,4,2,1,1,1,1,1] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1,1]) (y:=[5,2,1]) (Route.start 20)
    routeAtom431x521 routeMove46x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[5,4,2,1,1,1,1,1]) H0
    routeAtom431x41111 routeMove46x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x116 : Reach 36 [7,4,2,1,1,1,1,1] := by
  have H0 := Route.step (v:=[11,8,7,5,3,2,1]) (y:=[7,2]) (Route.start 18)
    routeAtom4311x72 routeMove46x8 (by decide +kernel)
  have H1 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[7,4,2,1,1,1,1,1]) H0
    routeAtom4311x411111 routeMove46x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route46x117 : Reach 36 [9,6,2,1,1,1,1,1] := by
  have H0 := Route.step (v:=[10,8,7,4,2,1,1]) (y:=[9]) (Route.start 14)
    routeAtom333x9 routeMove46x16 (by decide +kernel)
  have H1 := Route.step (v:=[10,8,7,5,4,3,2,1,1,1]) (y:=[9,6,2,1]) H0
    routeAtom531x621 routeMove46x17 (by decide +kernel)
  have H2 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1]) (y:=[9,6,2,1,1,1,1]) H1
    routeAtom3x111 routeMove46x18 (by decide +kernel)
  have H3 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[9,6,2,1,1,1,1,1]) H2
    routeAtom1x1 routeMove46x19 (by decide +kernel)
  exact Route.reach H3 (by decide)

private theorem routeMove46x35 : ([8,7,6,2,1]++[4,3,2]).Perm [8,7,5,4,3,3,2,1] ∨ ShortTurn ([8,7,6,2,1]++[4,3,2]) [8,7,5,4,3,3,2,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove46x36 : ([8,7,5,4,3,3,2,1]++[6,1,1]).Perm [11,8,7,5,4,3,2,1] ∨ ShortTurn ([8,7,5,4,3,3,2,1]++[6,1,1]) [11,8,7,5,4,3,2,1] :=
  Or.inr (by decide +kernel)

private theorem route46x118 : Reach 36 [9,7,5,5,2,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove46x24 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,5,4,3,3,2,1]) (y:=[9,7,2]) H0
    routeAtom432x72 routeMove46x35 (by decide +kernel)
  have H2 := Route.step (v:=[11,8,7,5,4,3,2,1]) (y:=[9,7,5,2,1,1,1]) H1
    routeAtom611x5111 routeMove46x36 (by decide +kernel)
  have H3 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[9,7,5,5,2,1,1,1]) H2
    routeAtom311x5 routeMove46x27 (by decide +kernel)
  exact Route.reach H3 (by decide)

private theorem route46x119 : Reach 36 [9,8,5,5,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove46x24 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,5,4,3,3,2,1]) (y:=[9,8,1]) H0
    routeAtom432x81 routeMove46x35 (by decide +kernel)
  have H2 := Route.step (v:=[11,8,7,5,4,3,2,1]) (y:=[9,8,5,1,1,1,1]) H1
    routeAtom611x5111 routeMove46x36 (by decide +kernel)
  have H3 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[9,8,5,5,1,1,1,1]) H2
    routeAtom311x5 routeMove46x27 (by decide +kernel)
  exact Route.reach H3 (by decide)

private theorem route46x120 : Reach 36 [9,9,4,4,2,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove46x24 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove46x32 (by decide +kernel)
  have H2 := Route.step (v:=[11,8,7,4,3,3,2,1]) (y:=[9,9,4,2]) H1
    routeAtom411x42 routeMove46x33 (by decide +kernel)
  have H3 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[9,9,4,4,2,1,1,1]) H2
    routeAtom511x4111 routeMove46x34 (by decide +kernel)
  exact Route.reach H3 (by decide)

private theorem route46x121 : Reach 36 [9,7,5,5,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove46x24 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,5,4,3,3,2,1]) (y:=[9,7,1,1]) H0
    routeAtom432x711 routeMove46x35 (by decide +kernel)
  have H2 := Route.step (v:=[11,8,7,5,4,3,2,1]) (y:=[9,7,5,1,1,1,1,1]) H1
    routeAtom611x5111 routeMove46x36 (by decide +kernel)
  have H3 := Route.step (v:=[11,8,7,5,4,3,3,2,1,1,1]) (y:=[9,7,5,5,1,1,1,1,1]) H2
    routeAtom311x5 routeMove46x27 (by decide +kernel)
  exact Route.reach H3 (by decide)

def routeTable46 : List (List ℕ) := [
  [2,2,2,2],
  [3,2,2,1],
  [3,3,1,1],
  [4,4,3,3],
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
  [5,5,4,4],
  [6,5,4,3],
  [6,6,3,3],
  [7,5,4,2],
  [7,6,3,2],
  [7,7,2,2],
  [8,5,4,1],
  [8,6,3,1],
  [8,7,2,1],
  [8,8,1,1],
  [2,2,2,1,1],
  [3,2,1,1,1],
  [3,3,3,3,2],
  [4,3,3,2,2],
  [4,3,3,3,1],
  [4,4,3,2,1],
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
  [5,4,3,3,3],
  [6,3,3,3,3],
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
  [1,1,1,1,1,1],
  [2,2,1,1,1,1],
  [3,1,1,1,1,1],
  [4,4,2,2,1,1],
  [4,4,3,1,1,1],
  [5,4,2,2,2,1],
  [5,4,3,2,1,1],
  [5,4,4,1,1,1],
  [5,5,2,2,1,1],
  [5,5,3,1,1,1],
  [6,4,2,2,1,1],
  [6,4,3,1,1,1],
  [6,5,2,1,1,1],
  [6,6,1,1,1,1],
  [7,4,2,2,2,1],
  [7,4,3,2,1,1],
  [7,4,4,1,1,1],
  [7,5,2,2,1,1],
  [7,5,3,1,1,1],
  [7,6,2,1,1,1],
  [7,7,1,1,1,1],
  [8,4,2,2,1,1],
  [8,4,3,1,1,1],
  [8,5,2,1,1,1],
  [8,6,1,1,1,1],
  [4,4,2,1,1,1,1],
  [5,4,2,2,1,1,1],
  [5,4,3,1,1,1,1],
  [5,5,2,1,1,1,1],
  [6,4,2,1,1,1,1],
  [6,5,1,1,1,1,1],
  [7,4,2,2,1,1,1],
  [7,4,3,1,1,1,1],
  [7,5,2,1,1,1,1],
  [7,6,1,1,1,1,1],
  [8,4,2,1,1,1,1],
  [8,5,1,1,1,1,1],
  [9,4,4,1,1,1,1],
  [9,5,4,1,1,1,1],
  [9,6,3,1,1,1,1],
  [9,5,4,2,2,1,1],
  [9,5,4,3,1,1,1],
  [9,7,5,3,3,2,2],
  [9,8,4,4,2,2,2],
  [9,8,5,3,3,2,1],
  [9,9,3,3,3,3,1],
  [9,9,4,3,3,2,1],
  [9,9,4,4,2,2,1],
  [9,9,5,4,2,1,1],
  [9,9,5,5,1,1,1],
  [5,4,2,1,1,1,1,1],
  [7,4,2,1,1,1,1,1],
  [9,6,2,1,1,1,1,1],
  [9,7,5,5,2,1,1,1],
  [9,8,5,5,1,1,1,1],
  [9,9,4,4,2,1,1,1],
  [9,7,5,5,1,1,1,1,1]]

theorem routeTable46_valid : ∀ w ∈ routeTable46, Reach 36 w := by
  simp only [routeTable46,List.forall_mem_cons]
  exact ⟨route46x0,
    route46x1,
    route46x2,
    route46x3,
    route46x4,
    route46x5,
    route46x6,
    route46x7,
    route46x8,
    route46x9,
    route46x10,
    route46x11,
    route46x12,
    route46x13,
    route46x14,
    route46x15,
    route46x16,
    route46x17,
    route46x18,
    route46x19,
    route46x20,
    route46x21,
    route46x22,
    route46x23,
    route46x24,
    route46x25,
    route46x26,
    route46x27,
    route46x28,
    route46x29,
    route46x30,
    route46x31,
    route46x32,
    route46x33,
    route46x34,
    route46x35,
    route46x36,
    route46x37,
    route46x38,
    route46x39,
    route46x40,
    route46x41,
    route46x42,
    route46x43,
    route46x44,
    route46x45,
    route46x46,
    route46x47,
    route46x48,
    route46x49,
    route46x50,
    route46x51,
    route46x52,
    route46x53,
    route46x54,
    route46x55,
    route46x56,
    route46x57,
    route46x58,
    route46x59,
    route46x60,
    route46x61,
    route46x62,
    route46x63,
    route46x64,
    route46x65,
    route46x66,
    route46x67,
    route46x68,
    route46x69,
    route46x70,
    route46x71,
    route46x72,
    route46x73,
    route46x74,
    route46x75,
    route46x76,
    route46x77,
    route46x78,
    route46x79,
    route46x80,
    route46x81,
    route46x82,
    route46x83,
    route46x84,
    route46x85,
    route46x86,
    route46x87,
    route46x88,
    route46x89,
    route46x90,
    route46x91,
    route46x92,
    route46x93,
    route46x94,
    route46x95,
    route46x96,
    route46x97,
    route46x98,
    route46x99,
    route46x100,
    route46x101,
    route46x102,
    route46x103,
    route46x104,
    route46x105,
    route46x106,
    route46x107,
    route46x108,
    route46x109,
    route46x110,
    route46x111,
    route46x112,
    route46x113,
    route46x114,
    route46x115,
    route46x116,
    route46x117,
    route46x118,
    route46x119,
    route46x120,
    route46x121,by simp⟩

#print axioms routeTable46_valid
end
end KiwiLean.S0047.FiniteCore
