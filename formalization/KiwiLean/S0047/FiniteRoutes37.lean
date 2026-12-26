import KiwiLean.S0047.FiniteRouteAtoms27
import KiwiLean.S0047.FiniteRouteAtoms30
import KiwiLean.S0047.FiniteRouteAtoms37

/-! Column patterns restored from earlier source degrees at degree 37. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem routeMove37x0 : ([8,6,5,3,3,2,1,1]++[3,1]).Perm [10,7,6,3,3,2,1,1] ∨ ShortTurn ([8,6,5,3,3,2,1,1]++[3,1]) [10,7,6,3,3,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove37x1 : ([10,7,6,3,3,2,1,1]++[3,1]).Perm [10,7,6,3,3,3,2,1,1,1] ∨ ShortTurn ([10,7,6,3,3,2,1,1]++[3,1]) [10,7,6,3,3,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route37x0 : Reach 27 [2,2,2,2] := by
  have H0 := Route.step (v:=[10,7,6,3,3,2,1,1]) (y:=[2,2]) (Route.start 19)
    routeAtom31x22 routeMove37x0 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[2,2,2,2]) H0
    routeAtom31x22 routeMove37x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route37x1 : Reach 27 [3,2,2,1] := by
  have H0 := Route.step (v:=[10,7,6,3,3,2,1,1]) (y:=[2,2]) (Route.start 19)
    routeAtom31x22 routeMove37x0 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[3,2,2,1]) H0
    routeAtom31x31 routeMove37x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route37x2 : Reach 27 [3,3,1,1] := by
  have H0 := Route.step (v:=[10,7,6,3,3,2,1,1]) (y:=[3,1]) (Route.start 19)
    routeAtom31x31 routeMove37x0 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[3,3,1,1]) H0
    routeAtom31x31 routeMove37x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove37x2 : ([8,5,4,3,2,1,1,1]++[3,3]).Perm [10,7,6,3,2,1,1,1] ∨ ShortTurn ([8,5,4,3,2,1,1,1]++[3,3]) [10,7,6,3,2,1,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove37x3 : ([10,7,6,3,2,1,1,1]++[3,3]).Perm [10,7,6,3,3,3,2,1,1,1] ∨ ShortTurn ([10,7,6,3,2,1,1,1]++[3,3]) [10,7,6,3,3,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route37x3 : Reach 27 [3,3,3,3] := by
  have H0 := Route.step (v:=[10,7,6,3,2,1,1,1]) (y:=[3,3]) (Route.start 15)
    routeAtom33x33 routeMove37x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[3,3,3,3]) H0
    routeAtom33x33 routeMove37x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove37x4 : ([7,5,4,3,2,1,1]++[3,3,1]).Perm [10,7,6,3,2,1,1] ∨ ShortTurn ([7,5,4,3,2,1,1]++[3,3,1]) [10,7,6,3,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove37x5 : ([10,7,6,3,2,1,1]++[3,3,1]).Perm [10,7,6,3,3,3,2,1,1,1] ∨ ShortTurn ([10,7,6,3,2,1,1]++[3,3,1]) [10,7,6,3,3,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route37x4 : Reach 27 [4,4,3,3] := by
  have H0 := Route.step (v:=[10,7,6,3,2,1,1]) (y:=[4,3]) (Route.start 13)
    routeAtom331x43 routeMove37x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[4,4,3,3]) H0
    routeAtom331x43 routeMove37x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route37x5 : Reach 27 [5,4,3,2] := by
  have H0 := Route.step (v:=[10,7,6,3,2,1,1]) (y:=[4,3]) (Route.start 13)
    routeAtom331x43 routeMove37x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[5,4,3,2]) H0
    routeAtom331x52 routeMove37x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route37x6 : Reach 27 [5,5,2,2] := by
  have H0 := Route.step (v:=[10,7,6,3,2,1,1]) (y:=[5,2]) (Route.start 13)
    routeAtom331x52 routeMove37x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[5,5,2,2]) H0
    routeAtom331x52 routeMove37x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route37x7 : Reach 27 [6,4,3,1] := by
  have H0 := Route.step (v:=[10,7,6,3,2,1,1]) (y:=[4,3]) (Route.start 13)
    routeAtom331x43 routeMove37x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[6,4,3,1]) H0
    routeAtom331x61 routeMove37x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route37x8 : Reach 27 [6,5,2,1] := by
  have H0 := Route.step (v:=[10,7,6,3,2,1,1]) (y:=[5,2]) (Route.start 13)
    routeAtom331x52 routeMove37x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[6,5,2,1]) H0
    routeAtom331x61 routeMove37x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route37x9 : Reach 27 [6,6,1,1] := by
  have H0 := Route.step (v:=[10,7,6,3,2,1,1]) (y:=[6,1]) (Route.start 13)
    routeAtom331x61 routeMove37x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[6,6,1,1]) H0
    routeAtom331x61 routeMove37x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove37x6 : ([6,4,3,2,1,1]++[3,3,3]).Perm [6,4,3,3,3,3,2,1,1] ∨ ShortTurn ([6,4,3,2,1,1]++[3,3,3]) [6,4,3,3,3,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem routeMove37x7 : ([6,4,3,3,3,3,2,1,1]++[1]).Perm [10,7,6,2,1,1] ∨ ShortTurn ([6,4,3,3,3,3,2,1,1]++[1]) [10,7,6,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove37x8 : ([10,7,6,2,1,1]++[3,3,3]).Perm [10,7,6,3,3,3,2,1,1] ∨ ShortTurn ([10,7,6,2,1,1]++[3,3,3]) [10,7,6,3,3,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem routeMove37x9 : ([10,7,6,3,3,3,2,1,1]++[1]).Perm [10,7,6,3,3,3,2,1,1,1] ∨ ShortTurn ([10,7,6,3,3,3,2,1,1]++[1]) [10,7,6,3,3,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route37x10 : Reach 27 [9,9,1,1] := by
  have H0 := Route.step (v:=[6,4,3,3,3,3,2,1,1]) (y:=[9]) (Route.start 7)
    routeAtom333x9 routeMove37x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,2,1,1]) (y:=[9,1]) H0
    routeAtom1x1 routeMove37x7 (by decide +kernel)
  have H2 := Route.step (v:=[10,7,6,3,3,3,2,1,1]) (y:=[9,9,1]) H1
    routeAtom333x9 routeMove37x8 (by decide +kernel)
  have H3 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[9,9,1,1]) H2
    routeAtom1x1 routeMove37x9 (by decide +kernel)
  exact Route.reach H3 (by decide)

private theorem route37x11 : Reach 27 [2,2,2,1,1] := by
  have H0 := Route.step (v:=[10,7,6,3,3,2,1,1]) (y:=[2,2]) (Route.start 19)
    routeAtom31x22 routeMove37x0 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[2,2,2,1,1]) H0
    routeAtom31x211 routeMove37x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route37x12 : Reach 27 [3,2,1,1,1] := by
  have H0 := Route.step (v:=[10,7,6,3,3,2,1,1]) (y:=[3,1]) (Route.start 19)
    routeAtom31x31 routeMove37x0 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[3,2,1,1,1]) H0
    routeAtom31x211 routeMove37x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route37x13 : Reach 27 [4,3,3,2,2] := by
  have H0 := Route.step (v:=[10,7,6,3,2,1,1]) (y:=[4,3]) (Route.start 13)
    routeAtom331x43 routeMove37x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[4,3,3,2,2]) H0
    routeAtom331x322 routeMove37x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route37x14 : Reach 27 [4,3,3,3,1] := by
  have H0 := Route.step (v:=[10,7,6,3,2,1,1]) (y:=[4,3]) (Route.start 13)
    routeAtom331x43 routeMove37x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[4,3,3,3,1]) H0
    routeAtom331x331 routeMove37x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route37x15 : Reach 27 [4,4,3,2,1] := by
  have H0 := Route.step (v:=[10,7,6,3,2,1,1]) (y:=[4,3]) (Route.start 13)
    routeAtom331x43 routeMove37x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[4,4,3,2,1]) H0
    routeAtom331x421 routeMove37x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route37x16 : Reach 27 [5,3,2,2,2] := by
  have H0 := Route.step (v:=[10,7,6,3,2,1,1]) (y:=[5,2]) (Route.start 13)
    routeAtom331x52 routeMove37x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[5,3,2,2,2]) H0
    routeAtom331x322 routeMove37x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route37x17 : Reach 27 [5,3,3,2,1] := by
  have H0 := Route.step (v:=[10,7,6,3,2,1,1]) (y:=[5,2]) (Route.start 13)
    routeAtom331x52 routeMove37x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[5,3,3,2,1]) H0
    routeAtom331x331 routeMove37x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route37x18 : Reach 27 [5,4,2,2,1] := by
  have H0 := Route.step (v:=[10,7,6,3,2,1,1]) (y:=[5,2]) (Route.start 13)
    routeAtom331x52 routeMove37x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[5,4,2,2,1]) H0
    routeAtom331x421 routeMove37x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route37x19 : Reach 27 [5,4,3,1,1] := by
  have H0 := Route.step (v:=[10,7,6,3,2,1,1]) (y:=[4,3]) (Route.start 13)
    routeAtom331x43 routeMove37x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[5,4,3,1,1]) H0
    routeAtom331x511 routeMove37x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route37x20 : Reach 27 [5,5,2,1,1] := by
  have H0 := Route.step (v:=[10,7,6,3,2,1,1]) (y:=[5,2]) (Route.start 13)
    routeAtom331x52 routeMove37x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[5,5,2,1,1]) H0
    routeAtom331x511 routeMove37x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route37x21 : Reach 27 [6,4,2,1,1] := by
  have H0 := Route.step (v:=[10,7,6,3,2,1,1]) (y:=[6,1]) (Route.start 13)
    routeAtom331x61 routeMove37x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[6,4,2,1,1]) H0
    routeAtom331x421 routeMove37x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route37x22 : Reach 27 [6,5,1,1,1] := by
  have H0 := Route.step (v:=[10,7,6,3,2,1,1]) (y:=[6,1]) (Route.start 13)
    routeAtom331x61 routeMove37x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[6,5,1,1,1]) H0
    routeAtom331x511 routeMove37x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove37x10 : ([7,5,2,2,2,1,1]++[5,2,1]).Perm [10,7,3,3,3,1,1] ∨ ShortTurn ([7,5,2,2,2,1,1]++[5,2,1]) [10,7,3,3,3,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove37x11 : ([10,7,3,3,3,1,1]++[6,2,1]).Perm [10,7,6,3,3,3,2,1,1,1] ∨ ShortTurn ([10,7,3,3,3,1,1]++[6,2,1]) [10,7,6,3,3,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route37x23 : Reach 27 [4,4,4,3,2] := by
  have H0 := Route.step (v:=[10,7,3,3,3,1,1]) (y:=[4,4]) (Route.start 10)
    routeAtom521x44 routeMove37x10 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[4,4,4,3,2]) H0
    routeAtom621x432 routeMove37x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route37x24 : Reach 27 [4,4,4,4,1] := by
  have H0 := Route.step (v:=[10,7,3,3,3,1,1]) (y:=[4,4]) (Route.start 10)
    routeAtom521x44 routeMove37x10 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[4,4,4,4,1]) H0
    routeAtom621x441 routeMove37x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route37x25 : Reach 27 [5,4,4,2,2] := by
  have H0 := Route.step (v:=[10,7,3,3,3,1,1]) (y:=[4,4]) (Route.start 10)
    routeAtom521x44 routeMove37x10 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[5,4,4,2,2]) H0
    routeAtom621x522 routeMove37x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route37x26 : Reach 27 [5,4,4,3,1] := by
  have H0 := Route.step (v:=[10,7,3,3,3,1,1]) (y:=[4,4]) (Route.start 10)
    routeAtom521x44 routeMove37x10 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[5,4,4,3,1]) H0
    routeAtom621x531 routeMove37x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route37x27 : Reach 27 [5,5,3,3,1] := by
  have H0 := Route.step (v:=[10,7,3,3,3,1,1]) (y:=[5,3]) (Route.start 10)
    routeAtom521x53 routeMove37x10 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[5,5,3,3,1]) H0
    routeAtom621x531 routeMove37x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route37x28 : Reach 27 [9,6,3,1,1] := by
  have H0 := Route.step (v:=[6,4,3,3,3,3,2,1,1]) (y:=[9]) (Route.start 7)
    routeAtom333x9 routeMove37x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,2,1,1]) (y:=[9,1]) H0
    routeAtom1x1 routeMove37x7 (by decide +kernel)
  have H2 := Route.step (v:=[10,7,6,3,3,3,2,1,1]) (y:=[9,6,3,1]) H1
    routeAtom333x63 routeMove37x8 (by decide +kernel)
  have H3 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[9,6,3,1,1]) H2
    routeAtom1x1 routeMove37x9 (by decide +kernel)
  exact Route.reach H3 (by decide)

private theorem route37x29 : Reach 27 [9,7,2,1,1] := by
  have H0 := Route.step (v:=[6,4,3,3,3,3,2,1,1]) (y:=[9]) (Route.start 7)
    routeAtom333x9 routeMove37x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,2,1,1]) (y:=[9,1]) H0
    routeAtom1x1 routeMove37x7 (by decide +kernel)
  have H2 := Route.step (v:=[10,7,6,3,3,3,2,1,1]) (y:=[9,7,2,1]) H1
    routeAtom333x72 routeMove37x8 (by decide +kernel)
  have H3 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[9,7,2,1,1]) H2
    routeAtom1x1 routeMove37x9 (by decide +kernel)
  exact Route.reach H3 (by decide)

private theorem routeMove37x12 : ([9,6,5,3,3,2,1,1,1]++[3]).Perm [10,7,6,3,3,2,1,1,1] ∨ ShortTurn ([9,6,5,3,3,2,1,1,1]++[3]) [10,7,6,3,3,2,1,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove37x13 : ([10,7,6,3,3,2,1,1,1]++[3]).Perm [10,7,6,3,3,3,2,1,1,1] ∨ ShortTurn ([10,7,6,3,3,2,1,1,1]++[3]) [10,7,6,3,3,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route37x30 : Reach 27 [1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[10,7,6,3,3,2,1,1,1]) (y:=[1,1,1]) (Route.start 21)
    routeAtom3x111 routeMove37x12 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[1,1,1,1,1,1]) H0
    routeAtom3x111 routeMove37x13 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route37x31 : Reach 27 [2,2,1,1,1,1] := by
  have H0 := Route.step (v:=[10,7,6,3,3,2,1,1]) (y:=[2,2]) (Route.start 19)
    routeAtom31x22 routeMove37x0 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[2,2,1,1,1,1]) H0
    routeAtom31x1111 routeMove37x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route37x32 : Reach 27 [3,1,1,1,1,1] := by
  have H0 := Route.step (v:=[10,7,6,3,3,2,1,1]) (y:=[3,1]) (Route.start 19)
    routeAtom31x31 routeMove37x0 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[3,1,1,1,1,1]) H0
    routeAtom31x1111 routeMove37x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route37x33 : Reach 27 [4,4,1,1,1,1] := by
  have H0 := Route.step (v:=[10,7,6,3,2,1,1,1]) (y:=[4,1,1]) (Route.start 15)
    routeAtom33x411 routeMove37x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[4,4,1,1,1,1]) H0
    routeAtom33x411 routeMove37x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route37x34 : Reach 27 [4,4,2,2,1,1] := by
  have H0 := Route.step (v:=[10,7,6,3,2,1,1]) (y:=[4,2,1]) (Route.start 13)
    routeAtom331x421 routeMove37x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[4,4,2,2,1,1]) H0
    routeAtom331x421 routeMove37x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route37x35 : Reach 27 [4,4,3,1,1,1] := by
  have H0 := Route.step (v:=[10,7,6,3,2,1,1]) (y:=[4,3]) (Route.start 13)
    routeAtom331x43 routeMove37x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[4,4,3,1,1,1]) H0
    routeAtom331x4111 routeMove37x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route37x36 : Reach 27 [5,4,2,1,1,1] := by
  have H0 := Route.step (v:=[10,7,6,3,2,1,1]) (y:=[5,2]) (Route.start 13)
    routeAtom331x52 routeMove37x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[5,4,2,1,1,1]) H0
    routeAtom331x4111 routeMove37x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route37x37 : Reach 27 [5,5,1,1,1,1] := by
  have H0 := Route.step (v:=[10,7,6,3,2,1,1]) (y:=[5,1,1]) (Route.start 13)
    routeAtom331x511 routeMove37x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[5,5,1,1,1,1]) H0
    routeAtom331x511 routeMove37x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route37x38 : Reach 27 [6,4,1,1,1,1] := by
  have H0 := Route.step (v:=[10,7,6,3,2,1,1]) (y:=[6,1]) (Route.start 13)
    routeAtom331x61 routeMove37x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[6,4,1,1,1,1]) H0
    routeAtom331x4111 routeMove37x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route37x39 : Reach 27 [4,4,3,2,2,2] := by
  have H0 := Route.step (v:=[10,7,3,3,3,1,1]) (y:=[4,4]) (Route.start 10)
    routeAtom521x44 routeMove37x10 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[4,4,3,2,2,2]) H0
    routeAtom621x3222 routeMove37x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route37x40 : Reach 27 [4,4,4,2,2,1] := by
  have H0 := Route.step (v:=[10,7,3,3,3,1,1]) (y:=[4,4]) (Route.start 10)
    routeAtom521x44 routeMove37x10 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[4,4,4,2,2,1]) H0
    routeAtom621x4221 routeMove37x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route37x41 : Reach 27 [4,4,4,3,1,1] := by
  have H0 := Route.step (v:=[10,7,3,3,3,1,1]) (y:=[4,4]) (Route.start 10)
    routeAtom521x44 routeMove37x10 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[4,4,4,3,1,1]) H0
    routeAtom621x4311 routeMove37x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route37x42 : Reach 27 [5,4,4,2,1,1] := by
  have H0 := Route.step (v:=[10,7,3,3,3,1,1]) (y:=[4,4]) (Route.start 10)
    routeAtom521x44 routeMove37x10 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[5,4,4,2,1,1]) H0
    routeAtom621x5211 routeMove37x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route37x43 : Reach 27 [6,4,4,1,1,1] := by
  have H0 := Route.step (v:=[10,7,3,3,3,1,1]) (y:=[4,4]) (Route.start 10)
    routeAtom521x44 routeMove37x10 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[6,4,4,1,1,1]) H0
    routeAtom621x6111 routeMove37x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove37x14 : ([6,4,3,2,1,1]++[4,3]).Perm [8,6,5,3,1,1] ∨ ShortTurn ([6,4,3,2,1,1]++[4,3]) [8,6,5,3,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove37x15 : ([8,6,5,3,1,1]++[3,3,2,1]).Perm [10,7,6,3,3,2,1,1] ∨ ShortTurn ([8,6,5,3,1,1]++[3,3,2,1]) [10,7,6,3,3,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem route37x44 : Reach 27 [7,4,3,2,2,2] := by
  have H0 := Route.step (v:=[8,6,5,3,1,1]) (y:=[4,3]) (Route.start 7)
    routeAtom43x43 routeMove37x14 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,3,3,2,1,1]) (y:=[7,4,3,2]) H0
    routeAtom3321x72 routeMove37x15 (by decide +kernel)
  have H2 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[7,4,3,2,2,2]) H1
    routeAtom31x22 routeMove37x1 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route37x45 : Reach 27 [7,4,3,3,2,1] := by
  have H0 := Route.step (v:=[8,6,5,3,1,1]) (y:=[4,3]) (Route.start 7)
    routeAtom43x43 routeMove37x14 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,3,3,2,1,1]) (y:=[7,4,3,2]) H0
    routeAtom3321x72 routeMove37x15 (by decide +kernel)
  have H2 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[7,4,3,3,2,1]) H1
    routeAtom31x31 routeMove37x1 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route37x46 : Reach 27 [7,6,3,2,1,1] := by
  have H0 := Route.step (v:=[6,4,3,3,3,3,2,1,1]) (y:=[6,3]) (Route.start 7)
    routeAtom333x63 routeMove37x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,2,1,1]) (y:=[6,3,1]) H0
    routeAtom1x1 routeMove37x7 (by decide +kernel)
  have H2 := Route.step (v:=[10,7,6,3,3,3,2,1,1]) (y:=[7,6,3,2,1]) H1
    routeAtom333x72 routeMove37x8 (by decide +kernel)
  have H3 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[7,6,3,2,1,1]) H2
    routeAtom1x1 routeMove37x9 (by decide +kernel)
  exact Route.reach H3 (by decide)

private theorem route37x47 : Reach 27 [7,7,2,2,1,1] := by
  have H0 := Route.step (v:=[6,4,3,3,3,3,2,1,1]) (y:=[7,2]) (Route.start 7)
    routeAtom333x72 routeMove37x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,2,1,1]) (y:=[7,2,1]) H0
    routeAtom1x1 routeMove37x7 (by decide +kernel)
  have H2 := Route.step (v:=[10,7,6,3,3,3,2,1,1]) (y:=[7,7,2,2,1]) H1
    routeAtom333x72 routeMove37x8 (by decide +kernel)
  have H3 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[7,7,2,2,1,1]) H2
    routeAtom1x1 routeMove37x9 (by decide +kernel)
  exact Route.reach H3 (by decide)

private theorem route37x48 : Reach 27 [9,4,4,1,1,1] := by
  have H0 := Route.step (v:=[6,4,3,3,3,3,2,1,1]) (y:=[9]) (Route.start 7)
    routeAtom333x9 routeMove37x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,2,1,1]) (y:=[9,1]) H0
    routeAtom1x1 routeMove37x7 (by decide +kernel)
  have H2 := Route.step (v:=[10,7,6,3,3,3,2,1,1]) (y:=[9,4,4,1,1]) H1
    routeAtom333x441 routeMove37x8 (by decide +kernel)
  have H3 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[9,4,4,1,1,1]) H2
    routeAtom1x1 routeMove37x9 (by decide +kernel)
  exact Route.reach H3 (by decide)

private theorem route37x49 : Reach 27 [9,5,2,2,1,1] := by
  have H0 := Route.step (v:=[6,4,3,3,3,3,2,1,1]) (y:=[9]) (Route.start 7)
    routeAtom333x9 routeMove37x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,2,1,1]) (y:=[9,1]) H0
    routeAtom1x1 routeMove37x7 (by decide +kernel)
  have H2 := Route.step (v:=[10,7,6,3,3,3,2,1,1]) (y:=[9,5,2,2,1]) H1
    routeAtom333x522 routeMove37x8 (by decide +kernel)
  have H3 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[9,5,2,2,1,1]) H2
    routeAtom1x1 routeMove37x9 (by decide +kernel)
  exact Route.reach H3 (by decide)

private theorem routeMove37x16 : ([5,4,3,2,1]++[2,1]).Perm [7,5,3,2,1] ∨ ShortTurn ([5,4,3,2,1]++[2,1]) [7,5,3,2,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove37x17 : ([7,5,3,2,1]++[5,3]).Perm [7,6,5,3,3,1,1] ∨ ShortTurn ([7,5,3,2,1]++[5,3]) [7,6,5,3,3,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove37x18 : ([7,6,5,3,3,1,1]++[3,2,1]).Perm [10,7,6,3,3,2,1] ∨ ShortTurn ([7,6,5,3,3,1,1]++[3,2,1]) [10,7,6,3,3,2,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove37x19 : ([10,7,6,3,3,2,1]++[3,1,1]).Perm [10,7,6,3,3,3,2,1,1,1] ∨ ShortTurn ([10,7,6,3,3,2,1]++[3,1,1]) [10,7,6,3,3,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route37x50 : Reach 27 [6,5,3,3,3,2] := by
  have H0 := Route.step (v:=[7,5,3,2,1]) (y:=[3]) (Route.start 5)
    routeAtom21x3 routeMove37x16 (by decide +kernel)
  have H1 := Route.step (v:=[7,6,5,3,3,1,1]) (y:=[3,3,3,2]) H0
    routeAtom53x332 routeMove37x17 (by decide +kernel)
  have H2 := Route.step (v:=[10,7,6,3,3,2,1]) (y:=[6,3,3,3,2]) H1
    routeAtom321x6 routeMove37x18 (by decide +kernel)
  have H3 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[6,5,3,3,3,2]) H2
    routeAtom311x5 routeMove37x19 (by decide +kernel)
  exact Route.reach H3 (by decide)

private theorem routeMove37x20 : ([5,4,3,2,1]++[5,3,1]).Perm [8,6,5,3,2] ∨ ShortTurn ([5,4,3,2,1]++[5,3,1]) [8,6,5,3,2] :=
  Or.inr (by decide +kernel)

private theorem routeMove37x21 : ([8,6,5,3,2]++[3,3,1,1,1]).Perm [10,7,6,3,3,2,1,1] ∨ ShortTurn ([8,6,5,3,2]++[3,3,1,1,1]) [10,7,6,3,3,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem route37x51 : Reach 27 [6,6,3,3,2,2] := by
  have H0 := Route.step (v:=[8,6,5,3,2]) (y:=[6,3]) (Route.start 5)
    routeAtom531x63 routeMove37x20 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,3,3,2,1,1]) (y:=[6,6,3,3]) H0
    routeAtom33111x63 routeMove37x21 (by decide +kernel)
  have H2 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[6,6,3,3,2,2]) H1
    routeAtom31x22 routeMove37x1 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route37x52 : Reach 27 [6,6,3,3,3,1] := by
  have H0 := Route.step (v:=[8,6,5,3,2]) (y:=[6,3]) (Route.start 5)
    routeAtom531x63 routeMove37x20 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,3,3,2,1,1]) (y:=[6,6,3,3]) H0
    routeAtom33111x63 routeMove37x21 (by decide +kernel)
  have H2 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[6,6,3,3,3,1]) H1
    routeAtom31x31 routeMove37x1 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route37x53 : Reach 27 [5,4,1,1,1,1,1] := by
  have H0 := Route.step (v:=[10,7,6,3,2,1,1]) (y:=[5,1,1]) (Route.start 13)
    routeAtom331x511 routeMove37x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[5,4,1,1,1,1,1]) H0
    routeAtom331x4111 routeMove37x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove37x22 : ([7,5,2,2,2,1,1]++[6,2,1]).Perm [10,7,3,3,3,2,1] ∨ ShortTurn ([7,5,2,2,2,1,1]++[6,2,1]) [10,7,3,3,3,2,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove37x23 : ([10,7,3,3,3,2,1]++[6,1,1]).Perm [10,7,6,3,3,3,2,1,1,1] ∨ ShortTurn ([10,7,3,3,3,2,1]++[6,1,1]) [10,7,6,3,3,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route37x54 : Reach 27 [4,4,4,2,1,1,1] := by
  have H0 := Route.step (v:=[10,7,3,3,3,2,1]) (y:=[4,4,1]) (Route.start 10)
    routeAtom621x441 routeMove37x22 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[4,4,4,2,1,1,1]) H0
    routeAtom611x4211 routeMove37x23 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove37x24 : ([6,4,3,2,1,1]++[5,3,1]).Perm [9,6,5,3,2,1] ∨ ShortTurn ([6,4,3,2,1,1]++[5,3,1]) [9,6,5,3,2,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove37x25 : ([9,6,5,3,2,1]++[3,3,1,1]).Perm [10,7,6,3,3,2,1,1,1] ∨ ShortTurn ([9,6,5,3,2,1]++[3,3,1,1]) [10,7,6,3,3,2,1,1,1] :=
  Or.inr (by decide +kernel)

private theorem route37x55 : Reach 27 [5,4,4,4,1,1,1] := by
  have H0 := Route.step (v:=[9,6,5,3,2,1]) (y:=[5,4]) (Route.start 7)
    routeAtom531x54 routeMove37x24 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,3,3,2,1,1,1]) (y:=[5,4,4,4]) H0
    routeAtom3311x44 routeMove37x25 (by decide +kernel)
  have H2 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[5,4,4,4,1,1,1]) H1
    routeAtom3x111 routeMove37x13 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem routeMove37x26 : ([6,4,3,2,1,1]++[4,3,1]).Perm [9,6,5,3,1,1] ∨ ShortTurn ([6,4,3,2,1,1]++[4,3,1]) [9,6,5,3,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove37x27 : ([9,6,5,3,1,1]++[3,3,2,1]).Perm [10,7,6,3,3,2,1,1,1] ∨ ShortTurn ([9,6,5,3,1,1]++[3,3,2,1]) [10,7,6,3,3,2,1,1,1] :=
  Or.inr (by decide +kernel)

private theorem route37x56 : Reach 27 [7,4,4,2,1,1,1] := by
  have H0 := Route.step (v:=[9,6,5,3,1,1]) (y:=[4,4]) (Route.start 7)
    routeAtom431x44 routeMove37x26 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,3,3,2,1,1,1]) (y:=[7,4,4,2]) H0
    routeAtom3321x72 routeMove37x27 (by decide +kernel)
  have H2 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[7,4,4,2,1,1,1]) H1
    routeAtom3x111 routeMove37x13 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route37x57 : Reach 27 [7,6,2,2,1,1,1] := by
  have H0 := Route.step (v:=[9,6,5,3,1,1]) (y:=[6,2]) (Route.start 7)
    routeAtom431x62 routeMove37x26 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,3,3,2,1,1,1]) (y:=[7,6,2,2]) H0
    routeAtom3321x72 routeMove37x27 (by decide +kernel)
  have H2 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[7,6,2,2,1,1,1]) H1
    routeAtom3x111 routeMove37x13 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem routeMove37x28 : ([6,4,3,2,1,1]++[4,3,1]).Perm [6,4,4,3,3,2,1,1,1] ∨ ShortTurn ([6,4,3,2,1,1]++[4,3,1]) [6,4,4,3,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem routeMove37x29 : ([6,4,4,3,3,2,1,1,1]++[3]).Perm [10,7,6,3,1,1] ∨ ShortTurn ([6,4,4,3,3,2,1,1,1]++[3]) [10,7,6,3,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove37x30 : ([10,7,6,3,1,1]++[3,3,2]).Perm [10,7,6,3,3,3,2,1,1] ∨ ShortTurn ([10,7,6,3,1,1]++[3,3,2]) [10,7,6,3,3,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route37x58 : Reach 27 [8,5,3,1,1,1,1] := by
  have H0 := Route.step (v:=[6,4,4,3,3,2,1,1,1]) (y:=[5,3]) (Route.start 7)
    routeAtom431x53 routeMove37x28 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,3,1,1]) (y:=[5,3,1,1,1]) H0
    routeAtom3x111 routeMove37x29 (by decide +kernel)
  have H2 := Route.step (v:=[10,7,6,3,3,3,2,1,1]) (y:=[8,5,3,1,1,1]) H1
    routeAtom332x8 routeMove37x30 (by decide +kernel)
  have H3 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[8,5,3,1,1,1,1]) H2
    routeAtom1x1 routeMove37x9 (by decide +kernel)
  exact Route.reach H3 (by decide)

private theorem route37x59 : Reach 27 [8,6,2,1,1,1,1] := by
  have H0 := Route.step (v:=[6,4,4,3,3,2,1,1,1]) (y:=[6,2]) (Route.start 7)
    routeAtom431x62 routeMove37x28 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,3,1,1]) (y:=[6,2,1,1,1]) H0
    routeAtom3x111 routeMove37x29 (by decide +kernel)
  have H2 := Route.step (v:=[10,7,6,3,3,3,2,1,1]) (y:=[8,6,2,1,1,1]) H1
    routeAtom332x8 routeMove37x30 (by decide +kernel)
  have H3 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[8,6,2,1,1,1,1]) H2
    routeAtom1x1 routeMove37x9 (by decide +kernel)
  exact Route.reach H3 (by decide)

private theorem route37x60 : Reach 27 [9,4,2,2,1,1,1] := by
  have H0 := Route.step (v:=[6,4,3,3,3,3,2,1,1]) (y:=[9]) (Route.start 7)
    routeAtom333x9 routeMove37x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,2,1,1]) (y:=[9,1]) H0
    routeAtom1x1 routeMove37x7 (by decide +kernel)
  have H2 := Route.step (v:=[10,7,6,3,3,3,2,1,1]) (y:=[9,4,2,2,1,1]) H1
    routeAtom333x4221 routeMove37x8 (by decide +kernel)
  have H3 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[9,4,2,2,1,1,1]) H2
    routeAtom1x1 routeMove37x9 (by decide +kernel)
  exact Route.reach H3 (by decide)

private theorem route37x61 : Reach 27 [9,4,3,1,1,1,1] := by
  have H0 := Route.step (v:=[6,4,3,3,3,3,2,1,1]) (y:=[9]) (Route.start 7)
    routeAtom333x9 routeMove37x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,2,1,1]) (y:=[9,1]) H0
    routeAtom1x1 routeMove37x7 (by decide +kernel)
  have H2 := Route.step (v:=[10,7,6,3,3,3,2,1,1]) (y:=[9,4,3,1,1,1]) H1
    routeAtom333x4311 routeMove37x8 (by decide +kernel)
  have H3 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[9,4,3,1,1,1,1]) H2
    routeAtom1x1 routeMove37x9 (by decide +kernel)
  exact Route.reach H3 (by decide)

private theorem route37x62 : Reach 27 [9,5,2,1,1,1,1] := by
  have H0 := Route.step (v:=[6,4,3,3,3,3,2,1,1]) (y:=[9]) (Route.start 7)
    routeAtom333x9 routeMove37x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,2,1,1]) (y:=[9,1]) H0
    routeAtom1x1 routeMove37x7 (by decide +kernel)
  have H2 := Route.step (v:=[10,7,6,3,3,3,2,1,1]) (y:=[9,5,2,1,1,1]) H1
    routeAtom333x5211 routeMove37x8 (by decide +kernel)
  have H3 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[9,5,2,1,1,1,1]) H2
    routeAtom1x1 routeMove37x9 (by decide +kernel)
  exact Route.reach H3 (by decide)

private theorem route37x63 : Reach 27 [9,6,1,1,1,1,1] := by
  have H0 := Route.step (v:=[6,4,3,3,3,3,2,1,1]) (y:=[9]) (Route.start 7)
    routeAtom333x9 routeMove37x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,2,1,1]) (y:=[9,1]) H0
    routeAtom1x1 routeMove37x7 (by decide +kernel)
  have H2 := Route.step (v:=[10,7,6,3,3,3,2,1,1]) (y:=[9,6,1,1,1,1]) H1
    routeAtom333x6111 routeMove37x8 (by decide +kernel)
  have H3 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[9,6,1,1,1,1,1]) H2
    routeAtom1x1 routeMove37x9 (by decide +kernel)
  exact Route.reach H3 (by decide)

private theorem routeMove37x31 : ([6,4,2,2,1,1]++[4,2,2,1]).Perm [10,7,3,3,1,1] ∨ ShortTurn ([6,4,2,2,1,1]++[4,2,2,1]) [10,7,3,3,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove37x32 : ([10,7,3,3,1,1]++[6,3]).Perm [10,7,6,3,3,3,1,1] ∨ ShortTurn ([10,7,3,3,1,1]++[6,3]) [10,7,6,3,3,3,1,1] :=
  Or.inl (by decide +kernel)

private theorem routeMove37x33 : ([10,7,6,3,3,3,1,1]++[2,1]).Perm [10,7,6,3,3,3,2,1,1,1] ∨ ShortTurn ([10,7,6,3,3,3,1,1]++[2,1]) [10,7,6,3,3,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route37x64 : Reach 27 [6,3,3,3,2,2,2] := by
  have H0 := Route.step (v:=[10,7,3,3,1,1]) (y:=[6,3]) (Route.start 6)
    routeAtom4221x63 routeMove37x31 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,3,3,3,1,1]) (y:=[6,3,3,2,2,2]) H0
    routeAtom63x3222 routeMove37x32 (by decide +kernel)
  have H2 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[6,3,3,3,2,2,2]) H1
    routeAtom21x3 routeMove37x33 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem routeMove37x34 : ([5,4,3,2,1]++[4,3,1]).Perm [5,4,4,3,3,2,1,1] ∨ ShortTurn ([5,4,3,2,1]++[4,3,1]) [5,4,4,3,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem routeMove37x35 : ([5,4,4,3,3,2,1,1]++[3,1]).Perm [10,7,6,3,1] ∨ ShortTurn ([5,4,4,3,3,2,1,1]++[3,1]) [10,7,6,3,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove37x36 : ([10,7,6,3,1]++[3,3,2,1]).Perm [10,7,6,3,3,3,2,1,1] ∨ ShortTurn ([10,7,6,3,1]++[3,3,2,1]) [10,7,6,3,3,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route37x65 : Reach 27 [7,4,4,2,2,2,1] := by
  have H0 := Route.step (v:=[5,4,4,3,3,2,1,1]) (y:=[4,4]) (Route.start 5)
    routeAtom431x44 routeMove37x34 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,3,1]) (y:=[4,4,2,2]) H0
    routeAtom31x22 routeMove37x35 (by decide +kernel)
  have H2 := Route.step (v:=[10,7,6,3,3,3,2,1,1]) (y:=[7,4,4,2,2,2]) H1
    routeAtom3321x72 routeMove37x36 (by decide +kernel)
  have H3 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[7,4,4,2,2,2,1]) H2
    routeAtom1x1 routeMove37x9 (by decide +kernel)
  exact Route.reach H3 (by decide)

private theorem routeMove37x37 : ([5,4,3,2,1]++[3,3]).Perm [5,4,3,3,3,2,1] ∨ ShortTurn ([5,4,3,2,1]++[3,3]) [5,4,3,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem routeMove37x38 : ([5,4,3,3,3,2,1]++[3,1,1]).Perm [10,7,6,2,1] ∨ ShortTurn ([5,4,3,3,3,2,1]++[3,1,1]) [10,7,6,2,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove37x39 : ([10,7,6,2,1]++[3,3,3]).Perm [10,7,6,3,3,3,2,1] ∨ ShortTurn ([10,7,6,2,1]++[3,3,3]) [10,7,6,3,3,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem routeMove37x40 : ([10,7,6,3,3,3,2,1]++[1,1]).Perm [10,7,6,3,3,3,2,1,1,1] ∨ ShortTurn ([10,7,6,3,3,3,2,1]++[1,1]) [10,7,6,3,3,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route37x66 : Reach 27 [9,5,4,1,1,1,1] := by
  have H0 := Route.step (v:=[5,4,3,3,3,2,1]) (y:=[4,1,1]) (Route.start 5)
    routeAtom33x411 routeMove37x37 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,2,1]) (y:=[5,4,1,1]) H0
    routeAtom311x5 routeMove37x38 (by decide +kernel)
  have H2 := Route.step (v:=[10,7,6,3,3,3,2,1]) (y:=[9,5,4,1,1]) H1
    routeAtom333x9 routeMove37x39 (by decide +kernel)
  have H3 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[9,5,4,1,1,1,1]) H2
    routeAtom11x11 routeMove37x40 (by decide +kernel)
  exact Route.reach H3 (by decide)

private theorem routeMove37x41 : ([5,4,3,2,1]++[3,3,1]).Perm [5,4,3,3,3,2,1,1] ∨ ShortTurn ([5,4,3,2,1]++[3,3,1]) [5,4,3,3,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem routeMove37x42 : ([5,4,3,3,3,2,1,1]++[3,1]).Perm [10,7,6,2,1] ∨ ShortTurn ([5,4,3,3,3,2,1,1]++[3,1]) [10,7,6,2,1] :=
  Or.inr (by decide +kernel)

private theorem route37x67 : Reach 27 [9,6,2,2,1,1,1] := by
  have H0 := Route.step (v:=[5,4,3,3,3,2,1,1]) (y:=[6,1]) (Route.start 5)
    routeAtom331x61 routeMove37x41 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,2,1]) (y:=[6,2,2,1]) H0
    routeAtom31x22 routeMove37x42 (by decide +kernel)
  have H2 := Route.step (v:=[10,7,6,3,3,3,2,1]) (y:=[9,6,2,2,1]) H1
    routeAtom333x9 routeMove37x39 (by decide +kernel)
  have H3 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[9,6,2,2,1,1,1]) H2
    routeAtom11x11 routeMove37x40 (by decide +kernel)
  exact Route.reach H3 (by decide)

private theorem route37x68 : Reach 27 [7,6,2,1,1,1,1,1] := by
  have H0 := Route.step (v:=[6,4,4,3,3,2,1,1,1]) (y:=[6,2]) (Route.start 7)
    routeAtom431x62 routeMove37x28 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,3,1,1]) (y:=[6,2,1,1,1]) H0
    routeAtom3x111 routeMove37x29 (by decide +kernel)
  have H2 := Route.step (v:=[10,7,6,3,3,3,2,1,1]) (y:=[7,6,2,1,1,1,1]) H1
    routeAtom332x71 routeMove37x30 (by decide +kernel)
  have H3 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[7,6,2,1,1,1,1,1]) H2
    routeAtom1x1 routeMove37x9 (by decide +kernel)
  exact Route.reach H3 (by decide)

private theorem routeMove37x43 : ([6,4,3,2,1,1]++[3,3,1]).Perm [6,4,3,3,3,2,1,1,1] ∨ ShortTurn ([6,4,3,2,1,1]++[3,3,1]) [6,4,3,3,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem routeMove37x44 : ([6,4,3,3,3,2,1,1,1]++[4]).Perm [10,7,6,3,1,1] ∨ ShortTurn ([6,4,3,3,3,2,1,1,1]++[4]) [10,7,6,3,1,1] :=
  Or.inr (by decide +kernel)

private theorem route37x69 : Reach 27 [8,5,2,1,1,1,1,1] := by
  have H0 := Route.step (v:=[6,4,3,3,3,2,1,1,1]) (y:=[5,2]) (Route.start 7)
    routeAtom331x52 routeMove37x43 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,3,1,1]) (y:=[5,2,1,1,1,1]) H0
    routeAtom4x1111 routeMove37x44 (by decide +kernel)
  have H2 := Route.step (v:=[10,7,6,3,3,3,2,1,1]) (y:=[8,5,2,1,1,1,1]) H1
    routeAtom332x8 routeMove37x30 (by decide +kernel)
  have H3 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[8,5,2,1,1,1,1,1]) H2
    routeAtom1x1 routeMove37x9 (by decide +kernel)
  exact Route.reach H3 (by decide)

private theorem route37x70 : Reach 27 [9,4,2,1,1,1,1,1] := by
  have H0 := Route.step (v:=[6,4,3,3,3,3,2,1,1]) (y:=[9]) (Route.start 7)
    routeAtom333x9 routeMove37x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,2,1,1]) (y:=[9,1]) H0
    routeAtom1x1 routeMove37x7 (by decide +kernel)
  have H2 := Route.step (v:=[10,7,6,3,3,3,2,1,1]) (y:=[9,4,2,1,1,1,1]) H1
    routeAtom333x42111 routeMove37x8 (by decide +kernel)
  have H3 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[9,4,2,1,1,1,1,1]) H2
    routeAtom1x1 routeMove37x9 (by decide +kernel)
  exact Route.reach H3 (by decide)

private theorem routeMove37x45 : ([5,4,3,2,1]++[4,3,1,1]).Perm [5,4,4,3,3,2,1,1,1] ∨ ShortTurn ([5,4,3,2,1]++[4,3,1,1]) [5,4,4,3,3,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem routeMove37x46 : ([5,4,4,3,3,2,1,1,1]++[3]).Perm [10,7,6,3,1] ∨ ShortTurn ([5,4,4,3,3,2,1,1,1]++[3]) [10,7,6,3,1] :=
  Or.inr (by decide +kernel)

private theorem route37x71 : Reach 27 [8,7,2,1,1,1,1,1] := by
  have H0 := Route.step (v:=[5,4,4,3,3,2,1,1,1]) (y:=[7,2]) (Route.start 5)
    routeAtom4311x72 routeMove37x45 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,6,3,1]) (y:=[7,2,1,1,1]) H0
    routeAtom3x111 routeMove37x46 (by decide +kernel)
  have H2 := Route.step (v:=[10,7,6,3,3,3,2,1,1]) (y:=[8,7,2,1,1,1,1]) H1
    routeAtom3321x81 routeMove37x36 (by decide +kernel)
  have H3 := Route.step (v:=[10,7,6,3,3,3,2,1,1,1]) (y:=[8,7,2,1,1,1,1,1]) H2
    routeAtom1x1 routeMove37x9 (by decide +kernel)
  exact Route.reach H3 (by decide)

def routeTable37 : List (List ℕ) := [
  [2,2,2,2],
  [3,2,2,1],
  [3,3,1,1],
  [3,3,3,3],
  [4,4,3,3],
  [5,4,3,2],
  [5,5,2,2],
  [6,4,3,1],
  [6,5,2,1],
  [6,6,1,1],
  [9,9,1,1],
  [2,2,2,1,1],
  [3,2,1,1,1],
  [4,3,3,2,2],
  [4,3,3,3,1],
  [4,4,3,2,1],
  [5,3,2,2,2],
  [5,3,3,2,1],
  [5,4,2,2,1],
  [5,4,3,1,1],
  [5,5,2,1,1],
  [6,4,2,1,1],
  [6,5,1,1,1],
  [4,4,4,3,2],
  [4,4,4,4,1],
  [5,4,4,2,2],
  [5,4,4,3,1],
  [5,5,3,3,1],
  [9,6,3,1,1],
  [9,7,2,1,1],
  [1,1,1,1,1,1],
  [2,2,1,1,1,1],
  [3,1,1,1,1,1],
  [4,4,1,1,1,1],
  [4,4,2,2,1,1],
  [4,4,3,1,1,1],
  [5,4,2,1,1,1],
  [5,5,1,1,1,1],
  [6,4,1,1,1,1],
  [4,4,3,2,2,2],
  [4,4,4,2,2,1],
  [4,4,4,3,1,1],
  [5,4,4,2,1,1],
  [6,4,4,1,1,1],
  [7,4,3,2,2,2],
  [7,4,3,3,2,1],
  [7,6,3,2,1,1],
  [7,7,2,2,1,1],
  [9,4,4,1,1,1],
  [9,5,2,2,1,1],
  [6,5,3,3,3,2],
  [6,6,3,3,2,2],
  [6,6,3,3,3,1],
  [5,4,1,1,1,1,1],
  [4,4,4,2,1,1,1],
  [5,4,4,4,1,1,1],
  [7,4,4,2,1,1,1],
  [7,6,2,2,1,1,1],
  [8,5,3,1,1,1,1],
  [8,6,2,1,1,1,1],
  [9,4,2,2,1,1,1],
  [9,4,3,1,1,1,1],
  [9,5,2,1,1,1,1],
  [9,6,1,1,1,1,1],
  [6,3,3,3,2,2,2],
  [7,4,4,2,2,2,1],
  [9,5,4,1,1,1,1],
  [9,6,2,2,1,1,1],
  [7,6,2,1,1,1,1,1],
  [8,5,2,1,1,1,1,1],
  [9,4,2,1,1,1,1,1],
  [8,7,2,1,1,1,1,1]]

theorem routeTable37_valid : ∀ w ∈ routeTable37, Reach 27 w := by
  simp only [routeTable37,List.forall_mem_cons]
  exact ⟨route37x0,
    route37x1,
    route37x2,
    route37x3,
    route37x4,
    route37x5,
    route37x6,
    route37x7,
    route37x8,
    route37x9,
    route37x10,
    route37x11,
    route37x12,
    route37x13,
    route37x14,
    route37x15,
    route37x16,
    route37x17,
    route37x18,
    route37x19,
    route37x20,
    route37x21,
    route37x22,
    route37x23,
    route37x24,
    route37x25,
    route37x26,
    route37x27,
    route37x28,
    route37x29,
    route37x30,
    route37x31,
    route37x32,
    route37x33,
    route37x34,
    route37x35,
    route37x36,
    route37x37,
    route37x38,
    route37x39,
    route37x40,
    route37x41,
    route37x42,
    route37x43,
    route37x44,
    route37x45,
    route37x46,
    route37x47,
    route37x48,
    route37x49,
    route37x50,
    route37x51,
    route37x52,
    route37x53,
    route37x54,
    route37x55,
    route37x56,
    route37x57,
    route37x58,
    route37x59,
    route37x60,
    route37x61,
    route37x62,
    route37x63,
    route37x64,
    route37x65,
    route37x66,
    route37x67,
    route37x68,
    route37x69,
    route37x70,
    route37x71,by simp⟩

#print axioms routeTable37_valid
end
end KiwiLean.S0047.FiniteCore
