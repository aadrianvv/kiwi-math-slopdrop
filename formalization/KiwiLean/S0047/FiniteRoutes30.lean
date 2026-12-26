import KiwiLean.S0047.FiniteRouteAtoms27
import KiwiLean.S0047.FiniteRouteAtoms30

/-! Column patterns restored from earlier source degrees at degree 30. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem routeMove30x0 : ([7,6,5,4,3,2,1]++[1]).Perm [8,6,5,4,3,2,1] ∨ ShortTurn ([7,6,5,4,3,2,1]++[1]) [8,6,5,4,3,2,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove30x1 : ([8,6,5,4,3,2,1]++[1]).Perm [8,6,5,4,3,2,1,1] ∨ ShortTurn ([8,6,5,4,3,2,1]++[1]) [8,6,5,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route30x0 : Reach 20 [1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,3,2,1]) (y:=[1]) (Route.start 18)
    routeAtom1x1 routeMove30x0 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,3,2,1,1]) (y:=[1,1]) H0
    routeAtom1x1 routeMove30x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove30x2 : ([5,4,3,2,1]++[4,4,1]).Perm [8,6,5,4,1] ∨ ShortTurn ([5,4,3,2,1]++[4,4,1]) [8,6,5,4,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove30x3 : ([8,6,5,4,1]++[3,2,1]).Perm [8,6,5,4,3,2,1,1] ∨ ShortTurn ([8,6,5,4,1]++[3,2,1]) [8,6,5,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route30x1 : Reach 20 [6,5,4] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove30x2 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,3,2,1,1]) (y:=[6,5,4]) H0
    routeAtom321x6 routeMove30x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route30x2 : Reach 20 [6,6,3] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[6,3]) (Route.start 5)
    routeAtom441x63 routeMove30x2 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,3,2,1,1]) (y:=[6,6,3]) H0
    routeAtom321x6 routeMove30x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove30x4 : ([6,5,4,4,2,1]++[3,1]).Perm [8,6,5,4,2,1] ∨ ShortTurn ([6,5,4,4,2,1]++[3,1]) [8,6,5,4,2,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove30x5 : ([8,6,5,4,2,1]++[3,1]).Perm [8,6,5,4,3,2,1,1] ∨ ShortTurn ([8,6,5,4,2,1]++[3,1]) [8,6,5,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route30x3 : Reach 20 [2,2,2,2] := by
  have H0 := Route.step (v:=[8,6,5,4,2,1]) (y:=[2,2]) (Route.start 12)
    routeAtom31x22 routeMove30x4 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,3,2,1,1]) (y:=[2,2,2,2]) H0
    routeAtom31x22 routeMove30x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route30x4 : Reach 20 [3,2,2,1] := by
  have H0 := Route.step (v:=[8,6,5,4,2,1]) (y:=[2,2]) (Route.start 12)
    routeAtom31x22 routeMove30x4 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,3,2,1,1]) (y:=[3,2,2,1]) H0
    routeAtom31x31 routeMove30x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove30x6 : ([6,4,3,2,1,1]++[4,3]).Perm [8,6,5,3,1,1] ∨ ShortTurn ([6,4,3,2,1,1]++[4,3]) [8,6,5,3,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove30x7 : ([8,6,5,3,1,1]++[4,2]).Perm [8,6,5,4,3,2,1,1] ∨ ShortTurn ([8,6,5,3,1,1]++[4,2]) [8,6,5,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route30x5 : Reach 20 [4,3,3,3] := by
  have H0 := Route.step (v:=[8,6,5,3,1,1]) (y:=[4,3]) (Route.start 7)
    routeAtom43x43 routeMove30x6 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,3,2,1,1]) (y:=[4,3,3,3]) H0
    routeAtom42x33 routeMove30x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove30x8 : ([6,4,3,2,1,1]++[4,4]).Perm [8,6,5,4,1,1] ∨ ShortTurn ([6,4,3,2,1,1]++[4,4]) [8,6,5,4,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove30x9 : ([8,6,5,4,1,1]++[3,2]).Perm [8,6,5,4,3,2,1,1] ∨ ShortTurn ([8,6,5,4,1,1]++[3,2]) [8,6,5,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route30x6 : Reach 20 [4,4,3,2] := by
  have H0 := Route.step (v:=[8,6,5,4,1,1]) (y:=[4,4]) (Route.start 7)
    routeAtom44x44 routeMove30x8 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,3,2,1,1]) (y:=[4,4,3,2]) H0
    routeAtom32x32 routeMove30x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route30x7 : Reach 20 [4,4,4,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1,1]) (y:=[4,4]) (Route.start 7)
    routeAtom44x44 routeMove30x8 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,3,2,1,1]) (y:=[4,4,4,1]) H0
    routeAtom32x41 routeMove30x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove30x10 : ([5,4,3,2,1]++[4,3,1]).Perm [8,6,5,3,1] ∨ ShortTurn ([5,4,3,2,1]++[4,3,1]) [8,6,5,3,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove30x11 : ([8,6,5,3,1]++[4,2,1]).Perm [8,6,5,4,3,2,1,1] ∨ ShortTurn ([8,6,5,3,1]++[4,2,1]) [8,6,5,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route30x8 : Reach 20 [4,4,4,3] := by
  have H0 := Route.step (v:=[8,6,5,3,1]) (y:=[4,4]) (Route.start 5)
    routeAtom431x44 routeMove30x10 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,3,2,1,1]) (y:=[4,4,4,3]) H0
    routeAtom421x43 routeMove30x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route30x9 : Reach 20 [5,4,3,3] := by
  have H0 := Route.step (v:=[8,6,5,3,1]) (y:=[5,3]) (Route.start 5)
    routeAtom431x53 routeMove30x10 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,3,2,1,1]) (y:=[5,4,3,3]) H0
    routeAtom421x43 routeMove30x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route30x10 : Reach 20 [5,4,4,2] := by
  have H0 := Route.step (v:=[8,6,5,3,1]) (y:=[4,4]) (Route.start 5)
    routeAtom431x44 routeMove30x10 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,3,2,1,1]) (y:=[5,4,4,2]) H0
    routeAtom421x52 routeMove30x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route30x11 : Reach 20 [5,5,3,2] := by
  have H0 := Route.step (v:=[8,6,5,3,1]) (y:=[5,3]) (Route.start 5)
    routeAtom431x53 routeMove30x10 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,3,2,1,1]) (y:=[5,5,3,2]) H0
    routeAtom421x52 routeMove30x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove30x12 : ([5,4,3,2,1]++[5,3,1]).Perm [8,6,5,3,2] ∨ ShortTurn ([5,4,3,2,1]++[5,3,1]) [8,6,5,3,2] :=
  Or.inr (by decide +kernel)

private theorem routeMove30x13 : ([8,6,5,3,2]++[4,1,1]).Perm [8,6,5,4,3,2,1,1] ∨ ShortTurn ([8,6,5,3,2]++[4,1,1]) [8,6,5,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route30x12 : Reach 20 [5,5,4,1] := by
  have H0 := Route.step (v:=[8,6,5,3,2]) (y:=[5,4]) (Route.start 5)
    routeAtom531x54 routeMove30x12 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,3,2,1,1]) (y:=[5,5,4,1]) H0
    routeAtom411x51 routeMove30x13 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route30x13 : Reach 20 [6,3,3,3] := by
  have H0 := Route.step (v:=[8,6,5,3,2]) (y:=[6,3]) (Route.start 5)
    routeAtom531x63 routeMove30x12 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,3,2,1,1]) (y:=[6,3,3,3]) H0
    routeAtom411x33 routeMove30x13 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route30x14 : Reach 20 [6,4,3,2] := by
  have H0 := Route.step (v:=[8,6,5,3,1]) (y:=[6,2]) (Route.start 5)
    routeAtom431x62 routeMove30x10 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,3,2,1,1]) (y:=[6,4,3,2]) H0
    routeAtom421x43 routeMove30x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route30x15 : Reach 20 [6,4,4,1] := by
  have H0 := Route.step (v:=[8,6,5,3,1]) (y:=[4,4]) (Route.start 5)
    routeAtom431x44 routeMove30x10 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,3,2,1,1]) (y:=[6,4,4,1]) H0
    routeAtom421x61 routeMove30x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route30x16 : Reach 20 [6,5,2,2] := by
  have H0 := Route.step (v:=[8,6,5,3,1]) (y:=[6,2]) (Route.start 5)
    routeAtom431x62 routeMove30x10 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,3,2,1,1]) (y:=[6,5,2,2]) H0
    routeAtom421x52 routeMove30x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route30x17 : Reach 20 [6,5,3,1] := by
  have H0 := Route.step (v:=[8,6,5,3,1]) (y:=[5,3]) (Route.start 5)
    routeAtom431x53 routeMove30x10 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,3,2,1,1]) (y:=[6,5,3,1]) H0
    routeAtom421x61 routeMove30x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route30x18 : Reach 20 [6,6,2,1] := by
  have H0 := Route.step (v:=[8,6,5,3,1]) (y:=[6,2]) (Route.start 5)
    routeAtom431x62 routeMove30x10 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,3,2,1,1]) (y:=[6,6,2,1]) H0
    routeAtom421x61 routeMove30x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route30x19 : Reach 20 [3,3,3,2,2] := by
  have H0 := Route.step (v:=[8,6,5,3,1,1]) (y:=[3,2,2]) (Route.start 7)
    routeAtom43x322 routeMove30x6 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,3,2,1,1]) (y:=[3,3,3,2,2]) H0
    routeAtom42x33 routeMove30x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route30x20 : Reach 20 [3,3,3,3,1] := by
  have H0 := Route.step (v:=[8,6,5,3,1,1]) (y:=[3,3,1]) (Route.start 7)
    routeAtom43x331 routeMove30x6 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,3,2,1,1]) (y:=[3,3,3,3,1]) H0
    routeAtom42x33 routeMove30x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route30x21 : Reach 20 [4,3,2,2,2] := by
  have H0 := Route.step (v:=[8,6,5,4,1,1]) (y:=[4,2,2]) (Route.start 7)
    routeAtom44x422 routeMove30x8 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,3,2,1,1]) (y:=[4,3,2,2,2]) H0
    routeAtom32x32 routeMove30x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route30x22 : Reach 20 [4,3,3,2,1] := by
  have H0 := Route.step (v:=[8,6,5,3,1,1]) (y:=[4,3]) (Route.start 7)
    routeAtom43x43 routeMove30x6 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,3,2,1,1]) (y:=[4,3,3,2,1]) H0
    routeAtom42x321 routeMove30x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route30x23 : Reach 20 [4,4,2,2,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1,1]) (y:=[4,4]) (Route.start 7)
    routeAtom44x44 routeMove30x8 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,3,2,1,1]) (y:=[4,4,2,2,1]) H0
    routeAtom32x221 routeMove30x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove30x14 : ([6,4,2,2,1,1]++[3,3]).Perm [8,6,4,2,1,1] ∨ ShortTurn ([6,4,2,2,1,1]++[3,3]) [8,6,4,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove30x15 : ([8,6,4,2,1,1]++[5,3]).Perm [8,6,5,4,3,2,1,1] ∨ ShortTurn ([8,6,4,2,1,1]++[5,3]) [8,6,5,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route30x24 : Reach 20 [3,3,3,3,2] := by
  have H0 := Route.step (v:=[8,6,4,2,1,1]) (y:=[3,3]) (Route.start 6)
    routeAtom33x33 routeMove30x14 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,3,2,1,1]) (y:=[3,3,3,3,2]) H0
    routeAtom53x332 routeMove30x15 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove30x16 : ([6,4,2,2,1,1]++[4,3]).Perm [8,6,4,3,1,1] ∨ ShortTurn ([6,4,2,2,1,1]++[4,3]) [8,6,4,3,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove30x17 : ([8,6,4,3,1,1]++[5,2]).Perm [8,6,5,4,3,2,1,1] ∨ ShortTurn ([8,6,4,3,1,1]++[5,2]) [8,6,5,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route30x25 : Reach 20 [4,3,3,2,2] := by
  have H0 := Route.step (v:=[8,6,4,3,1,1]) (y:=[4,3]) (Route.start 6)
    routeAtom43x43 routeMove30x16 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,3,2,1,1]) (y:=[4,3,3,2,2]) H0
    routeAtom52x322 routeMove30x17 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route30x26 : Reach 20 [3,3,3,3,3] := by
  have H0 := Route.step (v:=[8,6,5,3,2]) (y:=[3,3,3]) (Route.start 5)
    routeAtom531x333 routeMove30x12 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,3,2,1,1]) (y:=[3,3,3,3,3]) H0
    routeAtom411x33 routeMove30x13 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove30x18 : ([5,4,3,2,1]++[3,3,1]).Perm [8,6,5,2,1] ∨ ShortTurn ([5,4,3,2,1]++[3,3,1]) [8,6,5,2,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove30x19 : ([8,6,5,2,1]++[4,3]).Perm [8,6,5,4,3,2,1] ∨ ShortTurn ([8,6,5,2,1]++[4,3]) [8,6,5,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem route30x27 : Reach 20 [4,4,3,3,1] := by
  have H0 := Route.step (v:=[8,6,5,2,1]) (y:=[4,3]) (Route.start 5)
    routeAtom331x43 routeMove30x18 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,3,2,1]) (y:=[4,4,3,3]) H0
    routeAtom43x43 routeMove30x19 (by decide +kernel)
  have H2 := Route.step (v:=[8,6,5,4,3,2,1,1]) (y:=[4,4,3,3,1]) H1
    routeAtom1x1 routeMove30x1 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route30x28 : Reach 20 [5,3,3,2,2] := by
  have H0 := Route.step (v:=[8,6,5,3,1]) (y:=[5,3]) (Route.start 5)
    routeAtom431x53 routeMove30x10 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,3,2,1,1]) (y:=[5,3,3,2,2]) H0
    routeAtom421x322 routeMove30x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove30x20 : ([5,4,3,2,1]++[5,2,1]).Perm [8,6,4,3,2] ∨ ShortTurn ([5,4,3,2,1]++[5,2,1]) [8,6,4,3,2] :=
  Or.inr (by decide +kernel)

private theorem routeMove30x21 : ([8,6,4,3,2]++[5,1,1]).Perm [8,6,5,4,3,2,1,1] ∨ ShortTurn ([8,6,4,3,2]++[5,1,1]) [8,6,5,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route30x29 : Reach 20 [5,3,3,3,1] := by
  have H0 := Route.step (v:=[8,6,4,3,2]) (y:=[5,3]) (Route.start 5)
    routeAtom521x53 routeMove30x20 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,3,2,1,1]) (y:=[5,3,3,3,1]) H0
    routeAtom511x331 routeMove30x21 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route30x30 : Reach 20 [5,4,2,2,2] := by
  have H0 := Route.step (v:=[8,6,5,3,1]) (y:=[4,2,2]) (Route.start 5)
    routeAtom431x422 routeMove30x10 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,3,2,1,1]) (y:=[5,4,2,2,2]) H0
    routeAtom421x52 routeMove30x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route30x31 : Reach 20 [5,4,3,2,1] := by
  have H0 := Route.step (v:=[8,6,5,2,1]) (y:=[5,2]) (Route.start 5)
    routeAtom331x52 routeMove30x18 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,3,2,1]) (y:=[5,4,3,2]) H0
    routeAtom43x43 routeMove30x19 (by decide +kernel)
  have H2 := Route.step (v:=[8,6,5,4,3,2,1,1]) (y:=[5,4,3,2,1]) H1
    routeAtom1x1 routeMove30x1 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route30x32 : Reach 20 [5,5,2,2,1] := by
  have H0 := Route.step (v:=[8,6,5,3,1]) (y:=[5,2,1]) (Route.start 5)
    routeAtom431x521 routeMove30x10 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,3,2,1,1]) (y:=[5,5,2,2,1]) H0
    routeAtom421x52 routeMove30x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route30x33 : Reach 20 [6,3,2,2,2] := by
  have H0 := Route.step (v:=[8,6,5,3,1]) (y:=[6,2]) (Route.start 5)
    routeAtom431x62 routeMove30x10 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,3,2,1,1]) (y:=[6,3,2,2,2]) H0
    routeAtom421x322 routeMove30x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route30x34 : Reach 20 [6,3,3,2,1] := by
  have H0 := Route.step (v:=[8,6,5,3,1]) (y:=[6,2]) (Route.start 5)
    routeAtom431x62 routeMove30x10 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,3,2,1,1]) (y:=[6,3,3,2,1]) H0
    routeAtom421x331 routeMove30x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route30x35 : Reach 20 [6,4,2,2,1] := by
  have H0 := Route.step (v:=[8,6,5,3,1]) (y:=[6,2]) (Route.start 5)
    routeAtom431x62 routeMove30x10 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,3,2,1,1]) (y:=[6,4,2,2,1]) H0
    routeAtom421x421 routeMove30x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

def routeTable30 : List (List ℕ) := [
  [1,1],
  [6,5,4],
  [6,6,3],
  [2,2,2,2],
  [3,2,2,1],
  [4,3,3,3],
  [4,4,3,2],
  [4,4,4,1],
  [4,4,4,3],
  [5,4,3,3],
  [5,4,4,2],
  [5,5,3,2],
  [5,5,4,1],
  [6,3,3,3],
  [6,4,3,2],
  [6,4,4,1],
  [6,5,2,2],
  [6,5,3,1],
  [6,6,2,1],
  [3,3,3,2,2],
  [3,3,3,3,1],
  [4,3,2,2,2],
  [4,3,3,2,1],
  [4,4,2,2,1],
  [3,3,3,3,2],
  [4,3,3,2,2],
  [3,3,3,3,3],
  [4,4,3,3,1],
  [5,3,3,2,2],
  [5,3,3,3,1],
  [5,4,2,2,2],
  [5,4,3,2,1],
  [5,5,2,2,1],
  [6,3,2,2,2],
  [6,3,3,2,1],
  [6,4,2,2,1]]

theorem routeTable30_valid : ∀ w ∈ routeTable30, Reach 20 w := by
  simp only [routeTable30,List.forall_mem_cons]
  exact ⟨route30x0,
    route30x1,
    route30x2,
    route30x3,
    route30x4,
    route30x5,
    route30x6,
    route30x7,
    route30x8,
    route30x9,
    route30x10,
    route30x11,
    route30x12,
    route30x13,
    route30x14,
    route30x15,
    route30x16,
    route30x17,
    route30x18,
    route30x19,
    route30x20,
    route30x21,
    route30x22,
    route30x23,
    route30x24,
    route30x25,
    route30x26,
    route30x27,
    route30x28,
    route30x29,
    route30x30,
    route30x31,
    route30x32,
    route30x33,
    route30x34,
    route30x35,by simp⟩

#print axioms routeTable30_valid
end
end KiwiLean.S0047.FiniteCore
