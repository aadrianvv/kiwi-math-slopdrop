import KiwiLean.S0047.FiniteRouteAtoms27

/-! Column patterns restored from earlier source degrees at degree 29. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem routeMove29x0 : ([5,4,3,2,1]++[5,3,1]).Perm [8,6,5,3,2] ∨ ShortTurn ([5,4,3,2,1]++[5,3,1]) [8,6,5,3,2] :=
  Or.inr (by decide +kernel)

private theorem routeMove29x1 : ([8,6,5,3,2]++[3,1,1]).Perm [8,6,5,3,3,2,1,1] ∨ ShortTurn ([8,6,5,3,2]++[3,1,1]) [8,6,5,3,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route29x0 : Reach 19 [5,5,4] := by
  have H0 := Route.step (v:=[8,6,5,3,2]) (y:=[5,4]) (Route.start 5)
    routeAtom531x54 routeMove29x0 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[5,5,4]) H0
    routeAtom311x5 routeMove29x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove29x2 : ([5,4,3,2,1]++[4,3,1]).Perm [8,6,5,3,1] ∨ ShortTurn ([5,4,3,2,1]++[4,3,1]) [8,6,5,3,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove29x3 : ([8,6,5,3,1]++[3,2,1]).Perm [8,6,5,3,3,2,1,1] ∨ ShortTurn ([8,6,5,3,1]++[3,2,1]) [8,6,5,3,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route29x1 : Reach 19 [6,4,4] := by
  have H0 := Route.step (v:=[8,6,5,3,1]) (y:=[4,4]) (Route.start 5)
    routeAtom431x44 routeMove29x2 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[6,4,4]) H0
    routeAtom321x6 routeMove29x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route29x2 : Reach 19 [6,5,3] := by
  have H0 := Route.step (v:=[8,6,5,3,1]) (y:=[5,3]) (Route.start 5)
    routeAtom431x53 routeMove29x2 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[6,5,3]) H0
    routeAtom321x6 routeMove29x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route29x3 : Reach 19 [6,6,2] := by
  have H0 := Route.step (v:=[8,6,5,3,1]) (y:=[6,2]) (Route.start 5)
    routeAtom431x62 routeMove29x2 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[6,6,2]) H0
    routeAtom321x6 routeMove29x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove29x4 : ([6,4,3,2,1,1]++[3,3]).Perm [8,6,5,2,1,1] ∨ ShortTurn ([6,4,3,2,1,1]++[3,3]) [8,6,5,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove29x5 : ([8,6,5,2,1,1]++[3,3]).Perm [8,6,5,3,3,2,1,1] ∨ ShortTurn ([8,6,5,2,1,1]++[3,3]) [8,6,5,3,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route29x4 : Reach 19 [3,3,3,3] := by
  have H0 := Route.step (v:=[8,6,5,2,1,1]) (y:=[3,3]) (Route.start 7)
    routeAtom33x33 routeMove29x4 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[3,3,3,3]) H0
    routeAtom33x33 routeMove29x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove29x6 : ([6,4,3,2,1,1]++[4,3]).Perm [8,6,5,3,1,1] ∨ ShortTurn ([6,4,3,2,1,1]++[4,3]) [8,6,5,3,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove29x7 : ([8,6,5,3,1,1]++[3,2]).Perm [8,6,5,3,3,2,1,1] ∨ ShortTurn ([8,6,5,3,1,1]++[3,2]) [8,6,5,3,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route29x5 : Reach 19 [4,3,3,2] := by
  have H0 := Route.step (v:=[8,6,5,3,1,1]) (y:=[4,3]) (Route.start 7)
    routeAtom43x43 routeMove29x6 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[4,3,3,2]) H0
    routeAtom32x32 routeMove29x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove29x8 : ([6,4,3,2,1,1]++[2,2]).Perm [8,6,3,2,1,1] ∨ ShortTurn ([6,4,3,2,1,1]++[2,2]) [8,6,3,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove29x9 : ([8,6,3,2,1,1]++[5,3]).Perm [8,6,5,3,3,2,1,1] ∨ ShortTurn ([8,6,3,2,1,1]++[5,3]) [8,6,5,3,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route29x6 : Reach 19 [4,4,2,2] := by
  have H0 := Route.step (v:=[8,6,3,2,1,1]) (y:=[4]) (Route.start 7)
    routeAtom22x4 routeMove29x8 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[4,4,2,2]) H0
    routeAtom53x422 routeMove29x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route29x7 : Reach 19 [4,4,3,1] := by
  have H0 := Route.step (v:=[8,6,5,3,1,1]) (y:=[4,3]) (Route.start 7)
    routeAtom43x43 routeMove29x6 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[4,4,3,1]) H0
    routeAtom32x41 routeMove29x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove29x10 : ([5,4,3,2,1]++[3,3,1]).Perm [8,6,5,2,1] ∨ ShortTurn ([5,4,3,2,1]++[3,3,1]) [8,6,5,2,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove29x11 : ([8,6,5,2,1]++[3,3,1]).Perm [8,6,5,3,3,2,1,1] ∨ ShortTurn ([8,6,5,2,1]++[3,3,1]) [8,6,5,3,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route29x8 : Reach 19 [4,4,3,3] := by
  have H0 := Route.step (v:=[8,6,5,2,1]) (y:=[4,3]) (Route.start 5)
    routeAtom331x43 routeMove29x10 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[4,4,3,3]) H0
    routeAtom331x43 routeMove29x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route29x9 : Reach 19 [4,4,4,2] := by
  have H0 := Route.step (v:=[8,6,5,3,1]) (y:=[4,4]) (Route.start 5)
    routeAtom431x44 routeMove29x2 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[4,4,4,2]) H0
    routeAtom321x42 routeMove29x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route29x10 : Reach 19 [5,3,3,3] := by
  have H0 := Route.step (v:=[8,6,5,3,1]) (y:=[5,3]) (Route.start 5)
    routeAtom431x53 routeMove29x2 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[5,3,3,3]) H0
    routeAtom321x33 routeMove29x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route29x11 : Reach 19 [5,4,3,2] := by
  have H0 := Route.step (v:=[8,6,5,2,1]) (y:=[4,3]) (Route.start 5)
    routeAtom331x43 routeMove29x10 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[5,4,3,2]) H0
    routeAtom331x52 routeMove29x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route29x12 : Reach 19 [5,4,4,1] := by
  have H0 := Route.step (v:=[8,6,5,3,1]) (y:=[4,4]) (Route.start 5)
    routeAtom431x44 routeMove29x2 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[5,4,4,1]) H0
    routeAtom321x51 routeMove29x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route29x13 : Reach 19 [5,5,2,2] := by
  have H0 := Route.step (v:=[8,6,5,2,1]) (y:=[5,2]) (Route.start 5)
    routeAtom331x52 routeMove29x10 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[5,5,2,2]) H0
    routeAtom331x52 routeMove29x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route29x14 : Reach 19 [5,5,3,1] := by
  have H0 := Route.step (v:=[8,6,5,3,1]) (y:=[5,3]) (Route.start 5)
    routeAtom431x53 routeMove29x2 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[5,5,3,1]) H0
    routeAtom321x51 routeMove29x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route29x15 : Reach 19 [6,3,3,2] := by
  have H0 := Route.step (v:=[8,6,5,3,1]) (y:=[6,2]) (Route.start 5)
    routeAtom431x62 routeMove29x2 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[6,3,3,2]) H0
    routeAtom321x33 routeMove29x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route29x16 : Reach 19 [6,4,2,2] := by
  have H0 := Route.step (v:=[8,6,5,3,1]) (y:=[6,2]) (Route.start 5)
    routeAtom431x62 routeMove29x2 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[6,4,2,2]) H0
    routeAtom321x42 routeMove29x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route29x17 : Reach 19 [6,4,3,1] := by
  have H0 := Route.step (v:=[8,6,5,2,1]) (y:=[4,3]) (Route.start 5)
    routeAtom331x43 routeMove29x10 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[6,4,3,1]) H0
    routeAtom331x61 routeMove29x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route29x18 : Reach 19 [6,5,2,1] := by
  have H0 := Route.step (v:=[8,6,5,2,1]) (y:=[5,2]) (Route.start 5)
    routeAtom331x52 routeMove29x10 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[6,5,2,1]) H0
    routeAtom331x61 routeMove29x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route29x19 : Reach 19 [6,6,1,1] := by
  have H0 := Route.step (v:=[8,6,5,2,1]) (y:=[6,1]) (Route.start 5)
    routeAtom331x61 routeMove29x10 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[6,6,1,1]) H0
    routeAtom331x61 routeMove29x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route29x20 : Reach 19 [3,3,2,2,2] := by
  have H0 := Route.step (v:=[8,6,5,3,1,1]) (y:=[3,2,2]) (Route.start 7)
    routeAtom43x322 routeMove29x6 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[3,3,2,2,2]) H0
    routeAtom32x32 routeMove29x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route29x21 : Reach 19 [3,3,3,2,1] := by
  have H0 := Route.step (v:=[8,6,5,3,1,1]) (y:=[3,3,1]) (Route.start 7)
    routeAtom43x331 routeMove29x6 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[3,3,3,2,1]) H0
    routeAtom32x32 routeMove29x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove29x12 : ([6,4,3,2,1,1]++[5,3]).Perm [8,6,5,3,2,1] ∨ ShortTurn ([6,4,3,2,1,1]++[5,3]) [8,6,5,3,2,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove29x13 : ([8,6,5,3,2,1]++[3,1]).Perm [8,6,5,3,3,2,1,1] ∨ ShortTurn ([8,6,5,3,2,1]++[3,1]) [8,6,5,3,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route29x22 : Reach 19 [4,2,2,2,2] := by
  have H0 := Route.step (v:=[8,6,5,3,2,1]) (y:=[4,2,2]) (Route.start 7)
    routeAtom53x422 routeMove29x12 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[4,2,2,2,2]) H0
    routeAtom31x22 routeMove29x13 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route29x23 : Reach 19 [4,3,2,2,1] := by
  have H0 := Route.step (v:=[8,6,5,3,1,1]) (y:=[4,3]) (Route.start 7)
    routeAtom43x43 routeMove29x6 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[4,3,2,2,1]) H0
    routeAtom32x221 routeMove29x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route29x24 : Reach 19 [4,3,3,1,1] := by
  have H0 := Route.step (v:=[8,6,5,2,1,1]) (y:=[3,3]) (Route.start 7)
    routeAtom33x33 routeMove29x4 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[4,3,3,1,1]) H0
    routeAtom33x411 routeMove29x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route29x25 : Reach 19 [4,4,2,1,1] := by
  have H0 := Route.step (v:=[8,6,5,3,1,1]) (y:=[4,2,1]) (Route.start 7)
    routeAtom43x421 routeMove29x6 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[4,4,2,1,1]) H0
    routeAtom32x41 routeMove29x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove29x14 : ([6,4,2,2,1,1]++[4,2]).Perm [8,6,3,3,1,1] ∨ ShortTurn ([6,4,2,2,1,1]++[4,2]) [8,6,3,3,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove29x15 : ([8,6,3,3,1,1]++[5,2]).Perm [8,6,5,3,3,2,1,1] ∨ ShortTurn ([8,6,3,3,1,1]++[5,2]) [8,6,5,3,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route29x26 : Reach 19 [3,3,3,2,2] := by
  have H0 := Route.step (v:=[8,6,3,3,1,1]) (y:=[3,3]) (Route.start 6)
    routeAtom42x33 routeMove29x14 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[3,3,3,2,2]) H0
    routeAtom52x322 routeMove29x15 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove29x16 : ([6,4,2,2,1,1]++[3,2]).Perm [8,6,3,2,1,1] ∨ ShortTurn ([6,4,2,2,1,1]++[3,2]) [8,6,3,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem route29x27 : Reach 19 [4,3,2,2,2] := by
  have H0 := Route.step (v:=[8,6,3,2,1,1]) (y:=[3,2]) (Route.start 6)
    routeAtom32x32 routeMove29x16 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[4,3,2,2,2]) H0
    routeAtom53x422 routeMove29x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route29x28 : Reach 19 [4,3,3,3,1] := by
  have H0 := Route.step (v:=[8,6,5,2,1]) (y:=[4,3]) (Route.start 5)
    routeAtom331x43 routeMove29x10 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[4,3,3,3,1]) H0
    routeAtom331x331 routeMove29x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route29x29 : Reach 19 [4,4,4,1,1] := by
  have H0 := Route.step (v:=[8,6,5,3,1]) (y:=[4,4]) (Route.start 5)
    routeAtom431x44 routeMove29x2 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[4,4,4,1,1]) H0
    routeAtom321x411 routeMove29x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route29x30 : Reach 19 [5,3,2,2,2] := by
  have H0 := Route.step (v:=[8,6,5,2,1]) (y:=[5,2]) (Route.start 5)
    routeAtom331x52 routeMove29x10 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[5,3,2,2,2]) H0
    routeAtom331x322 routeMove29x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route29x31 : Reach 19 [5,3,3,2,1] := by
  have H0 := Route.step (v:=[8,6,5,2,1]) (y:=[5,2]) (Route.start 5)
    routeAtom331x52 routeMove29x10 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[5,3,3,2,1]) H0
    routeAtom331x331 routeMove29x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route29x32 : Reach 19 [5,4,2,2,1] := by
  have H0 := Route.step (v:=[8,6,5,2,1]) (y:=[5,2]) (Route.start 5)
    routeAtom331x52 routeMove29x10 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[5,4,2,2,1]) H0
    routeAtom331x421 routeMove29x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route29x33 : Reach 19 [5,4,3,1,1] := by
  have H0 := Route.step (v:=[8,6,5,2,1]) (y:=[4,3]) (Route.start 5)
    routeAtom331x43 routeMove29x10 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[5,4,3,1,1]) H0
    routeAtom331x511 routeMove29x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route29x34 : Reach 19 [5,5,2,1,1] := by
  have H0 := Route.step (v:=[8,6,5,2,1]) (y:=[5,2]) (Route.start 5)
    routeAtom331x52 routeMove29x10 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[5,5,2,1,1]) H0
    routeAtom331x511 routeMove29x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route29x35 : Reach 19 [6,2,2,2,2] := by
  have H0 := Route.step (v:=[8,6,5,3,1]) (y:=[6,2]) (Route.start 5)
    routeAtom431x62 routeMove29x2 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[6,2,2,2,2]) H0
    routeAtom321x222 routeMove29x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route29x36 : Reach 19 [6,3,2,2,1] := by
  have H0 := Route.step (v:=[8,6,5,2,1]) (y:=[6,1]) (Route.start 5)
    routeAtom331x61 routeMove29x10 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[6,3,2,2,1]) H0
    routeAtom331x322 routeMove29x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route29x37 : Reach 19 [6,3,3,1,1] := by
  have H0 := Route.step (v:=[8,6,5,2,1]) (y:=[6,1]) (Route.start 5)
    routeAtom331x61 routeMove29x10 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[6,3,3,1,1]) H0
    routeAtom331x331 routeMove29x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route29x38 : Reach 19 [6,4,2,1,1] := by
  have H0 := Route.step (v:=[8,6,5,2,1]) (y:=[6,1]) (Route.start 5)
    routeAtom331x61 routeMove29x10 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[6,4,2,1,1]) H0
    routeAtom331x421 routeMove29x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route29x39 : Reach 19 [6,5,1,1,1] := by
  have H0 := Route.step (v:=[8,6,5,2,1]) (y:=[6,1]) (Route.start 5)
    routeAtom331x61 routeMove29x10 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[6,5,1,1,1]) H0
    routeAtom331x511 routeMove29x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove29x17 : ([7,5,4,3,2,1,1]++[3]).Perm [8,6,5,3,2,1,1] ∨ ShortTurn ([7,5,4,3,2,1,1]++[3]) [8,6,5,3,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove29x18 : ([8,6,5,3,2,1,1]++[3]).Perm [8,6,5,3,3,2,1,1] ∨ ShortTurn ([8,6,5,3,2,1,1]++[3]) [8,6,5,3,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route29x40 : Reach 19 [1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,6,5,3,2,1,1]) (y:=[1,1,1]) (Route.start 13)
    routeAtom3x111 routeMove29x17 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[1,1,1,1,1,1]) H0
    routeAtom3x111 routeMove29x18 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route29x41 : Reach 19 [2,2,2,2,2,2] := by
  have H0 := Route.step (v:=[8,6,5,3,2,1]) (y:=[2,2,2,2]) (Route.start 7)
    routeAtom53x2222 routeMove29x12 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[2,2,2,2,2,2]) H0
    routeAtom31x22 routeMove29x13 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route29x42 : Reach 19 [3,2,2,2,2,1] := by
  have H0 := Route.step (v:=[8,6,5,3,1,1]) (y:=[3,2,2]) (Route.start 7)
    routeAtom43x322 routeMove29x6 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[3,2,2,2,2,1]) H0
    routeAtom32x221 routeMove29x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route29x43 : Reach 19 [3,3,2,2,1,1] := by
  have H0 := Route.step (v:=[8,6,5,2,1,1]) (y:=[3,3]) (Route.start 7)
    routeAtom33x33 routeMove29x4 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[3,3,2,2,1,1]) H0
    routeAtom33x2211 routeMove29x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route29x44 : Reach 19 [3,3,3,1,1,1] := by
  have H0 := Route.step (v:=[8,6,5,3,1,1]) (y:=[3,3,1]) (Route.start 7)
    routeAtom43x331 routeMove29x6 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[3,3,3,1,1,1]) H0
    routeAtom32x311 routeMove29x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route29x45 : Reach 19 [4,2,2,2,1,1] := by
  have H0 := Route.step (v:=[8,6,5,3,1,1]) (y:=[4,2,1]) (Route.start 7)
    routeAtom43x421 routeMove29x6 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[4,2,2,2,1,1]) H0
    routeAtom32x221 routeMove29x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route29x46 : Reach 19 [4,3,2,1,1,1] := by
  have H0 := Route.step (v:=[8,6,5,3,1,1]) (y:=[4,3]) (Route.start 7)
    routeAtom43x43 routeMove29x6 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[4,3,2,1,1,1]) H0
    routeAtom32x2111 routeMove29x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route29x47 : Reach 19 [4,4,1,1,1,1] := by
  have H0 := Route.step (v:=[8,6,5,2,1,1]) (y:=[4,1,1]) (Route.start 7)
    routeAtom33x411 routeMove29x4 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[4,4,1,1,1,1]) H0
    routeAtom33x411 routeMove29x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route29x48 : Reach 19 [3,2,2,2,2,2] := by
  have H0 := Route.step (v:=[8,6,3,2,1,1]) (y:=[3,2]) (Route.start 6)
    routeAtom32x32 routeMove29x16 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[3,2,2,2,2,2]) H0
    routeAtom53x2222 routeMove29x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route29x49 : Reach 19 [5,2,2,2,2,1] := by
  have H0 := Route.step (v:=[8,6,5,2,1]) (y:=[5,2]) (Route.start 5)
    routeAtom331x52 routeMove29x10 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[5,2,2,2,2,1]) H0
    routeAtom331x2221 routeMove29x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route29x50 : Reach 19 [5,3,2,2,1,1] := by
  have H0 := Route.step (v:=[8,6,5,2,1]) (y:=[5,2]) (Route.start 5)
    routeAtom331x52 routeMove29x10 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[5,3,2,2,1,1]) H0
    routeAtom331x3211 routeMove29x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route29x51 : Reach 19 [5,3,3,1,1,1] := by
  have H0 := Route.step (v:=[8,6,5,2,1]) (y:=[5,1,1]) (Route.start 5)
    routeAtom331x511 routeMove29x10 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[5,3,3,1,1,1]) H0
    routeAtom331x331 routeMove29x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route29x52 : Reach 19 [5,4,2,1,1,1] := by
  have H0 := Route.step (v:=[8,6,5,2,1]) (y:=[5,2]) (Route.start 5)
    routeAtom331x52 routeMove29x10 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[5,4,2,1,1,1]) H0
    routeAtom331x4111 routeMove29x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route29x53 : Reach 19 [5,5,1,1,1,1] := by
  have H0 := Route.step (v:=[8,6,5,2,1]) (y:=[5,1,1]) (Route.start 5)
    routeAtom331x511 routeMove29x10 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[5,5,1,1,1,1]) H0
    routeAtom331x511 routeMove29x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route29x54 : Reach 19 [6,2,2,2,1,1] := by
  have H0 := Route.step (v:=[8,6,5,2,1]) (y:=[6,1]) (Route.start 5)
    routeAtom331x61 routeMove29x10 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[6,2,2,2,1,1]) H0
    routeAtom331x2221 routeMove29x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route29x55 : Reach 19 [6,3,2,1,1,1] := by
  have H0 := Route.step (v:=[8,6,5,2,1]) (y:=[6,1]) (Route.start 5)
    routeAtom331x61 routeMove29x10 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[6,3,2,1,1,1]) H0
    routeAtom331x3211 routeMove29x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route29x56 : Reach 19 [6,4,1,1,1,1] := by
  have H0 := Route.step (v:=[8,6,5,2,1]) (y:=[6,1]) (Route.start 5)
    routeAtom331x61 routeMove29x10 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[6,4,1,1,1,1]) H0
    routeAtom331x4111 routeMove29x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route29x57 : Reach 19 [2,2,2,2,2,1,1] := by
  have H0 := Route.step (v:=[8,6,5,3,1,1]) (y:=[2,2,2,1]) (Route.start 7)
    routeAtom43x2221 routeMove29x6 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[2,2,2,2,2,1,1]) H0
    routeAtom32x221 routeMove29x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route29x58 : Reach 19 [3,2,2,2,1,1,1] := by
  have H0 := Route.step (v:=[8,6,5,3,1,1]) (y:=[3,2,2]) (Route.start 7)
    routeAtom43x322 routeMove29x6 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[3,2,2,2,1,1,1]) H0
    routeAtom32x2111 routeMove29x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route29x59 : Reach 19 [3,3,2,1,1,1,1] := by
  have H0 := Route.step (v:=[8,6,5,3,1,1]) (y:=[3,3,1]) (Route.start 7)
    routeAtom43x331 routeMove29x6 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[3,3,2,1,1,1,1]) H0
    routeAtom32x2111 routeMove29x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route29x60 : Reach 19 [4,2,2,1,1,1,1] := by
  have H0 := Route.step (v:=[8,6,5,2,1,1]) (y:=[4,1,1]) (Route.start 7)
    routeAtom33x411 routeMove29x4 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[4,2,2,1,1,1,1]) H0
    routeAtom33x2211 routeMove29x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route29x61 : Reach 19 [4,3,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,6,5,3,1,1]) (y:=[4,3]) (Route.start 7)
    routeAtom43x43 routeMove29x6 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[4,3,1,1,1,1,1]) H0
    routeAtom32x11111 routeMove29x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route29x62 : Reach 19 [5,2,2,2,1,1,1] := by
  have H0 := Route.step (v:=[8,6,5,2,1]) (y:=[5,2]) (Route.start 5)
    routeAtom331x52 routeMove29x10 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[5,2,2,2,1,1,1]) H0
    routeAtom331x22111 routeMove29x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route29x63 : Reach 19 [5,3,2,1,1,1,1] := by
  have H0 := Route.step (v:=[8,6,5,2,1]) (y:=[5,2]) (Route.start 5)
    routeAtom331x52 routeMove29x10 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[5,3,2,1,1,1,1]) H0
    routeAtom331x31111 routeMove29x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route29x64 : Reach 19 [5,4,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,6,5,2,1]) (y:=[5,1,1]) (Route.start 5)
    routeAtom331x511 routeMove29x10 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[5,4,1,1,1,1,1]) H0
    routeAtom331x4111 routeMove29x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove29x19 : ([5,4,3,2,1]++[4,1]).Perm [7,5,4,3,1] ∨ ShortTurn ([5,4,3,2,1]++[4,1]) [7,5,4,3,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove29x20 : ([7,5,4,3,1]++[3,2,1]).Perm [8,6,5,3,2,1,1] ∨ ShortTurn ([7,5,4,3,1]++[3,2,1]) [8,6,5,3,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem route29x65 : Reach 19 [6,2,2,1,1,1,1] := by
  have H0 := Route.step (v:=[7,5,4,3,1]) (y:=[2,2,1]) (Route.start 5)
    routeAtom41x221 routeMove29x19 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,2,1,1]) (y:=[6,2,2,1]) H0
    routeAtom321x6 routeMove29x20 (by decide +kernel)
  have H2 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[6,2,2,1,1,1,1]) H1
    routeAtom3x111 routeMove29x18 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route29x66 : Reach 19 [6,3,1,1,1,1,1] := by
  have H0 := Route.step (v:=[7,5,4,3,1]) (y:=[3,1,1]) (Route.start 5)
    routeAtom41x311 routeMove29x19 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,2,1,1]) (y:=[6,3,1,1]) H0
    routeAtom321x6 routeMove29x20 (by decide +kernel)
  have H2 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[6,3,1,1,1,1,1]) H1
    routeAtom3x111 routeMove29x18 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route29x67 : Reach 19 [2,2,2,2,1,1,1,1] := by
  have H0 := Route.step (v:=[8,6,5,2,1,1]) (y:=[2,2,1,1]) (Route.start 7)
    routeAtom33x2211 routeMove29x4 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[2,2,2,2,1,1,1,1]) H0
    routeAtom33x2211 routeMove29x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route29x68 : Reach 19 [3,2,2,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,6,5,3,1,1]) (y:=[3,2,2]) (Route.start 7)
    routeAtom43x322 routeMove29x6 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[3,2,2,1,1,1,1,1]) H0
    routeAtom32x11111 routeMove29x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove29x21 : ([5,4,3,2,1]++[5]).Perm [6,5,4,3,2] ∨ ShortTurn ([5,4,3,2,1]++[5]) [6,5,4,3,2] :=
  Or.inr (by decide +kernel)

private theorem routeMove29x22 : ([6,5,4,3,2]++[3,1,1]).Perm [8,6,5,3,2,1] ∨ ShortTurn ([6,5,4,3,2]++[3,1,1]) [8,6,5,3,2,1] :=
  Or.inr (by decide +kernel)

private theorem route29x69 : Reach 19 [5,2,2,1,1,1,1,1] := by
  have H0 := Route.step (v:=[6,5,4,3,2]) (y:=[1,1,1,1,1]) (Route.start 5)
    routeAtom5x11111 routeMove29x21 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,3,2,1]) (y:=[5,1,1,1,1,1]) H0
    routeAtom311x5 routeMove29x22 (by decide +kernel)
  have H2 := Route.step (v:=[8,6,5,3,3,2,1,1]) (y:=[5,2,2,1,1,1,1,1]) H1
    routeAtom31x22 routeMove29x13 (by decide +kernel)
  exact Route.reach H2 (by decide)

def routeTable29 : List (List ℕ) := [
  [5,5,4],
  [6,4,4],
  [6,5,3],
  [6,6,2],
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
  [3,3,2,2,2],
  [3,3,3,2,1],
  [4,2,2,2,2],
  [4,3,2,2,1],
  [4,3,3,1,1],
  [4,4,2,1,1],
  [3,3,3,2,2],
  [4,3,2,2,2],
  [4,3,3,3,1],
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
  [1,1,1,1,1,1],
  [2,2,2,2,2,2],
  [3,2,2,2,2,1],
  [3,3,2,2,1,1],
  [3,3,3,1,1,1],
  [4,2,2,2,1,1],
  [4,3,2,1,1,1],
  [4,4,1,1,1,1],
  [3,2,2,2,2,2],
  [5,2,2,2,2,1],
  [5,3,2,2,1,1],
  [5,3,3,1,1,1],
  [5,4,2,1,1,1],
  [5,5,1,1,1,1],
  [6,2,2,2,1,1],
  [6,3,2,1,1,1],
  [6,4,1,1,1,1],
  [2,2,2,2,2,1,1],
  [3,2,2,2,1,1,1],
  [3,3,2,1,1,1,1],
  [4,2,2,1,1,1,1],
  [4,3,1,1,1,1,1],
  [5,2,2,2,1,1,1],
  [5,3,2,1,1,1,1],
  [5,4,1,1,1,1,1],
  [6,2,2,1,1,1,1],
  [6,3,1,1,1,1,1],
  [2,2,2,2,1,1,1,1],
  [3,2,2,1,1,1,1,1],
  [5,2,2,1,1,1,1,1]]

theorem routeTable29_valid : ∀ w ∈ routeTable29, Reach 19 w := by
  simp only [routeTable29,List.forall_mem_cons]
  exact ⟨route29x0,
    route29x1,
    route29x2,
    route29x3,
    route29x4,
    route29x5,
    route29x6,
    route29x7,
    route29x8,
    route29x9,
    route29x10,
    route29x11,
    route29x12,
    route29x13,
    route29x14,
    route29x15,
    route29x16,
    route29x17,
    route29x18,
    route29x19,
    route29x20,
    route29x21,
    route29x22,
    route29x23,
    route29x24,
    route29x25,
    route29x26,
    route29x27,
    route29x28,
    route29x29,
    route29x30,
    route29x31,
    route29x32,
    route29x33,
    route29x34,
    route29x35,
    route29x36,
    route29x37,
    route29x38,
    route29x39,
    route29x40,
    route29x41,
    route29x42,
    route29x43,
    route29x44,
    route29x45,
    route29x46,
    route29x47,
    route29x48,
    route29x49,
    route29x50,
    route29x51,
    route29x52,
    route29x53,
    route29x54,
    route29x55,
    route29x56,
    route29x57,
    route29x58,
    route29x59,
    route29x60,
    route29x61,
    route29x62,
    route29x63,
    route29x64,
    route29x65,
    route29x66,
    route29x67,
    route29x68,
    route29x69,by simp⟩

#print axioms routeTable29_valid
end
end KiwiLean.S0047.FiniteCore
