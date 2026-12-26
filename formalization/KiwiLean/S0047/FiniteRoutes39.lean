import KiwiLean.S0047.FiniteRouteAtoms27
import KiwiLean.S0047.FiniteRouteAtoms30
import KiwiLean.S0047.FiniteRouteAtoms37

/-! Column patterns restored from earlier source degrees at degree 39. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem routeMove39x0 : ([6,5,4,4,2,1]++[5,3,1]).Perm [9,7,6,5,3,1] ∨ ShortTurn ([6,5,4,4,2,1]++[5,3,1]) [9,7,6,5,3,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove39x1 : ([9,7,6,5,3,1]++[5,2,1]).Perm [9,7,6,5,5,3,2,1,1] ∨ ShortTurn ([9,7,6,5,3,1]++[5,2,1]) [9,7,6,5,5,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route39x0 : Reach 29 [5,4,4,4] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1]) (y:=[5,4]) (Route.start 12)
    routeAtom531x54 routeMove39x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[5,4,4,4]) H0
    routeAtom521x44 routeMove39x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x1 : Reach 29 [5,5,4,3] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1]) (y:=[5,4]) (Route.start 12)
    routeAtom531x54 routeMove39x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[5,5,4,3]) H0
    routeAtom521x53 routeMove39x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x2 : Reach 29 [6,4,4,3] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1]) (y:=[6,3]) (Route.start 12)
    routeAtom531x63 routeMove39x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[6,4,4,3]) H0
    routeAtom521x44 routeMove39x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x3 : Reach 29 [6,5,3,3] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1]) (y:=[6,3]) (Route.start 12)
    routeAtom531x63 routeMove39x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[6,5,3,3]) H0
    routeAtom521x53 routeMove39x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove39x2 : ([6,5,4,4,2,1]++[4,3,1]).Perm [9,7,6,5,2,1] ∨ ShortTurn ([6,5,4,4,2,1]++[4,3,1]) [9,7,6,5,2,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove39x3 : ([9,7,6,5,2,1]++[5,3,1]).Perm [9,7,6,5,5,3,2,1,1] ∨ ShortTurn ([9,7,6,5,2,1]++[5,3,1]) [9,7,6,5,5,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route39x4 : Reach 29 [6,5,4,2] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[6,2]) (Route.start 12)
    routeAtom431x62 routeMove39x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[6,5,4,2]) H0
    routeAtom531x54 routeMove39x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x5 : Reach 29 [6,6,3,2] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[6,2]) (Route.start 12)
    routeAtom431x62 routeMove39x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[6,6,3,2]) H0
    routeAtom531x63 routeMove39x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove39x4 : ([7,5,4,4,2,1,1]++[4,2]).Perm [9,7,5,5,2,1,1] ∨ ShortTurn ([7,5,4,4,2,1,1]++[4,2]) [9,7,5,5,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove39x5 : ([9,7,5,5,2,1,1]++[6,3]).Perm [9,7,6,5,5,3,2,1,1] ∨ ShortTurn ([9,7,5,5,2,1,1]++[6,3]) [9,7,6,5,5,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route39x6 : Reach 29 [3,3,3,3,3] := by
  have H0 := Route.step (v:=[9,7,5,5,2,1,1]) (y:=[3,3]) (Route.start 14)
    routeAtom42x33 routeMove39x4 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[3,3,3,3,3]) H0
    routeAtom63x333 routeMove39x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove39x6 : ([7,5,4,4,2,1,1]++[4,3]).Perm [9,7,6,5,2,1,1] ∨ ShortTurn ([7,5,4,4,2,1,1]++[4,3]) [9,7,6,5,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove39x7 : ([9,7,6,5,2,1,1]++[5,3]).Perm [9,7,6,5,5,3,2,1,1] ∨ ShortTurn ([9,7,6,5,2,1,1]++[5,3]) [9,7,6,5,5,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route39x7 : Reach 29 [4,3,3,3,2] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1,1]) (y:=[4,3]) (Route.start 14)
    routeAtom43x43 routeMove39x6 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[4,3,3,3,2]) H0
    routeAtom53x332 routeMove39x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x8 : Reach 29 [4,4,3,2,2] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1,1]) (y:=[4,3]) (Route.start 14)
    routeAtom43x43 routeMove39x6 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[4,4,3,2,2]) H0
    routeAtom53x422 routeMove39x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x9 : Reach 29 [4,4,3,3,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1,1]) (y:=[4,3]) (Route.start 14)
    routeAtom43x43 routeMove39x6 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[4,4,3,3,1]) H0
    routeAtom53x431 routeMove39x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove39x8 : ([7,5,4,3,2,1,1]++[4,4]).Perm [9,7,6,5,2,1,1] ∨ ShortTurn ([7,5,4,3,2,1,1]++[4,4]) [9,7,6,5,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem route39x10 : Reach 29 [4,4,3,3,2] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1,1]) (y:=[4,4]) (Route.start 13)
    routeAtom44x44 routeMove39x8 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[4,4,3,3,2]) H0
    routeAtom53x332 routeMove39x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x11 : Reach 29 [4,4,4,2,2] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1,1]) (y:=[4,4]) (Route.start 13)
    routeAtom44x44 routeMove39x8 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[4,4,4,2,2]) H0
    routeAtom53x422 routeMove39x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x12 : Reach 29 [4,4,4,3,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1,1]) (y:=[4,4]) (Route.start 13)
    routeAtom44x44 routeMove39x8 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[4,4,4,3,1]) H0
    routeAtom53x431 routeMove39x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x13 : Reach 29 [4,4,3,3,3] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1]) (y:=[3,3,3]) (Route.start 12)
    routeAtom531x333 routeMove39x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[4,4,3,3,3]) H0
    routeAtom521x44 routeMove39x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x14 : Reach 29 [4,4,4,3,2] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1]) (y:=[4,3,2]) (Route.start 12)
    routeAtom531x432 routeMove39x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[4,4,4,3,2]) H0
    routeAtom521x44 routeMove39x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x15 : Reach 29 [4,4,4,4,1] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1]) (y:=[4,4,1]) (Route.start 12)
    routeAtom531x441 routeMove39x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[4,4,4,4,1]) H0
    routeAtom521x44 routeMove39x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x16 : Reach 29 [5,3,3,3,3] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1]) (y:=[3,3,3]) (Route.start 12)
    routeAtom531x333 routeMove39x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[5,3,3,3,3]) H0
    routeAtom521x53 routeMove39x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x17 : Reach 29 [5,4,3,3,2] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1]) (y:=[5,4]) (Route.start 12)
    routeAtom531x54 routeMove39x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[5,4,3,3,2]) H0
    routeAtom521x332 routeMove39x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x18 : Reach 29 [5,4,4,2,2] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1]) (y:=[5,4]) (Route.start 12)
    routeAtom531x54 routeMove39x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[5,4,4,2,2]) H0
    routeAtom521x422 routeMove39x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x19 : Reach 29 [5,4,4,3,1] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1]) (y:=[5,4]) (Route.start 12)
    routeAtom531x54 routeMove39x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[5,4,4,3,1]) H0
    routeAtom521x431 routeMove39x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x20 : Reach 29 [5,5,3,2,2] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1]) (y:=[5,2,2]) (Route.start 12)
    routeAtom531x522 routeMove39x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[5,5,3,2,2]) H0
    routeAtom521x53 routeMove39x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x21 : Reach 29 [5,5,3,3,1] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1]) (y:=[5,3,1]) (Route.start 12)
    routeAtom531x531 routeMove39x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[5,5,3,3,1]) H0
    routeAtom521x53 routeMove39x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x22 : Reach 29 [5,5,4,2,1] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1]) (y:=[5,4]) (Route.start 12)
    routeAtom531x54 routeMove39x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[5,5,4,2,1]) H0
    routeAtom521x521 routeMove39x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x23 : Reach 29 [6,3,3,3,2] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1]) (y:=[6,3]) (Route.start 12)
    routeAtom531x63 routeMove39x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[6,3,3,3,2]) H0
    routeAtom521x332 routeMove39x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x24 : Reach 29 [6,4,3,2,2] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1]) (y:=[6,3]) (Route.start 12)
    routeAtom531x63 routeMove39x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[6,4,3,2,2]) H0
    routeAtom521x422 routeMove39x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x25 : Reach 29 [6,4,3,3,1] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1]) (y:=[6,3]) (Route.start 12)
    routeAtom531x63 routeMove39x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[6,4,3,3,1]) H0
    routeAtom521x431 routeMove39x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x26 : Reach 29 [6,4,4,2,1] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1]) (y:=[6,2,1]) (Route.start 12)
    routeAtom531x621 routeMove39x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[6,4,4,2,1]) H0
    routeAtom521x44 routeMove39x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x27 : Reach 29 [6,5,2,2,2] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[6,2]) (Route.start 12)
    routeAtom431x62 routeMove39x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[6,5,2,2,2]) H0
    routeAtom531x522 routeMove39x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x28 : Reach 29 [6,5,3,2,1] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1]) (y:=[6,3]) (Route.start 12)
    routeAtom531x63 routeMove39x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[6,5,3,2,1]) H0
    routeAtom521x521 routeMove39x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x29 : Reach 29 [6,5,4,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1]) (y:=[5,4]) (Route.start 12)
    routeAtom531x54 routeMove39x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[6,5,4,1,1]) H0
    routeAtom521x611 routeMove39x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x30 : Reach 29 [6,6,2,2,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[6,2]) (Route.start 12)
    routeAtom431x62 routeMove39x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[6,6,2,2,1]) H0
    routeAtom531x621 routeMove39x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x31 : Reach 29 [6,6,3,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1]) (y:=[6,3]) (Route.start 12)
    routeAtom531x63 routeMove39x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[6,6,3,1,1]) H0
    routeAtom521x611 routeMove39x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove39x9 : ([7,5,4,4,2,1,1]++[5,3]).Perm [9,7,6,5,3,1,1] ∨ ShortTurn ([7,5,4,4,2,1,1]++[5,3]) [9,7,6,5,3,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove39x10 : ([9,7,6,5,3,1,1]++[5,2]).Perm [9,7,6,5,5,3,2,1,1] ∨ ShortTurn ([9,7,6,5,3,1,1]++[5,2]) [9,7,6,5,5,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route39x32 : Reach 29 [3,3,3,2,2,2] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1,1]) (y:=[3,3,2]) (Route.start 14)
    routeAtom53x332 routeMove39x9 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[3,3,3,2,2,2]) H0
    routeAtom52x322 routeMove39x10 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x33 : Reach 29 [3,3,3,3,2,1] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1,1]) (y:=[3,3,2]) (Route.start 14)
    routeAtom53x332 routeMove39x9 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[3,3,3,3,2,1]) H0
    routeAtom52x331 routeMove39x10 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x34 : Reach 29 [4,3,2,2,2,2] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1,1]) (y:=[4,2,2]) (Route.start 14)
    routeAtom53x422 routeMove39x9 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[4,3,2,2,2,2]) H0
    routeAtom52x322 routeMove39x10 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x35 : Reach 29 [4,3,3,2,2,1] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1,1]) (y:=[4,2,2]) (Route.start 14)
    routeAtom53x422 routeMove39x9 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[4,3,3,2,2,1]) H0
    routeAtom52x331 routeMove39x10 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x36 : Reach 29 [4,3,3,3,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1,1]) (y:=[4,3,1]) (Route.start 14)
    routeAtom53x431 routeMove39x9 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[4,3,3,3,1,1]) H0
    routeAtom52x331 routeMove39x10 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x37 : Reach 29 [4,4,2,2,2,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1,1]) (y:=[4,2,1]) (Route.start 14)
    routeAtom43x421 routeMove39x6 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[4,4,2,2,2,1]) H0
    routeAtom53x422 routeMove39x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x38 : Reach 29 [4,4,3,2,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1,1]) (y:=[4,3]) (Route.start 14)
    routeAtom43x43 routeMove39x6 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[4,4,3,2,1,1]) H0
    routeAtom53x4211 routeMove39x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove39x11 : ([7,5,4,3,2,1,1]++[5,4]).Perm [9,7,6,5,3,1,1] ∨ ShortTurn ([7,5,4,3,2,1,1]++[5,4]) [9,7,6,5,3,1,1] :=
  Or.inr (by decide +kernel)

private theorem route39x39 : Reach 29 [3,3,3,3,2,2] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1,1]) (y:=[3,3,3]) (Route.start 13)
    routeAtom54x333 routeMove39x11 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[3,3,3,3,2,2]) H0
    routeAtom52x322 routeMove39x10 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x40 : Reach 29 [4,3,3,2,2,2] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1,1]) (y:=[4,2,2]) (Route.start 13)
    routeAtom44x422 routeMove39x8 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[4,3,3,2,2,2]) H0
    routeAtom53x332 routeMove39x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x41 : Reach 29 [4,4,2,2,2,2] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1,1]) (y:=[4,4]) (Route.start 13)
    routeAtom44x44 routeMove39x8 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[4,4,2,2,2,2]) H0
    routeAtom53x2222 routeMove39x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x42 : Reach 29 [4,4,4,2,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1,1]) (y:=[4,4]) (Route.start 13)
    routeAtom44x44 routeMove39x8 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[4,4,4,2,1,1]) H0
    routeAtom53x4211 routeMove39x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x43 : Reach 29 [4,3,3,3,3,1] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1]) (y:=[3,3,3]) (Route.start 12)
    routeAtom531x333 routeMove39x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[4,3,3,3,3,1]) H0
    routeAtom521x431 routeMove39x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x44 : Reach 29 [5,3,3,2,2,2] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1]) (y:=[5,2,2]) (Route.start 12)
    routeAtom531x522 routeMove39x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[5,3,3,2,2,2]) H0
    routeAtom521x332 routeMove39x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove39x12 : ([9,7,6,5,2,1]++[5,3]).Perm [9,7,6,5,5,3,2,1] ∨ ShortTurn ([9,7,6,5,2,1]++[5,3]) [9,7,6,5,5,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem routeMove39x13 : ([9,7,6,5,5,3,2,1]++[1]).Perm [9,7,6,5,5,3,2,1,1] ∨ ShortTurn ([9,7,6,5,5,3,2,1]++[1]) [9,7,6,5,5,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route39x45 : Reach 29 [5,3,3,3,2,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[5,3]) (Route.start 12)
    routeAtom431x53 routeMove39x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1]) (y:=[5,3,3,3,2]) H0
    routeAtom53x332 routeMove39x12 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[5,3,3,3,2,1]) H1
    routeAtom1x1 routeMove39x13 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route39x46 : Reach 29 [5,4,2,2,2,2] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1]) (y:=[5,4]) (Route.start 12)
    routeAtom531x54 routeMove39x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[5,4,2,2,2,2]) H0
    routeAtom521x2222 routeMove39x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x47 : Reach 29 [5,4,3,2,2,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[5,3]) (Route.start 12)
    routeAtom431x53 routeMove39x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1]) (y:=[5,4,3,2,2]) H0
    routeAtom53x422 routeMove39x12 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[5,4,3,2,2,1]) H1
    routeAtom1x1 routeMove39x13 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route39x48 : Reach 29 [5,4,3,3,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[5,3]) (Route.start 12)
    routeAtom431x53 routeMove39x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1]) (y:=[5,4,3,3,1]) H0
    routeAtom53x431 routeMove39x12 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[5,4,3,3,1,1]) H1
    routeAtom1x1 routeMove39x13 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route39x49 : Reach 29 [5,4,4,2,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1]) (y:=[5,4]) (Route.start 12)
    routeAtom531x54 routeMove39x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[5,4,4,2,1,1]) H0
    routeAtom521x4211 routeMove39x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x50 : Reach 29 [5,5,2,2,2,1] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1]) (y:=[5,2,2]) (Route.start 12)
    routeAtom531x522 routeMove39x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[5,5,2,2,2,1]) H0
    routeAtom521x521 routeMove39x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x51 : Reach 29 [5,5,3,2,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1]) (y:=[5,3,1]) (Route.start 12)
    routeAtom531x531 routeMove39x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[5,5,3,2,1,1]) H0
    routeAtom521x521 routeMove39x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x52 : Reach 29 [5,5,4,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1]) (y:=[5,4]) (Route.start 12)
    routeAtom531x54 routeMove39x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[5,5,4,1,1,1]) H0
    routeAtom521x5111 routeMove39x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x53 : Reach 29 [6,3,2,2,2,2] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1]) (y:=[6,3]) (Route.start 12)
    routeAtom531x63 routeMove39x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[6,3,2,2,2,2]) H0
    routeAtom521x2222 routeMove39x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x54 : Reach 29 [6,3,3,2,2,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[6,2]) (Route.start 12)
    routeAtom431x62 routeMove39x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1]) (y:=[6,3,3,2,2]) H0
    routeAtom53x332 routeMove39x12 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[6,3,3,2,2,1]) H1
    routeAtom1x1 routeMove39x13 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route39x55 : Reach 29 [6,3,3,3,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1]) (y:=[6,3]) (Route.start 12)
    routeAtom531x63 routeMove39x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[6,3,3,3,1,1]) H0
    routeAtom521x3311 routeMove39x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x56 : Reach 29 [6,4,2,2,2,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[6,2]) (Route.start 12)
    routeAtom431x62 routeMove39x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1]) (y:=[6,4,2,2,2]) H0
    routeAtom53x422 routeMove39x12 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[6,4,2,2,2,1]) H1
    routeAtom1x1 routeMove39x13 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route39x57 : Reach 29 [6,4,3,2,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[6,2]) (Route.start 12)
    routeAtom431x62 routeMove39x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1]) (y:=[6,4,3,2,1]) H0
    routeAtom53x431 routeMove39x12 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[6,4,3,2,1,1]) H1
    routeAtom1x1 routeMove39x13 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route39x58 : Reach 29 [6,4,4,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1]) (y:=[4,4,1]) (Route.start 12)
    routeAtom531x441 routeMove39x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[6,4,4,1,1,1]) H0
    routeAtom521x611 routeMove39x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x59 : Reach 29 [6,5,2,2,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1]) (y:=[5,2,2]) (Route.start 12)
    routeAtom531x522 routeMove39x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[6,5,2,2,1,1]) H0
    routeAtom521x611 routeMove39x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x60 : Reach 29 [6,5,3,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1]) (y:=[6,3]) (Route.start 12)
    routeAtom531x63 routeMove39x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[6,5,3,1,1,1]) H0
    routeAtom521x5111 routeMove39x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x61 : Reach 29 [6,6,2,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1]) (y:=[6,2,1]) (Route.start 12)
    routeAtom531x621 routeMove39x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[6,6,2,1,1,1]) H0
    routeAtom521x611 routeMove39x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove39x14 : ([7,6,5,4,3,2,1]++[4,1]).Perm [9,7,6,5,3,2,1] ∨ ShortTurn ([7,6,5,4,3,2,1]++[4,1]) [9,7,6,5,3,2,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove39x15 : ([9,7,6,5,3,2,1]++[5,1]).Perm [9,7,6,5,5,3,2,1,1] ∨ ShortTurn ([9,7,6,5,3,2,1]++[5,1]) [9,7,6,5,5,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route39x62 : Reach 29 [2,2,2,2,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,3,2,1]) (y:=[2,2,1]) (Route.start 18)
    routeAtom41x221 routeMove39x14 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[2,2,2,2,1,1,1]) H0
    routeAtom51x2211 routeMove39x15 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x63 : Reach 29 [3,2,2,1,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,3,2,1]) (y:=[2,2,1]) (Route.start 18)
    routeAtom41x221 routeMove39x14 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[3,2,2,1,1,1,1]) H0
    routeAtom51x3111 routeMove39x15 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x64 : Reach 29 [3,3,1,1,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,3,2,1]) (y:=[3,1,1]) (Route.start 18)
    routeAtom41x311 routeMove39x14 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[3,3,1,1,1,1,1]) H0
    routeAtom51x3111 routeMove39x15 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x65 : Reach 29 [3,2,2,2,2,2,2] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1,1]) (y:=[2,2,2,2]) (Route.start 14)
    routeAtom53x2222 routeMove39x9 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[3,2,2,2,2,2,2]) H0
    routeAtom52x322 routeMove39x10 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x66 : Reach 29 [3,3,2,2,2,2,1] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1,1]) (y:=[3,3,2]) (Route.start 14)
    routeAtom53x332 routeMove39x9 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[3,3,2,2,2,2,1]) H0
    routeAtom52x2221 routeMove39x10 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x67 : Reach 29 [3,3,3,2,2,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1,1]) (y:=[3,3,2]) (Route.start 14)
    routeAtom53x332 routeMove39x9 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[3,3,3,2,2,1,1]) H0
    routeAtom52x3211 routeMove39x10 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x68 : Reach 29 [3,3,3,3,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1,1]) (y:=[3,3,1,1]) (Route.start 14)
    routeAtom53x3311 routeMove39x9 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[3,3,3,3,1,1,1]) H0
    routeAtom52x331 routeMove39x10 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x69 : Reach 29 [4,2,2,2,2,2,1] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1,1]) (y:=[4,2,2]) (Route.start 14)
    routeAtom53x422 routeMove39x9 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[4,2,2,2,2,2,1]) H0
    routeAtom52x2221 routeMove39x10 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x70 : Reach 29 [4,3,2,2,2,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1,1]) (y:=[4,2,2]) (Route.start 14)
    routeAtom53x422 routeMove39x9 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[4,3,2,2,2,1,1]) H0
    routeAtom52x3211 routeMove39x10 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x71 : Reach 29 [4,3,3,2,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1,1]) (y:=[3,3,2]) (Route.start 14)
    routeAtom53x332 routeMove39x9 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[4,3,3,2,1,1,1]) H0
    routeAtom52x4111 routeMove39x10 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x72 : Reach 29 [4,4,2,2,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1,1]) (y:=[4,2,2]) (Route.start 14)
    routeAtom53x422 routeMove39x9 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[4,4,2,2,1,1,1]) H0
    routeAtom52x4111 routeMove39x10 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x73 : Reach 29 [4,4,3,1,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1,1]) (y:=[4,3,1]) (Route.start 14)
    routeAtom53x431 routeMove39x9 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[4,4,3,1,1,1,1]) H0
    routeAtom52x4111 routeMove39x10 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x74 : Reach 29 [3,3,2,2,2,2,2] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1,1]) (y:=[2,2,2,2]) (Route.start 13)
    routeAtom44x2222 routeMove39x8 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[3,3,2,2,2,2,2]) H0
    routeAtom53x332 routeMove39x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x75 : Reach 29 [4,2,2,2,2,2,2] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1,1]) (y:=[4,2,2]) (Route.start 13)
    routeAtom44x422 routeMove39x8 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[4,2,2,2,2,2,2]) H0
    routeAtom53x2222 routeMove39x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x76 : Reach 29 [4,4,4,1,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1,1]) (y:=[4,4]) (Route.start 13)
    routeAtom44x44 routeMove39x8 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[4,4,4,1,1,1,1]) H0
    routeAtom53x41111 routeMove39x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x77 : Reach 29 [5,2,2,2,2,2,2] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1]) (y:=[5,2,2]) (Route.start 12)
    routeAtom531x522 routeMove39x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[5,2,2,2,2,2,2]) H0
    routeAtom521x2222 routeMove39x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x78 : Reach 29 [5,3,2,2,2,2,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[5,3]) (Route.start 12)
    routeAtom431x53 routeMove39x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1]) (y:=[5,3,2,2,2,2]) H0
    routeAtom53x2222 routeMove39x12 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[5,3,2,2,2,2,1]) H1
    routeAtom1x1 routeMove39x13 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route39x79 : Reach 29 [5,3,3,2,2,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[5,3]) (Route.start 12)
    routeAtom431x53 routeMove39x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1]) (y:=[5,3,3,2,2,1]) H0
    routeAtom53x3221 routeMove39x12 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[5,3,3,2,2,1,1]) H1
    routeAtom1x1 routeMove39x13 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route39x80 : Reach 29 [5,3,3,3,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[5,3]) (Route.start 12)
    routeAtom431x53 routeMove39x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1]) (y:=[5,3,3,3,1,1]) H0
    routeAtom53x3311 routeMove39x12 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[5,3,3,3,1,1,1]) H1
    routeAtom1x1 routeMove39x13 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route39x81 : Reach 29 [5,4,2,2,2,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[5,2,1]) (Route.start 12)
    routeAtom431x521 routeMove39x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1]) (y:=[5,4,2,2,2,1]) H0
    routeAtom53x422 routeMove39x12 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[5,4,2,2,2,1,1]) H1
    routeAtom1x1 routeMove39x13 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route39x82 : Reach 29 [5,4,3,2,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[5,3]) (Route.start 12)
    routeAtom431x53 routeMove39x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1]) (y:=[5,4,3,2,1,1]) H0
    routeAtom53x4211 routeMove39x12 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[5,4,3,2,1,1,1]) H1
    routeAtom1x1 routeMove39x13 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem routeMove39x16 : ([6,5,4,4,2,1]++[6,2,1]).Perm [9,7,5,5,3,2] ∨ ShortTurn ([6,5,4,4,2,1]++[6,2,1]) [9,7,5,5,3,2] :=
  Or.inr (by decide +kernel)

private theorem routeMove39x17 : ([9,7,5,5,3,2]++[6,1,1]).Perm [9,7,6,5,5,3,2,1,1] ∨ ShortTurn ([9,7,5,5,3,2]++[6,1,1]) [9,7,6,5,5,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route39x83 : Reach 29 [5,4,4,1,1,1,1] := by
  have H0 := Route.step (v:=[9,7,5,5,3,2]) (y:=[4,4,1]) (Route.start 12)
    routeAtom621x441 routeMove39x16 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[5,4,4,1,1,1,1]) H0
    routeAtom611x5111 routeMove39x17 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x84 : Reach 29 [5,5,2,2,1,1,1] := by
  have H0 := Route.step (v:=[9,7,5,5,3,2]) (y:=[5,2,2]) (Route.start 12)
    routeAtom621x522 routeMove39x16 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[5,5,2,2,1,1,1]) H0
    routeAtom611x5111 routeMove39x17 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x85 : Reach 29 [5,5,3,1,1,1,1] := by
  have H0 := Route.step (v:=[9,7,5,5,3,2]) (y:=[5,3,1]) (Route.start 12)
    routeAtom621x531 routeMove39x16 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[5,5,3,1,1,1,1]) H0
    routeAtom611x5111 routeMove39x17 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x86 : Reach 29 [6,2,2,2,2,2,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[6,2]) (Route.start 12)
    routeAtom431x62 routeMove39x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1]) (y:=[6,2,2,2,2,2]) H0
    routeAtom53x2222 routeMove39x12 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[6,2,2,2,2,2,1]) H1
    routeAtom1x1 routeMove39x13 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route39x87 : Reach 29 [6,3,2,2,2,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[6,2]) (Route.start 12)
    routeAtom431x62 routeMove39x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1]) (y:=[6,3,2,2,2,1]) H0
    routeAtom53x3221 routeMove39x12 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[6,3,2,2,2,1,1]) H1
    routeAtom1x1 routeMove39x13 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route39x88 : Reach 29 [6,3,3,2,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[6,2]) (Route.start 12)
    routeAtom431x62 routeMove39x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1]) (y:=[6,3,3,2,1,1]) H0
    routeAtom53x3311 routeMove39x12 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[6,3,3,2,1,1,1]) H1
    routeAtom1x1 routeMove39x13 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route39x89 : Reach 29 [6,4,2,2,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[6,2]) (Route.start 12)
    routeAtom431x62 routeMove39x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1]) (y:=[6,4,2,2,1,1]) H0
    routeAtom53x4211 routeMove39x12 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[6,4,2,2,1,1,1]) H1
    routeAtom1x1 routeMove39x13 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route39x90 : Reach 29 [6,4,3,1,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[6,1,1]) (Route.start 12)
    routeAtom431x611 routeMove39x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1]) (y:=[6,4,3,1,1,1]) H0
    routeAtom53x431 routeMove39x12 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[6,4,3,1,1,1,1]) H1
    routeAtom1x1 routeMove39x13 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route39x91 : Reach 29 [6,5,2,1,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1]) (y:=[6,2,1]) (Route.start 12)
    routeAtom531x621 routeMove39x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[6,5,2,1,1,1,1]) H0
    routeAtom521x5111 routeMove39x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x92 : Reach 29 [6,6,1,1,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1]) (y:=[6,1,1,1]) (Route.start 12)
    routeAtom531x6111 routeMove39x0 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[6,6,1,1,1,1,1]) H0
    routeAtom521x611 routeMove39x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x93 : Reach 29 [2,2,2,1,1,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,3,2,1]) (y:=[2,2,1]) (Route.start 18)
    routeAtom41x221 routeMove39x14 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[2,2,2,1,1,1,1,1]) H0
    routeAtom51x21111 routeMove39x15 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x94 : Reach 29 [3,2,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,3,2,1]) (y:=[3,1,1]) (Route.start 18)
    routeAtom41x311 routeMove39x14 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[3,2,1,1,1,1,1,1]) H0
    routeAtom51x21111 routeMove39x15 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x95 : Reach 29 [2,2,2,2,2,2,2,1] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1,1]) (y:=[2,2,2,2]) (Route.start 14)
    routeAtom53x2222 routeMove39x9 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[2,2,2,2,2,2,2,1]) H0
    routeAtom52x2221 routeMove39x10 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x96 : Reach 29 [3,2,2,2,2,2,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1,1]) (y:=[2,2,2,2]) (Route.start 14)
    routeAtom53x2222 routeMove39x9 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[3,2,2,2,2,2,1,1]) H0
    routeAtom52x3211 routeMove39x10 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x97 : Reach 29 [3,3,2,2,2,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1,1]) (y:=[3,3,2]) (Route.start 14)
    routeAtom53x332 routeMove39x9 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[3,3,2,2,2,1,1,1]) H0
    routeAtom52x22111 routeMove39x10 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x98 : Reach 29 [3,3,3,2,1,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1,1]) (y:=[3,3,2]) (Route.start 14)
    routeAtom53x332 routeMove39x9 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[3,3,3,2,1,1,1,1]) H0
    routeAtom52x31111 routeMove39x10 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x99 : Reach 29 [4,4,2,1,1,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1,1]) (y:=[4,2,1,1]) (Route.start 14)
    routeAtom53x4211 routeMove39x9 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[4,4,2,1,1,1,1,1]) H0
    routeAtom52x4111 routeMove39x10 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x100 : Reach 29 [2,2,2,2,2,2,2,2] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1,1]) (y:=[2,2,2,2]) (Route.start 13)
    routeAtom44x2222 routeMove39x8 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[2,2,2,2,2,2,2,2]) H0
    routeAtom53x2222 routeMove39x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x101 : Reach 29 [5,2,2,2,2,2,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[5,2,1]) (Route.start 12)
    routeAtom431x521 routeMove39x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1]) (y:=[5,2,2,2,2,2,1]) H0
    routeAtom53x2222 routeMove39x12 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[5,2,2,2,2,2,1,1]) H1
    routeAtom1x1 routeMove39x13 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route39x102 : Reach 29 [5,3,2,2,2,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[5,3]) (Route.start 12)
    routeAtom431x53 routeMove39x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1]) (y:=[5,3,2,2,2,1,1]) H0
    routeAtom53x22211 routeMove39x12 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[5,3,2,2,2,1,1,1]) H1
    routeAtom1x1 routeMove39x13 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route39x103 : Reach 29 [5,3,3,2,1,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[5,3]) (Route.start 12)
    routeAtom431x53 routeMove39x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1]) (y:=[5,3,3,2,1,1,1]) H0
    routeAtom53x32111 routeMove39x12 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[5,3,3,2,1,1,1,1]) H1
    routeAtom1x1 routeMove39x13 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route39x104 : Reach 29 [5,4,2,2,1,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[5,2,1]) (Route.start 12)
    routeAtom431x521 routeMove39x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1]) (y:=[5,4,2,2,1,1,1]) H0
    routeAtom53x4211 routeMove39x12 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[5,4,2,2,1,1,1,1]) H1
    routeAtom1x1 routeMove39x13 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route39x105 : Reach 29 [5,4,3,1,1,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[5,3]) (Route.start 12)
    routeAtom431x53 routeMove39x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1]) (y:=[5,4,3,1,1,1,1]) H0
    routeAtom53x41111 routeMove39x12 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[5,4,3,1,1,1,1,1]) H1
    routeAtom1x1 routeMove39x13 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route39x106 : Reach 29 [5,5,2,1,1,1,1,1] := by
  have H0 := Route.step (v:=[9,7,5,5,3,2]) (y:=[5,2,1,1]) (Route.start 12)
    routeAtom621x5211 routeMove39x16 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[5,5,2,1,1,1,1,1]) H0
    routeAtom611x5111 routeMove39x17 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x107 : Reach 29 [6,4,2,1,1,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[6,2]) (Route.start 12)
    routeAtom431x62 routeMove39x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1]) (y:=[6,4,2,1,1,1,1]) H0
    routeAtom53x41111 routeMove39x12 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[6,4,2,1,1,1,1,1]) H1
    routeAtom1x1 routeMove39x13 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route39x108 : Reach 29 [6,5,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[9,7,5,5,3,2]) (y:=[6,1,1,1]) (Route.start 12)
    routeAtom621x6111 routeMove39x16 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[6,5,1,1,1,1,1,1]) H0
    routeAtom611x5111 routeMove39x17 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove39x18 : ([8,6,5,4,3,2,1,1]++[4]).Perm [9,7,6,5,3,2,1,1] ∨ ShortTurn ([8,6,5,4,3,2,1,1]++[4]) [9,7,6,5,3,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove39x19 : ([9,7,6,5,3,2,1,1]++[5]).Perm [9,7,6,5,5,3,2,1,1] ∨ ShortTurn ([9,7,6,5,3,2,1,1]++[5]) [9,7,6,5,5,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route39x109 : Reach 29 [1,1,1,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,3,2,1,1]) (y:=[1,1,1,1]) (Route.start 20)
    routeAtom4x1111 routeMove39x18 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[1,1,1,1,1,1,1,1,1]) H0
    routeAtom5x11111 routeMove39x19 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove39x20 : ([9,7,6,5,3,2,1]++[5]).Perm [9,7,6,5,5,3,2,1] ∨ ShortTurn ([9,7,6,5,3,2,1]++[5]) [9,7,6,5,5,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem route39x110 : Reach 29 [2,2,1,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,3,2,1]) (y:=[2,2,1]) (Route.start 18)
    routeAtom41x221 routeMove39x14 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1]) (y:=[2,2,1,1,1,1,1,1]) H0
    routeAtom5x11111 routeMove39x20 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[2,2,1,1,1,1,1,1,1]) H1
    routeAtom1x1 routeMove39x13 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route39x111 : Reach 29 [3,1,1,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,3,2,1]) (y:=[3,1,1]) (Route.start 18)
    routeAtom41x311 routeMove39x14 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1]) (y:=[3,1,1,1,1,1,1,1]) H0
    routeAtom5x11111 routeMove39x20 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[3,1,1,1,1,1,1,1,1]) H1
    routeAtom1x1 routeMove39x13 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route39x112 : Reach 29 [4,4,1,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1,1]) (y:=[4,1,1,1,1]) (Route.start 14)
    routeAtom53x41111 routeMove39x9 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[4,4,1,1,1,1,1,1,1]) H0
    routeAtom52x4111 routeMove39x10 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x113 : Reach 29 [5,4,2,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[5,2,1]) (Route.start 12)
    routeAtom431x521 routeMove39x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1]) (y:=[5,4,2,1,1,1,1,1]) H0
    routeAtom53x41111 routeMove39x12 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[5,4,2,1,1,1,1,1,1]) H1
    routeAtom1x1 routeMove39x13 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route39x114 : Reach 29 [5,5,1,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[9,7,5,5,3,2]) (y:=[5,1,1,1,1]) (Route.start 12)
    routeAtom621x51111 routeMove39x16 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[5,5,1,1,1,1,1,1,1]) H0
    routeAtom611x5111 routeMove39x17 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route39x115 : Reach 29 [6,4,1,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[6,1,1]) (Route.start 12)
    routeAtom431x611 routeMove39x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1]) (y:=[6,4,1,1,1,1,1,1]) H0
    routeAtom53x41111 routeMove39x12 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[6,4,1,1,1,1,1,1,1]) H1
    routeAtom1x1 routeMove39x13 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem routeMove39x21 : ([6,4,3,2,1,1]++[4,4]).Perm [8,6,5,4,1,1] ∨ ShortTurn ([6,4,3,2,1,1]++[4,4]) [8,6,5,4,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove39x22 : ([8,6,5,4,1,1]++[4,3,2]).Perm [9,7,6,5,3,2,1,1] ∨ ShortTurn ([8,6,5,4,1,1]++[4,3,2]) [9,7,6,5,3,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem route39x116 : Reach 29 [8,4,4,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1,1]) (y:=[4,4]) (Route.start 7)
    routeAtom44x44 routeMove39x21 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,3,2,1,1]) (y:=[8,4,4,1]) H0
    routeAtom432x81 routeMove39x22 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[8,4,4,1,1,1,1,1,1]) H1
    routeAtom5x11111 routeMove39x19 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem routeMove39x23 : ([6,4,3,2,1,1]++[3,3,3]).Perm [9,7,6,2,1,1] ∨ ShortTurn ([6,4,3,2,1,1]++[3,3,3]) [9,7,6,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove39x24 : ([9,7,6,2,1,1]++[5,3]).Perm [9,7,6,5,3,2,1,1] ∨ ShortTurn ([9,7,6,2,1,1]++[5,3]) [9,7,6,5,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route39x117 : Reach 29 [9,4,2,2,1,1,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,2,1,1]) (y:=[9]) (Route.start 7)
    routeAtom333x9 routeMove39x23 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,3,2,1,1]) (y:=[9,4,2,2]) H0
    routeAtom53x422 routeMove39x24 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[9,4,2,2,1,1,1,1,1]) H1
    routeAtom5x11111 routeMove39x19 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route39x118 : Reach 29 [9,4,3,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,2,1,1]) (y:=[9]) (Route.start 7)
    routeAtom333x9 routeMove39x23 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,3,2,1,1]) (y:=[9,4,3,1]) H0
    routeAtom53x431 routeMove39x24 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[9,4,3,1,1,1,1,1,1]) H1
    routeAtom5x11111 routeMove39x19 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem routeMove39x25 : ([5,4,3,2,1]++[3,3,3]).Perm [8,7,6,2,1] ∨ ShortTurn ([5,4,3,2,1]++[3,3,3]) [8,7,6,2,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove39x26 : ([8,7,6,2,1]++[5,3,1]).Perm [8,7,6,5,3,2,1,1] ∨ ShortTurn ([8,7,6,2,1]++[5,3,1]) [8,7,6,5,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem routeMove39x27 : ([8,7,6,5,3,2,1,1]++[5]).Perm [9,7,6,5,5,3,2,1] ∨ ShortTurn ([8,7,6,5,3,2,1,1]++[5]) [9,7,6,5,5,3,2,1] :=
  Or.inr (by decide +kernel)

private theorem route39x119 : Reach 29 [9,5,4,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove39x25 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,5,3,2,1,1]) (y:=[9,5,4]) H0
    routeAtom531x54 routeMove39x26 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,6,5,5,3,2,1]) (y:=[9,5,4,1,1,1,1,1]) H1
    routeAtom5x11111 routeMove39x27 (by decide +kernel)
  have H3 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[9,5,4,1,1,1,1,1,1]) H2
    routeAtom1x1 routeMove39x13 (by decide +kernel)
  exact Route.reach H3 (by decide)

private theorem route39x120 : Reach 29 [9,6,3,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove39x25 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,5,3,2,1,1]) (y:=[9,6,3]) H0
    routeAtom531x63 routeMove39x26 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,6,5,5,3,2,1]) (y:=[9,6,3,1,1,1,1,1]) H1
    routeAtom5x11111 routeMove39x27 (by decide +kernel)
  have H3 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[9,6,3,1,1,1,1,1,1]) H2
    routeAtom1x1 routeMove39x13 (by decide +kernel)
  exact Route.reach H3 (by decide)

private theorem route39x121 : Reach 29 [5,4,1,1,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,5,2,1]) (y:=[5,1,1,1]) (Route.start 12)
    routeAtom431x5111 routeMove39x2 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,5,3,2,1]) (y:=[5,4,1,1,1,1,1,1,1]) H0
    routeAtom53x41111 routeMove39x12 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[5,4,1,1,1,1,1,1,1,1]) H1
    routeAtom1x1 routeMove39x13 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem routeMove39x28 : ([6,4,3,2,1,1]++[3,3,2]).Perm [9,7,5,2,1,1] ∨ ShortTurn ([6,4,3,2,1,1]++[3,3,2]) [9,7,5,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove39x29 : ([9,7,5,2,1,1]++[5,3]).Perm [9,7,5,5,3,2,1,1] ∨ ShortTurn ([9,7,5,2,1,1]++[5,3]) [9,7,5,5,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem routeMove39x30 : ([9,7,5,5,3,2,1,1]++[6]).Perm [9,7,6,5,5,3,2,1,1] ∨ ShortTurn ([9,7,5,5,3,2,1,1]++[6]) [9,7,6,5,5,3,2,1,1] :=
  Or.inl (by decide +kernel)

private theorem route39x122 : Reach 29 [8,4,2,2,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[8]) (Route.start 7)
    routeAtom332x8 routeMove39x28 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,5,3,2,1,1]) (y:=[8,4,2,2]) H0
    routeAtom53x422 routeMove39x29 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[8,4,2,2,1,1,1,1,1,1]) H1
    routeAtom6x111111 routeMove39x30 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route39x123 : Reach 29 [8,4,3,1,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[8]) (Route.start 7)
    routeAtom332x8 routeMove39x28 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,5,3,2,1,1]) (y:=[8,4,3,1]) H0
    routeAtom53x431 routeMove39x29 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[8,4,3,1,1,1,1,1,1,1]) H1
    routeAtom6x111111 routeMove39x30 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route39x124 : Reach 29 [9,4,2,1,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[9,7,6,2,1,1]) (y:=[9]) (Route.start 7)
    routeAtom333x9 routeMove39x23 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,3,2,1,1]) (y:=[9,4,2,1,1]) H0
    routeAtom53x4211 routeMove39x24 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[9,4,2,1,1,1,1,1,1,1]) H1
    routeAtom5x11111 routeMove39x19 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem routeMove39x31 : ([5,4,3,2,1]++[4,4,1]).Perm [8,6,5,4,1] ∨ ShortTurn ([5,4,3,2,1]++[4,4,1]) [8,6,5,4,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove39x32 : ([8,6,5,4,1]++[4,2,2,1]).Perm [9,7,5,5,3,2,1,1] ∨ ShortTurn ([8,6,5,4,1]++[4,2,2,1]) [9,7,5,5,3,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem route39x125 : Reach 29 [8,5,4,1,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove39x31 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,5,3,2,1,1]) (y:=[8,5,4,1]) H0
    routeAtom4221x81 routeMove39x32 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[8,5,4,1,1,1,1,1,1,1]) H1
    routeAtom6x111111 routeMove39x30 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route39x126 : Reach 29 [8,6,3,1,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[6,3]) (Route.start 5)
    routeAtom441x63 routeMove39x31 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,5,3,2,1,1]) (y:=[8,6,3,1]) H0
    routeAtom4221x81 routeMove39x32 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[8,6,3,1,1,1,1,1,1,1]) H1
    routeAtom6x111111 routeMove39x30 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route39x127 : Reach 29 [9,5,2,2,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove39x25 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,5,3,2,1,1]) (y:=[9,5,2,2]) H0
    routeAtom531x522 routeMove39x26 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,6,5,5,3,2,1]) (y:=[9,5,2,2,1,1,1,1,1]) H1
    routeAtom5x11111 routeMove39x27 (by decide +kernel)
  have H3 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[9,5,2,2,1,1,1,1,1,1]) H2
    routeAtom1x1 routeMove39x13 (by decide +kernel)
  exact Route.reach H3 (by decide)

private theorem route39x128 : Reach 29 [9,5,3,1,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove39x25 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,5,3,2,1,1]) (y:=[9,5,3,1]) H0
    routeAtom531x531 routeMove39x26 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,6,5,5,3,2,1]) (y:=[9,5,3,1,1,1,1,1,1]) H1
    routeAtom5x11111 routeMove39x27 (by decide +kernel)
  have H3 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[9,5,3,1,1,1,1,1,1,1]) H2
    routeAtom1x1 routeMove39x13 (by decide +kernel)
  exact Route.reach H3 (by decide)

private theorem route39x129 : Reach 29 [9,6,2,1,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove39x25 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,5,3,2,1,1]) (y:=[9,6,2,1]) H0
    routeAtom531x621 routeMove39x26 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,6,5,5,3,2,1]) (y:=[9,6,2,1,1,1,1,1,1]) H1
    routeAtom5x11111 routeMove39x27 (by decide +kernel)
  have H3 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[9,6,2,1,1,1,1,1,1,1]) H2
    routeAtom1x1 routeMove39x13 (by decide +kernel)
  exact Route.reach H3 (by decide)

private theorem route39x130 : Reach 29 [8,4,2,1,1,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[8]) (Route.start 7)
    routeAtom332x8 routeMove39x28 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,5,3,2,1,1]) (y:=[8,4,2,1,1]) H0
    routeAtom53x4211 routeMove39x29 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[8,4,2,1,1,1,1,1,1,1,1]) H1
    routeAtom6x111111 routeMove39x30 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route39x131 : Reach 29 [8,6,2,1,1,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[6,2,1]) (Route.start 5)
    routeAtom441x621 routeMove39x31 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,5,3,2,1,1]) (y:=[8,6,2,1,1]) H0
    routeAtom4221x81 routeMove39x32 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[8,6,2,1,1,1,1,1,1,1,1]) H1
    routeAtom6x111111 routeMove39x30 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route39x132 : Reach 29 [9,5,2,1,1,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove39x25 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,5,3,2,1,1]) (y:=[9,5,2,1,1]) H0
    routeAtom531x5211 routeMove39x26 (by decide +kernel)
  have H2 := Route.step (v:=[9,7,6,5,5,3,2,1]) (y:=[9,5,2,1,1,1,1,1,1,1]) H1
    routeAtom5x11111 routeMove39x27 (by decide +kernel)
  have H3 := Route.step (v:=[9,7,6,5,5,3,2,1,1]) (y:=[9,5,2,1,1,1,1,1,1,1,1]) H2
    routeAtom1x1 routeMove39x13 (by decide +kernel)
  exact Route.reach H3 (by decide)

def routeTable39 : List (List ℕ) := [
  [5,4,4,4],
  [5,5,4,3],
  [6,4,4,3],
  [6,5,3,3],
  [6,5,4,2],
  [6,6,3,2],
  [3,3,3,3,3],
  [4,3,3,3,2],
  [4,4,3,2,2],
  [4,4,3,3,1],
  [4,4,3,3,2],
  [4,4,4,2,2],
  [4,4,4,3,1],
  [4,4,3,3,3],
  [4,4,4,3,2],
  [4,4,4,4,1],
  [5,3,3,3,3],
  [5,4,3,3,2],
  [5,4,4,2,2],
  [5,4,4,3,1],
  [5,5,3,2,2],
  [5,5,3,3,1],
  [5,5,4,2,1],
  [6,3,3,3,2],
  [6,4,3,2,2],
  [6,4,3,3,1],
  [6,4,4,2,1],
  [6,5,2,2,2],
  [6,5,3,2,1],
  [6,5,4,1,1],
  [6,6,2,2,1],
  [6,6,3,1,1],
  [3,3,3,2,2,2],
  [3,3,3,3,2,1],
  [4,3,2,2,2,2],
  [4,3,3,2,2,1],
  [4,3,3,3,1,1],
  [4,4,2,2,2,1],
  [4,4,3,2,1,1],
  [3,3,3,3,2,2],
  [4,3,3,2,2,2],
  [4,4,2,2,2,2],
  [4,4,4,2,1,1],
  [4,3,3,3,3,1],
  [5,3,3,2,2,2],
  [5,3,3,3,2,1],
  [5,4,2,2,2,2],
  [5,4,3,2,2,1],
  [5,4,3,3,1,1],
  [5,4,4,2,1,1],
  [5,5,2,2,2,1],
  [5,5,3,2,1,1],
  [5,5,4,1,1,1],
  [6,3,2,2,2,2],
  [6,3,3,2,2,1],
  [6,3,3,3,1,1],
  [6,4,2,2,2,1],
  [6,4,3,2,1,1],
  [6,4,4,1,1,1],
  [6,5,2,2,1,1],
  [6,5,3,1,1,1],
  [6,6,2,1,1,1],
  [2,2,2,2,1,1,1],
  [3,2,2,1,1,1,1],
  [3,3,1,1,1,1,1],
  [3,2,2,2,2,2,2],
  [3,3,2,2,2,2,1],
  [3,3,3,2,2,1,1],
  [3,3,3,3,1,1,1],
  [4,2,2,2,2,2,1],
  [4,3,2,2,2,1,1],
  [4,3,3,2,1,1,1],
  [4,4,2,2,1,1,1],
  [4,4,3,1,1,1,1],
  [3,3,2,2,2,2,2],
  [4,2,2,2,2,2,2],
  [4,4,4,1,1,1,1],
  [5,2,2,2,2,2,2],
  [5,3,2,2,2,2,1],
  [5,3,3,2,2,1,1],
  [5,3,3,3,1,1,1],
  [5,4,2,2,2,1,1],
  [5,4,3,2,1,1,1],
  [5,4,4,1,1,1,1],
  [5,5,2,2,1,1,1],
  [5,5,3,1,1,1,1],
  [6,2,2,2,2,2,1],
  [6,3,2,2,2,1,1],
  [6,3,3,2,1,1,1],
  [6,4,2,2,1,1,1],
  [6,4,3,1,1,1,1],
  [6,5,2,1,1,1,1],
  [6,6,1,1,1,1,1],
  [2,2,2,1,1,1,1,1],
  [3,2,1,1,1,1,1,1],
  [2,2,2,2,2,2,2,1],
  [3,2,2,2,2,2,1,1],
  [3,3,2,2,2,1,1,1],
  [3,3,3,2,1,1,1,1],
  [4,4,2,1,1,1,1,1],
  [2,2,2,2,2,2,2,2],
  [5,2,2,2,2,2,1,1],
  [5,3,2,2,2,1,1,1],
  [5,3,3,2,1,1,1,1],
  [5,4,2,2,1,1,1,1],
  [5,4,3,1,1,1,1,1],
  [5,5,2,1,1,1,1,1],
  [6,4,2,1,1,1,1,1],
  [6,5,1,1,1,1,1,1],
  [1,1,1,1,1,1,1,1,1],
  [2,2,1,1,1,1,1,1,1],
  [3,1,1,1,1,1,1,1,1],
  [4,4,1,1,1,1,1,1,1],
  [5,4,2,1,1,1,1,1,1],
  [5,5,1,1,1,1,1,1,1],
  [6,4,1,1,1,1,1,1,1],
  [8,4,4,1,1,1,1,1,1],
  [9,4,2,2,1,1,1,1,1],
  [9,4,3,1,1,1,1,1,1],
  [9,5,4,1,1,1,1,1,1],
  [9,6,3,1,1,1,1,1,1],
  [5,4,1,1,1,1,1,1,1,1],
  [8,4,2,2,1,1,1,1,1,1],
  [8,4,3,1,1,1,1,1,1,1],
  [9,4,2,1,1,1,1,1,1,1],
  [8,5,4,1,1,1,1,1,1,1],
  [8,6,3,1,1,1,1,1,1,1],
  [9,5,2,2,1,1,1,1,1,1],
  [9,5,3,1,1,1,1,1,1,1],
  [9,6,2,1,1,1,1,1,1,1],
  [8,4,2,1,1,1,1,1,1,1,1],
  [8,6,2,1,1,1,1,1,1,1,1],
  [9,5,2,1,1,1,1,1,1,1,1]]

theorem routeTable39_valid : ∀ w ∈ routeTable39, Reach 29 w := by
  simp only [routeTable39,List.forall_mem_cons]
  exact ⟨route39x0,
    route39x1,
    route39x2,
    route39x3,
    route39x4,
    route39x5,
    route39x6,
    route39x7,
    route39x8,
    route39x9,
    route39x10,
    route39x11,
    route39x12,
    route39x13,
    route39x14,
    route39x15,
    route39x16,
    route39x17,
    route39x18,
    route39x19,
    route39x20,
    route39x21,
    route39x22,
    route39x23,
    route39x24,
    route39x25,
    route39x26,
    route39x27,
    route39x28,
    route39x29,
    route39x30,
    route39x31,
    route39x32,
    route39x33,
    route39x34,
    route39x35,
    route39x36,
    route39x37,
    route39x38,
    route39x39,
    route39x40,
    route39x41,
    route39x42,
    route39x43,
    route39x44,
    route39x45,
    route39x46,
    route39x47,
    route39x48,
    route39x49,
    route39x50,
    route39x51,
    route39x52,
    route39x53,
    route39x54,
    route39x55,
    route39x56,
    route39x57,
    route39x58,
    route39x59,
    route39x60,
    route39x61,
    route39x62,
    route39x63,
    route39x64,
    route39x65,
    route39x66,
    route39x67,
    route39x68,
    route39x69,
    route39x70,
    route39x71,
    route39x72,
    route39x73,
    route39x74,
    route39x75,
    route39x76,
    route39x77,
    route39x78,
    route39x79,
    route39x80,
    route39x81,
    route39x82,
    route39x83,
    route39x84,
    route39x85,
    route39x86,
    route39x87,
    route39x88,
    route39x89,
    route39x90,
    route39x91,
    route39x92,
    route39x93,
    route39x94,
    route39x95,
    route39x96,
    route39x97,
    route39x98,
    route39x99,
    route39x100,
    route39x101,
    route39x102,
    route39x103,
    route39x104,
    route39x105,
    route39x106,
    route39x107,
    route39x108,
    route39x109,
    route39x110,
    route39x111,
    route39x112,
    route39x113,
    route39x114,
    route39x115,
    route39x116,
    route39x117,
    route39x118,
    route39x119,
    route39x120,
    route39x121,
    route39x122,
    route39x123,
    route39x124,
    route39x125,
    route39x126,
    route39x127,
    route39x128,
    route39x129,
    route39x130,
    route39x131,
    route39x132,by simp⟩

#print axioms routeTable39_valid
end
end KiwiLean.S0047.FiniteCore
