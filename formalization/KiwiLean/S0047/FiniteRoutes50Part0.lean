import KiwiLean.S0047.FiniteRouteSupplement
import KiwiLean.S0047.FiniteRouteAtoms27
import KiwiLean.S0047.FiniteRouteAtoms30
import KiwiLean.S0047.FiniteRouteAtoms37
import KiwiLean.S0047.FiniteRouteAtoms46
import KiwiLean.S0047.FiniteRouteAtoms48
import KiwiLean.S0047.FiniteRouteAtoms50

/-! Column patterns restored from earlier source degrees at degree 50. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem routeMove50x0 : ([9,7,6,5,4,3,2,1,1]++[4,2]).Perm [11,9,7,6,4,3,2,1,1] ∨ ShortTurn ([9,7,6,5,4,3,2,1,1]++[4,2]) [11,9,7,6,4,3,2,1,1] :=
  Or.inr (by decide +kernel)

theorem routeMove50x1 : ([11,9,7,6,4,3,2,1,1]++[4,2]).Perm [11,9,7,6,4,4,3,2,2,1,1] ∨ ShortTurn ([11,9,7,6,4,3,2,1,1]++[4,2]) [11,9,7,6,4,4,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

theorem route50x0 : Reach 40 [3,3,3,3] := by
  have H0 := Route.step (v:=[11,9,7,6,4,3,2,1,1]) (y:=[3,3]) (Route.start 28)
    routeAtom42x33 routeMove50x0 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[3,3,3,3]) H0
    routeAtom42x33 routeMove50x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem routeMove50x2 : ([9,7,5,4,3,2,2,1,1]++[4,4]).Perm [11,9,7,6,3,2,2,1,1] ∨ ShortTurn ([9,7,5,4,3,2,2,1,1]++[4,4]) [11,9,7,6,3,2,2,1,1] :=
  Or.inr (by decide +kernel)

theorem routeMove50x3 : ([11,9,7,6,3,2,2,1,1]++[4,4]).Perm [11,9,7,6,4,4,3,2,2,1,1] ∨ ShortTurn ([11,9,7,6,3,2,2,1,1]++[4,4]) [11,9,7,6,4,4,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

theorem route50x1 : Reach 40 [4,4,4,4] := by
  have H0 := Route.step (v:=[11,9,7,6,3,2,2,1,1]) (y:=[4,4]) (Route.start 24)
    routeAtom44x44 routeMove50x2 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[4,4,4,4]) H0
    routeAtom44x44 routeMove50x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route50x2 : Reach 40 [3,3,3,2,1] := by
  have H0 := Route.step (v:=[11,9,7,6,4,3,2,1,1]) (y:=[3,3]) (Route.start 28)
    routeAtom42x33 routeMove50x0 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[3,3,3,2,1]) H0
    routeAtom42x321 routeMove50x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route50x3 : Reach 40 [4,3,3,1,1] := by
  have H0 := Route.step (v:=[11,9,7,6,4,3,2,1,1]) (y:=[3,3]) (Route.start 28)
    routeAtom42x33 routeMove50x0 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[4,3,3,1,1]) H0
    routeAtom42x411 routeMove50x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem routeMove50x4 : ([9,7,5,4,3,2,2,1,1]++[5,4]).Perm [11,9,7,6,4,2,2,1,1] ∨ ShortTurn ([9,7,5,4,3,2,2,1,1]++[5,4]) [11,9,7,6,4,2,2,1,1] :=
  Or.inr (by decide +kernel)

theorem routeMove50x5 : ([11,9,7,6,4,2,2,1,1]++[4,3]).Perm [11,9,7,6,4,4,3,2,2,1,1] ∨ ShortTurn ([11,9,7,6,4,2,2,1,1]++[4,3]) [11,9,7,6,4,4,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

theorem route50x4 : Reach 40 [4,4,3,3,2] := by
  have H0 := Route.step (v:=[11,9,7,6,4,2,2,1,1]) (y:=[4,3,2]) (Route.start 24)
    routeAtom54x432 routeMove50x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[4,4,3,3,2]) H0
    routeAtom43x43 routeMove50x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route50x5 : Reach 40 [4,4,4,2,2] := by
  have H0 := Route.step (v:=[11,9,7,6,3,2,2,1,1]) (y:=[4,4]) (Route.start 24)
    routeAtom44x44 routeMove50x2 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[4,4,4,2,2]) H0
    routeAtom44x422 routeMove50x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route50x6 : Reach 40 [4,4,4,3,1] := by
  have H0 := Route.step (v:=[11,9,7,6,4,2,2,1,1]) (y:=[4,4,1]) (Route.start 24)
    routeAtom54x441 routeMove50x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[4,4,4,3,1]) H0
    routeAtom43x43 routeMove50x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route50x7 : Reach 40 [3,3,2,2,1,1] := by
  have H0 := Route.step (v:=[11,9,7,6,4,3,2,1,1]) (y:=[3,3]) (Route.start 28)
    routeAtom42x33 routeMove50x0 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[3,3,2,2,1,1]) H0
    routeAtom42x2211 routeMove50x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route50x8 : Reach 40 [3,3,3,1,1,1] := by
  have H0 := Route.step (v:=[11,9,7,6,4,3,2,1,1]) (y:=[3,3]) (Route.start 28)
    routeAtom42x33 routeMove50x0 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[3,3,3,1,1,1]) H0
    routeAtom42x3111 routeMove50x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route50x9 : Reach 40 [4,3,2,1,1,1] := by
  have H0 := Route.step (v:=[11,9,7,6,4,3,2,1,1]) (y:=[3,2,1]) (Route.start 28)
    routeAtom42x321 routeMove50x0 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[4,3,2,1,1,1]) H0
    routeAtom42x411 routeMove50x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route50x10 : Reach 40 [4,4,1,1,1,1] := by
  have H0 := Route.step (v:=[11,9,7,6,4,3,2,1,1]) (y:=[4,1,1]) (Route.start 28)
    routeAtom42x411 routeMove50x0 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[4,4,1,1,1,1]) H0
    routeAtom42x411 routeMove50x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route50x11 : Reach 40 [4,3,3,2,2,2] := by
  have H0 := Route.step (v:=[11,9,7,6,4,2,2,1,1]) (y:=[4,3,2]) (Route.start 24)
    routeAtom54x432 routeMove50x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[4,3,3,2,2,2]) H0
    routeAtom43x322 routeMove50x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route50x12 : Reach 40 [4,4,2,2,2,2] := by
  have H0 := Route.step (v:=[11,9,7,6,3,2,2,1,1]) (y:=[4,4]) (Route.start 24)
    routeAtom44x44 routeMove50x2 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[4,4,2,2,2,2]) H0
    routeAtom44x2222 routeMove50x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route50x13 : Reach 40 [4,4,3,2,2,1] := by
  have H0 := Route.step (v:=[11,9,7,6,4,2,2,1,1]) (y:=[4,3,2]) (Route.start 24)
    routeAtom54x432 routeMove50x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[4,4,3,2,2,1]) H0
    routeAtom43x421 routeMove50x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route50x14 : Reach 40 [4,4,4,2,1,1] := by
  have H0 := Route.step (v:=[11,9,7,6,4,2,2,1,1]) (y:=[4,4,1]) (Route.start 24)
    routeAtom54x441 routeMove50x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[4,4,4,2,1,1]) H0
    routeAtom43x421 routeMove50x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem routeMove50x6 : ([9,7,5,3,3,2,2,1,1]++[5,3]).Perm [11,9,7,4,4,2,2,1,1] ∨ ShortTurn ([9,7,5,3,3,2,2,1,1]++[5,3]) [11,9,7,4,4,2,2,1,1] :=
  Or.inr (by decide +kernel)

theorem routeMove50x7 : ([11,9,7,4,4,2,2,1,1]++[6,3]).Perm [11,9,7,6,4,4,3,2,2,1,1] ∨ ShortTurn ([11,9,7,4,4,2,2,1,1]++[6,3]) [11,9,7,6,4,4,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

theorem route50x15 : Reach 40 [4,3,3,3,2,2] := by
  have H0 := Route.step (v:=[11,9,7,4,4,2,2,1,1]) (y:=[4,2,2]) (Route.start 23)
    routeAtom53x422 routeMove50x6 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[4,3,3,3,2,2]) H0
    routeAtom63x333 routeMove50x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route50x16 : Reach 40 [3,2,2,2,1,1,1] := by
  have H0 := Route.step (v:=[11,9,7,6,4,3,2,1,1]) (y:=[3,2,1]) (Route.start 28)
    routeAtom42x321 routeMove50x0 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[3,2,2,2,1,1,1]) H0
    routeAtom42x2211 routeMove50x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route50x17 : Reach 40 [3,3,2,1,1,1,1] := by
  have H0 := Route.step (v:=[11,9,7,6,4,3,2,1,1]) (y:=[3,3]) (Route.start 28)
    routeAtom42x33 routeMove50x0 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[3,3,2,1,1,1,1]) H0
    routeAtom42x21111 routeMove50x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route50x18 : Reach 40 [4,2,2,1,1,1,1] := by
  have H0 := Route.step (v:=[11,9,7,6,4,3,2,1,1]) (y:=[4,1,1]) (Route.start 28)
    routeAtom42x411 routeMove50x0 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[4,2,2,1,1,1,1]) H0
    routeAtom42x2211 routeMove50x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route50x19 : Reach 40 [4,3,1,1,1,1,1] := by
  have H0 := Route.step (v:=[11,9,7,6,4,3,2,1,1]) (y:=[4,1,1]) (Route.start 28)
    routeAtom42x411 routeMove50x0 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[4,3,1,1,1,1,1]) H0
    routeAtom42x3111 routeMove50x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route50x20 : Reach 40 [3,3,2,2,2,2,2] := by
  have H0 := Route.step (v:=[11,9,7,6,4,2,2,1,1]) (y:=[3,2,2,2]) (Route.start 24)
    routeAtom54x3222 routeMove50x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[3,3,2,2,2,2,2]) H0
    routeAtom43x322 routeMove50x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route50x21 : Reach 40 [4,2,2,2,2,2,2] := by
  have H0 := Route.step (v:=[11,9,7,6,3,2,2,1,1]) (y:=[4,2,2]) (Route.start 24)
    routeAtom44x422 routeMove50x2 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[4,2,2,2,2,2,2]) H0
    routeAtom44x2222 routeMove50x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route50x22 : Reach 40 [4,3,2,2,2,2,1] := by
  have H0 := Route.step (v:=[11,9,7,6,4,2,2,1,1]) (y:=[4,3,2]) (Route.start 24)
    routeAtom54x432 routeMove50x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[4,3,2,2,2,2,1]) H0
    routeAtom43x2221 routeMove50x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route50x23 : Reach 40 [4,4,2,2,2,1,1] := by
  have H0 := Route.step (v:=[11,9,7,6,4,2,2,1,1]) (y:=[4,4,1]) (Route.start 24)
    routeAtom54x441 routeMove50x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[4,4,2,2,2,1,1]) H0
    routeAtom43x2221 routeMove50x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem routeMove50x8 : ([9,7,5,3,3,2,2,1,1]++[6,3]).Perm [11,9,7,4,4,3,2,1,1] ∨ ShortTurn ([9,7,5,3,3,2,2,1,1]++[6,3]) [11,9,7,4,4,3,2,1,1] :=
  Or.inr (by decide +kernel)

theorem routeMove50x9 : ([11,9,7,4,4,3,2,1,1]++[6,2]).Perm [11,9,7,6,4,4,3,2,2,1,1] ∨ ShortTurn ([11,9,7,4,4,3,2,1,1]++[6,2]) [11,9,7,6,4,4,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

theorem route50x24 : Reach 40 [3,3,3,2,2,2,2] := by
  have H0 := Route.step (v:=[11,9,7,4,4,3,2,1,1]) (y:=[3,3,3]) (Route.start 23)
    routeAtom63x333 routeMove50x8 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[3,3,3,2,2,2,2]) H0
    routeAtom62x2222 routeMove50x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route50x25 : Reach 40 [4,3,2,2,2,2,2] := by
  have H0 := Route.step (v:=[11,9,7,4,4,2,2,1,1]) (y:=[4,2,2]) (Route.start 23)
    routeAtom53x422 routeMove50x6 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[4,3,2,2,2,2,2]) H0
    routeAtom63x3222 routeMove50x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem routeMove50x10 : ([8,6,5,4,3,2,1,1]++[5,4]).Perm [10,8,7,6,4,2,1,1] ∨ ShortTurn ([8,6,5,4,3,2,1,1]++[5,4]) [10,8,7,6,4,2,1,1] :=
  Or.inr (by decide +kernel)

theorem routeMove50x11 : ([10,8,7,6,4,2,1,1]++[4,3,2]).Perm [11,9,7,6,4,4,3,2,1,1] ∨ ShortTurn ([10,8,7,6,4,2,1,1]++[4,3,2]) [11,9,7,6,4,4,3,2,1,1] :=
  Or.inr (by decide +kernel)

theorem routeMove50x12 : ([11,9,7,6,4,4,3,2,1,1]++[2]).Perm [11,9,7,6,4,4,3,2,2,1,1] ∨ ShortTurn ([11,9,7,6,4,4,3,2,1,1]++[2]) [11,9,7,6,4,4,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

theorem route50x26 : Reach 40 [5,4,4,3,2,1,1] := by
  have H0 := Route.step (v:=[10,8,7,6,4,2,1,1]) (y:=[4,3,2]) (Route.start 20)
    routeAtom54x432 routeMove50x10 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,4,3,2,1,1]) (y:=[5,4,4,3,2]) H0
    routeAtom432x54 routeMove50x11 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[5,4,4,3,2,1,1]) H1
    routeAtom2x11 routeMove50x12 (by decide +kernel)
  exact Route.reach H2 (by decide)

theorem route50x27 : Reach 40 [5,4,4,4,1,1,1] := by
  have H0 := Route.step (v:=[10,8,7,6,4,2,1,1]) (y:=[4,4,1]) (Route.start 20)
    routeAtom54x441 routeMove50x10 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,4,3,2,1,1]) (y:=[5,4,4,4,1]) H0
    routeAtom432x54 routeMove50x11 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[5,4,4,4,1,1,1]) H1
    routeAtom2x11 routeMove50x12 (by decide +kernel)
  exact Route.reach H2 (by decide)

theorem route50x28 : Reach 40 [6,4,4,3,1,1,1] := by
  have H0 := Route.step (v:=[10,8,7,6,4,2,1,1]) (y:=[4,4,1]) (Route.start 20)
    routeAtom54x441 routeMove50x10 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,4,3,2,1,1]) (y:=[6,4,4,3,1]) H0
    routeAtom432x63 routeMove50x11 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[6,4,4,3,1,1,1]) H1
    routeAtom2x11 routeMove50x12 (by decide +kernel)
  exact Route.reach H2 (by decide)

theorem route50x29 : Reach 40 [7,4,3,2,2,1,1] := by
  have H0 := Route.step (v:=[10,8,7,6,4,2,1,1]) (y:=[4,3,2]) (Route.start 20)
    routeAtom54x432 routeMove50x10 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,4,3,2,1,1]) (y:=[7,4,3,2,2]) H0
    routeAtom432x72 routeMove50x11 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,4,3,2,2,1,1]) H1
    routeAtom2x11 routeMove50x12 (by decide +kernel)
  exact Route.reach H2 (by decide)

theorem route50x30 : Reach 40 [7,4,4,2,1,1,1] := by
  have H0 := Route.step (v:=[10,8,7,6,4,2,1,1]) (y:=[4,4,1]) (Route.start 20)
    routeAtom54x441 routeMove50x10 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,4,3,2,1,1]) (y:=[7,4,4,2,1]) H0
    routeAtom432x72 routeMove50x11 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,4,4,2,1,1,1]) H1
    routeAtom2x11 routeMove50x12 (by decide +kernel)
  exact Route.reach H2 (by decide)

theorem routeMove50x13 : ([7,6,5,4,3,2,1]++[5,4]).Perm [7,6,5,5,4,4,3,2,1] ∨ ShortTurn ([7,6,5,4,3,2,1]++[5,4]) [7,6,5,5,4,4,3,2,1] :=
  Or.inl (by decide +kernel)

theorem routeMove50x14 : ([7,6,5,5,4,4,3,2,1]++[2,1]).Perm [11,9,7,6,4,2,1] ∨ ShortTurn ([7,6,5,5,4,4,3,2,1]++[2,1]) [11,9,7,6,4,2,1] :=
  Or.inr (by decide +kernel)

theorem routeMove50x15 : ([11,9,7,6,4,2,1]++[4,3,2]).Perm [11,9,7,6,4,4,3,2,2,1] ∨ ShortTurn ([11,9,7,6,4,2,1]++[4,3,2]) [11,9,7,6,4,4,3,2,2,1] :=
  Or.inl (by decide +kernel)

theorem routeMove50x16 : ([11,9,7,6,4,4,3,2,2,1]++[1]).Perm [11,9,7,6,4,4,3,2,2,1,1] ∨ ShortTurn ([11,9,7,6,4,4,3,2,2,1]++[1]) [11,9,7,6,4,4,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

theorem route50x31 : Reach 40 [7,4,3,3,2,2,1] := by
  have H0 := Route.step (v:=[7,6,5,5,4,4,3,2,1]) (y:=[4,3,2]) (Route.start 18)
    routeAtom54x432 routeMove50x13 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,2,1]) (y:=[4,3,3,2]) H0
    routeAtom21x3 routeMove50x14 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1]) (y:=[7,4,3,3,2,2]) H1
    routeAtom432x72 routeMove50x15 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,4,3,3,2,2,1]) H2
    routeAtom1x1 routeMove50x16 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x32 : Reach 40 [7,4,4,3,2,1,1] := by
  have H0 := Route.step (v:=[7,6,5,5,4,4,3,2,1]) (y:=[4,4,1]) (Route.start 18)
    routeAtom54x441 routeMove50x13 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,2,1]) (y:=[4,4,3,1]) H0
    routeAtom21x3 routeMove50x14 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1]) (y:=[7,4,4,3,2,1]) H1
    routeAtom432x72 routeMove50x15 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,4,4,3,2,1,1]) H2
    routeAtom1x1 routeMove50x16 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x33 : Reach 40 [8,4,4,3,1,1,1] := by
  have H0 := Route.step (v:=[7,6,5,5,4,4,3,2,1]) (y:=[4,4,1]) (Route.start 18)
    routeAtom54x441 routeMove50x13 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,2,1]) (y:=[4,4,3,1]) H0
    routeAtom21x3 routeMove50x14 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1]) (y:=[8,4,4,3,1,1]) H1
    routeAtom432x81 routeMove50x15 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,4,4,3,1,1,1]) H2
    routeAtom1x1 routeMove50x16 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove50x17 : ([6,5,4,4,2,1]++[5,2,1]).Perm [6,5,5,4,4,2,2,1,1] ∨ ShortTurn ([6,5,4,4,2,1]++[5,2,1]) [6,5,5,4,4,2,2,1,1] :=
  Or.inl (by decide +kernel)

theorem routeMove50x18 : ([6,5,5,4,4,2,2,1,1]++[4,3]).Perm [11,9,7,6,3,1] ∨ ShortTurn ([6,5,5,4,4,2,2,1,1]++[4,3]) [11,9,7,6,3,1] :=
  Or.inr (by decide +kernel)

theorem routeMove50x19 : ([11,9,7,6,3,1]++[4,4,1]).Perm [11,9,7,6,4,4,3,1,1] ∨ ShortTurn ([11,9,7,6,3,1]++[4,4,1]) [11,9,7,6,4,4,3,1,1] :=
  Or.inl (by decide +kernel)

theorem routeMove50x20 : ([11,9,7,6,4,4,3,1,1]++[2,2]).Perm [11,9,7,6,4,4,3,2,2,1,1] ∨ ShortTurn ([11,9,7,6,4,4,3,1,1]++[2,2]) [11,9,7,6,4,4,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

theorem route50x34 : Reach 40 [5,5,4,4,4,3,3] := by
  have H0 := Route.step (v:=[6,5,5,4,4,2,2,1,1]) (y:=[5,3]) (Route.start 12)
    routeAtom521x53 routeMove50x17 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,3,1]) (y:=[5,4,3,3]) H0
    routeAtom43x43 routeMove50x18 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,1,1]) (y:=[5,5,4,4,3,3]) H1
    routeAtom441x54 routeMove50x19 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[5,5,4,4,4,3,3]) H2
    routeAtom22x4 routeMove50x20 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove50x21 : ([6,5,4,4,2,1]++[4,4]).Perm [6,5,4,4,4,4,2,1] ∨ ShortTurn ([6,5,4,4,2,1]++[4,4]) [6,5,4,4,4,4,2,1] :=
  Or.inl (by decide +kernel)

theorem routeMove50x22 : ([6,5,4,4,4,4,2,1]++[3,2,1]).Perm [11,9,7,6,2,1] ∨ ShortTurn ([6,5,4,4,4,4,2,1]++[3,2,1]) [11,9,7,6,2,1] :=
  Or.inr (by decide +kernel)

theorem routeMove50x23 : ([11,9,7,6,2,1]++[4,3,1]).Perm [11,9,7,6,4,3,2,1,1] ∨ ShortTurn ([11,9,7,6,2,1]++[4,3,1]) [11,9,7,6,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

theorem route50x35 : Reach 40 [6,5,4,4,3,3,3] := by
  have H0 := Route.step (v:=[6,5,4,4,4,4,2,1]) (y:=[4,4]) (Route.start 12)
    routeAtom44x44 routeMove50x21 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,2,1]) (y:=[6,4,4]) H0
    routeAtom321x6 routeMove50x22 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,2,1,1]) (y:=[6,5,4,4,3]) H1
    routeAtom431x53 routeMove50x23 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[6,5,4,4,3,3,3]) H2
    routeAtom42x33 routeMove50x1 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove50x24 : ([6,5,4,4,2,1]++[4,2,1]).Perm [6,5,4,4,4,2,2,1,1] ∨ ShortTurn ([6,5,4,4,2,1]++[4,2,1]) [6,5,4,4,4,2,2,1,1] :=
  Or.inl (by decide +kernel)

theorem routeMove50x25 : ([6,5,4,4,4,2,2,1,1]++[4,3]).Perm [11,9,7,6,2,1] ∨ ShortTurn ([6,5,4,4,4,2,2,1,1]++[4,3]) [11,9,7,6,2,1] :=
  Or.inr (by decide +kernel)

theorem routeMove50x26 : ([11,9,7,6,2,1]++[4,4]).Perm [11,9,7,6,4,4,2,1] ∨ ShortTurn ([11,9,7,6,2,1]++[4,4]) [11,9,7,6,4,4,2,1] :=
  Or.inl (by decide +kernel)

theorem routeMove50x27 : ([11,9,7,6,4,4,2,1]++[3,2,1]).Perm [11,9,7,6,4,4,3,2,2,1,1] ∨ ShortTurn ([11,9,7,6,4,4,2,1]++[3,2,1]) [11,9,7,6,4,4,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

theorem route50x36 : Reach 40 [6,5,4,4,4,3,2] := by
  have H0 := Route.step (v:=[6,5,4,4,4,2,2,1,1]) (y:=[5,2]) (Route.start 12)
    routeAtom421x52 routeMove50x24 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,2,1]) (y:=[5,4,3,2]) H0
    routeAtom43x43 routeMove50x25 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,2,1]) (y:=[5,4,4,4,3,2]) H1
    routeAtom44x44 routeMove50x26 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[6,5,4,4,4,3,2]) H2
    routeAtom321x6 routeMove50x27 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove50x28 : ([6,5,4,4,2,1]++[3,3,3]).Perm [9,8,7,4,2,1] ∨ ShortTurn ([6,5,4,4,2,1]++[3,3,3]) [9,8,7,4,2,1] :=
  Or.inr (by decide +kernel)

theorem routeMove50x29 : ([9,8,7,4,2,1]++[6,2,1]).Perm [9,8,7,6,4,2,2,1,1] ∨ ShortTurn ([9,8,7,4,2,1]++[6,2,1]) [9,8,7,6,4,2,2,1,1] :=
  Or.inl (by decide +kernel)

theorem routeMove50x30 : ([9,8,7,6,4,2,2,1,1]++[4,3]).Perm [11,9,7,6,4,4,3,2,1] ∨ ShortTurn ([9,8,7,6,4,2,2,1,1]++[4,3]) [11,9,7,6,4,4,3,2,1] :=
  Or.inr (by decide +kernel)

theorem routeMove50x31 : ([11,9,7,6,4,4,3,2,1]++[2,1]).Perm [11,9,7,6,4,4,3,2,2,1,1] ∨ ShortTurn ([11,9,7,6,4,4,3,2,1]++[2,1]) [11,9,7,6,4,4,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

theorem route50x37 : Reach 40 [9,5,4,3,3,2,2] := by
  have H0 := Route.step (v:=[9,8,7,4,2,1]) (y:=[9]) (Route.start 12)
    routeAtom333x9 routeMove50x28 (by decide +kernel)
  have H1 := Route.step (v:=[9,8,7,6,4,2,2,1,1]) (y:=[9,5,2,2]) H0
    routeAtom621x522 routeMove50x29 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,2,1]) (y:=[9,5,4,3,2,2]) H1
    routeAtom43x43 routeMove50x30 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,5,4,3,3,2,2]) H2
    routeAtom21x3 routeMove50x31 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x38 : Reach 40 [9,5,4,3,3,3,1] := by
  have H0 := Route.step (v:=[9,8,7,4,2,1]) (y:=[9]) (Route.start 12)
    routeAtom333x9 routeMove50x28 (by decide +kernel)
  have H1 := Route.step (v:=[9,8,7,6,4,2,2,1,1]) (y:=[9,5,3,1]) H0
    routeAtom621x531 routeMove50x29 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,2,1]) (y:=[9,5,4,3,3,1]) H1
    routeAtom43x43 routeMove50x30 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,5,4,3,3,3,1]) H2
    routeAtom21x3 routeMove50x31 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove50x32 : ([5,4,3,2,1]++[3,3,2]).Perm [8,7,5,2,1] ∨ ShortTurn ([5,4,3,2,1]++[3,3,2]) [8,7,5,2,1] :=
  Or.inr (by decide +kernel)

theorem routeMove50x33 : ([8,7,5,2,1]++[4,4,1]).Perm [8,6,5,5,3,2,2,1] ∨ ShortTurn ([8,7,5,2,1]++[4,4,1]) [8,6,5,5,3,2,2,1] :=
  Or.inr (by decide +kernel)

theorem routeMove50x34 : ([8,6,5,5,3,2,2,1]++[4,4,1]).Perm [11,9,7,6,4,2,1,1] ∨ ShortTurn ([8,6,5,5,3,2,2,1]++[4,4,1]) [11,9,7,6,4,2,1,1] :=
  Or.inr (by decide +kernel)

theorem routeMove50x35 : ([11,9,7,6,4,2,1,1]++[4,3,2]).Perm [11,9,7,6,4,4,3,2,2,1,1] ∨ ShortTurn ([11,9,7,6,4,2,1,1]++[4,3,2]) [11,9,7,6,4,4,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

theorem route50x39 : Reach 40 [8,5,5,5,4,4,4] := by
  have H0 := Route.step (v:=[8,7,5,2,1]) (y:=[8]) (Route.start 5)
    routeAtom332x8 routeMove50x32 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,5,3,2,2,1]) (y:=[8,5,4]) H0
    routeAtom441x54 routeMove50x33 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[8,5,5,4,4]) H1
    routeAtom441x54 routeMove50x34 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,5,5,5,4,4,4]) H2
    routeAtom432x54 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x40 : Reach 40 [8,6,5,5,4,4,3] := by
  have H0 := Route.step (v:=[8,7,5,2,1]) (y:=[8]) (Route.start 5)
    routeAtom332x8 routeMove50x32 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,5,3,2,2,1]) (y:=[8,5,4]) H0
    routeAtom441x54 routeMove50x33 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[8,5,5,4,4]) H1
    routeAtom441x54 routeMove50x34 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,6,5,5,4,4,3]) H2
    routeAtom432x63 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x41 : Reach 40 [8,6,6,5,4,3,3] := by
  have H0 := Route.step (v:=[8,7,5,2,1]) (y:=[8]) (Route.start 5)
    routeAtom332x8 routeMove50x32 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,5,3,2,2,1]) (y:=[8,5,4]) H0
    routeAtom441x54 routeMove50x33 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[8,6,5,4,3]) H1
    routeAtom441x63 routeMove50x34 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,6,6,5,4,3,3]) H2
    routeAtom432x63 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x42 : Reach 40 [8,6,6,6,3,3,3] := by
  have H0 := Route.step (v:=[8,7,5,2,1]) (y:=[8]) (Route.start 5)
    routeAtom332x8 routeMove50x32 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,5,3,2,2,1]) (y:=[8,6,3]) H0
    routeAtom441x63 routeMove50x33 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[8,6,6,3,3]) H1
    routeAtom441x63 routeMove50x34 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,6,6,6,3,3,3]) H2
    routeAtom432x63 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x43 : Reach 40 [8,7,5,5,4,4,2] := by
  have H0 := Route.step (v:=[8,7,5,2,1]) (y:=[8]) (Route.start 5)
    routeAtom332x8 routeMove50x32 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,5,3,2,2,1]) (y:=[8,5,4]) H0
    routeAtom441x54 routeMove50x33 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[8,5,5,4,4]) H1
    routeAtom441x54 routeMove50x34 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,7,5,5,4,4,2]) H2
    routeAtom432x72 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x44 : Reach 40 [8,7,6,5,4,3,2] := by
  have H0 := Route.step (v:=[8,7,5,2,1]) (y:=[8]) (Route.start 5)
    routeAtom332x8 routeMove50x32 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,5,3,2,2,1]) (y:=[8,5,4]) H0
    routeAtom441x54 routeMove50x33 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[8,6,5,4,3]) H1
    routeAtom441x63 routeMove50x34 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,7,6,5,4,3,2]) H2
    routeAtom432x72 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x45 : Reach 40 [8,7,6,6,3,3,2] := by
  have H0 := Route.step (v:=[8,7,5,2,1]) (y:=[8]) (Route.start 5)
    routeAtom332x8 routeMove50x32 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,5,3,2,2,1]) (y:=[8,6,3]) H0
    routeAtom441x63 routeMove50x33 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[8,6,6,3,3]) H1
    routeAtom441x63 routeMove50x34 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,7,6,6,3,3,2]) H2
    routeAtom432x72 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x46 : Reach 40 [8,8,5,5,4,4,1] := by
  have H0 := Route.step (v:=[8,7,5,2,1]) (y:=[8]) (Route.start 5)
    routeAtom332x8 routeMove50x32 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,5,3,2,2,1]) (y:=[8,5,4]) H0
    routeAtom441x54 routeMove50x33 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[8,5,5,4,4]) H1
    routeAtom441x54 routeMove50x34 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,8,5,5,4,4,1]) H2
    routeAtom432x81 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x47 : Reach 40 [8,8,6,5,4,3,1] := by
  have H0 := Route.step (v:=[8,7,5,2,1]) (y:=[8]) (Route.start 5)
    routeAtom332x8 routeMove50x32 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,5,3,2,2,1]) (y:=[8,5,4]) H0
    routeAtom441x54 routeMove50x33 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[8,6,5,4,3]) H1
    routeAtom441x63 routeMove50x34 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,8,6,5,4,3,1]) H2
    routeAtom432x81 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x48 : Reach 40 [8,8,6,6,3,3,1] := by
  have H0 := Route.step (v:=[8,7,5,2,1]) (y:=[8]) (Route.start 5)
    routeAtom332x8 routeMove50x32 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,5,3,2,2,1]) (y:=[8,6,3]) H0
    routeAtom441x63 routeMove50x33 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[8,6,6,3,3]) H1
    routeAtom441x63 routeMove50x34 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,8,6,6,3,3,1]) H2
    routeAtom432x81 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove50x36 : ([5,4,3,2,1]++[3,3,3]).Perm [8,7,6,2,1] ∨ ShortTurn ([5,4,3,2,1]++[3,3,3]) [8,7,6,2,1] :=
  Or.inr (by decide +kernel)

theorem routeMove50x37 : ([8,7,6,2,1]++[5,3,1]).Perm [8,6,5,4,4,3,2,1] ∨ ShortTurn ([8,7,6,2,1]++[5,3,1]) [8,6,5,4,4,3,2,1] :=
  Or.inr (by decide +kernel)

theorem routeMove50x38 : ([8,6,5,4,4,3,2,1]++[5,2,1]).Perm [11,9,7,6,4,2,1,1] ∨ ShortTurn ([8,6,5,4,4,3,2,1]++[5,2,1]) [11,9,7,6,4,2,1,1] :=
  Or.inr (by decide +kernel)

theorem route50x49 : Reach 40 [9,5,5,5,4,4,3] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,4]) H0
    routeAtom531x54 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,5,5,4,3]) H1
    routeAtom521x53 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,5,5,5,4,4,3]) H2
    routeAtom432x54 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x50 : Reach 40 [9,6,5,4,4,4,3] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,4]) H0
    routeAtom531x54 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,5,4,4,4]) H1
    routeAtom521x44 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,6,5,4,4,4,3]) H2
    routeAtom432x63 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x51 : Reach 40 [9,6,5,5,4,3,3] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,4]) H0
    routeAtom531x54 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,5,5,4,3]) H1
    routeAtom521x53 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,6,5,5,4,3,3]) H2
    routeAtom432x63 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x52 : Reach 40 [9,6,6,4,4,3,3] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,6,3]) H0
    routeAtom531x63 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,6,4,4,3]) H1
    routeAtom521x44 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,6,6,4,4,3,3]) H2
    routeAtom432x63 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x53 : Reach 40 [9,6,6,5,3,3,3] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,6,3]) H0
    routeAtom531x63 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,6,5,3,3]) H1
    routeAtom521x53 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,6,6,5,3,3,3]) H2
    routeAtom432x63 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x54 : Reach 40 [9,7,5,4,4,4,2] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,4]) H0
    routeAtom531x54 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,5,4,4,4]) H1
    routeAtom521x44 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,7,5,4,4,4,2]) H2
    routeAtom432x72 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x55 : Reach 40 [9,7,5,5,4,3,2] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,4]) H0
    routeAtom531x54 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,5,5,4,3]) H1
    routeAtom521x53 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,7,5,5,4,3,2]) H2
    routeAtom432x72 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x56 : Reach 40 [9,7,6,4,4,3,2] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,6,3]) H0
    routeAtom531x63 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,6,4,4,3]) H1
    routeAtom521x44 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,7,6,4,4,3,2]) H2
    routeAtom432x72 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x57 : Reach 40 [9,7,6,5,3,3,2] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,6,3]) H0
    routeAtom531x63 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,6,5,3,3]) H1
    routeAtom521x53 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,7,6,5,3,3,2]) H2
    routeAtom432x72 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove50x39 : ([8,7,6,2,1]++[5,3,1]).Perm [8,7,6,5,3,2,1,1] ∨ ShortTurn ([8,7,6,2,1]++[5,3,1]) [8,7,6,5,3,2,1,1] :=
  Or.inl (by decide +kernel)

theorem routeMove50x40 : ([8,7,6,5,3,2,1,1]++[3,3,2]).Perm [11,9,7,4,4,3,2,1] ∨ ShortTurn ([8,7,6,5,3,2,1,1]++[3,3,2]) [11,9,7,4,4,3,2,1] :=
  Or.inr (by decide +kernel)

theorem routeMove50x41 : ([11,9,7,4,4,3,2,1]++[6,2,1]).Perm [11,9,7,6,4,4,3,2,2,1,1] ∨ ShortTurn ([11,9,7,4,4,3,2,1]++[6,2,1]) [11,9,7,6,4,4,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

theorem route50x58 : Reach 40 [9,8,5,4,3,3,3] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,5,3,2,1,1]) (y:=[9,5,4]) H0
    routeAtom531x54 routeMove50x39 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,1]) (y:=[9,8,5,4]) H1
    routeAtom332x8 routeMove50x40 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,8,5,4,3,3,3]) H2
    routeAtom621x333 routeMove50x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x59 : Reach 40 [9,8,5,4,4,3,2] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,5,3,2,1,1]) (y:=[9,5,4]) H0
    routeAtom531x54 routeMove50x39 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,1]) (y:=[9,8,5,4]) H1
    routeAtom332x8 routeMove50x40 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,8,5,4,4,3,2]) H2
    routeAtom621x432 routeMove50x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x60 : Reach 40 [9,8,5,4,4,4,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,4]) H0
    routeAtom531x54 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,5,4,4,4]) H1
    routeAtom521x44 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,8,5,4,4,4,1]) H2
    routeAtom432x81 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x61 : Reach 40 [9,8,5,5,4,2,2] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,5,3,2,1,1]) (y:=[9,5,4]) H0
    routeAtom531x54 routeMove50x39 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,1]) (y:=[9,8,5,4]) H1
    routeAtom332x8 routeMove50x40 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,8,5,5,4,2,2]) H2
    routeAtom621x522 routeMove50x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x62 : Reach 40 [9,8,5,5,4,3,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,4]) H0
    routeAtom531x54 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,5,5,4,3]) H1
    routeAtom521x53 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,8,5,5,4,3,1]) H2
    routeAtom432x81 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x63 : Reach 40 [9,8,6,4,3,3,2] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,5,3,2,1,1]) (y:=[9,6,3]) H0
    routeAtom531x63 routeMove50x39 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,1]) (y:=[9,8,6,3]) H1
    routeAtom332x8 routeMove50x40 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,8,6,4,3,3,2]) H2
    routeAtom621x432 routeMove50x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x64 : Reach 40 [9,8,6,4,4,3,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,6,3]) H0
    routeAtom531x63 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,6,4,4,3]) H1
    routeAtom521x44 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,8,6,4,4,3,1]) H2
    routeAtom432x81 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x65 : Reach 40 [9,8,6,5,3,2,2] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,5,3,2,1,1]) (y:=[9,6,3]) H0
    routeAtom531x63 routeMove50x39 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,1]) (y:=[9,8,6,3]) H1
    routeAtom332x8 routeMove50x40 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,8,6,5,3,2,2]) H2
    routeAtom621x522 routeMove50x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x66 : Reach 40 [9,8,6,5,3,3,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,6,3]) H0
    routeAtom531x63 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,6,5,3,3]) H1
    routeAtom521x53 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,8,6,5,3,3,1]) H2
    routeAtom432x81 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove50x42 : ([8,7,6,2,1]++[3,3,3]).Perm [8,7,6,3,3,3,2,1] ∨ ShortTurn ([8,7,6,2,1]++[3,3,3]) [8,7,6,3,3,3,2,1] :=
  Or.inl (by decide +kernel)

theorem routeMove50x43 : ([8,7,6,3,3,3,2,1]++[5,2,1]).Perm [11,9,7,4,4,3,2,1] ∨ ShortTurn ([8,7,6,3,3,3,2,1]++[5,2,1]) [11,9,7,4,4,3,2,1] :=
  Or.inr (by decide +kernel)

theorem route50x67 : Reach 40 [9,9,4,4,3,3,3] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove50x42 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,1]) (y:=[9,9,4,4]) H1
    routeAtom521x44 routeMove50x43 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,9,4,4,3,3,3]) H2
    routeAtom621x333 routeMove50x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x68 : Reach 40 [9,9,4,4,4,3,2] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove50x42 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,1]) (y:=[9,9,4,4]) H1
    routeAtom521x44 routeMove50x43 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,9,4,4,4,3,2]) H2
    routeAtom621x432 routeMove50x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x69 : Reach 40 [9,9,5,4,3,3,2] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove50x42 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,1]) (y:=[9,9,5,3]) H1
    routeAtom521x53 routeMove50x43 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,9,5,4,3,3,2]) H2
    routeAtom621x432 routeMove50x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x70 : Reach 40 [9,9,5,4,4,2,2] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove50x42 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,1]) (y:=[9,9,4,4]) H1
    routeAtom521x44 routeMove50x43 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,9,5,4,4,2,2]) H2
    routeAtom621x522 routeMove50x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x71 : Reach 40 [9,9,5,4,4,3,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove50x42 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,1]) (y:=[9,9,4,4]) H1
    routeAtom521x44 routeMove50x43 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,9,5,4,4,3,1]) H2
    routeAtom621x531 routeMove50x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x72 : Reach 40 [9,9,5,5,3,2,2] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove50x42 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,1]) (y:=[9,9,5,3]) H1
    routeAtom521x53 routeMove50x43 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,9,5,5,3,2,2]) H2
    routeAtom621x522 routeMove50x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x73 : Reach 40 [9,9,5,5,3,3,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove50x42 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,1]) (y:=[9,9,5,3]) H1
    routeAtom521x53 routeMove50x43 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,9,5,5,3,3,1]) H2
    routeAtom621x531 routeMove50x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x74 : Reach 40 [2,2,2,2,1,1,1,1] := by
  have H0 := Route.step (v:=[11,9,7,6,4,3,2,1,1]) (y:=[2,2,1,1]) (Route.start 28)
    routeAtom42x2211 routeMove50x0 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[2,2,2,2,1,1,1,1]) H0
    routeAtom42x2211 routeMove50x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route50x75 : Reach 40 [3,2,2,1,1,1,1,1] := by
  have H0 := Route.step (v:=[11,9,7,6,4,3,2,1,1]) (y:=[3,2,1]) (Route.start 28)
    routeAtom42x321 routeMove50x0 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[3,2,2,1,1,1,1,1]) H0
    routeAtom42x21111 routeMove50x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route50x76 : Reach 40 [3,3,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[11,9,7,6,4,3,2,1,1]) (y:=[3,3]) (Route.start 28)
    routeAtom42x33 routeMove50x0 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[3,3,1,1,1,1,1,1]) H0
    routeAtom42x111111 routeMove50x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route50x77 : Reach 40 [4,2,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[11,9,7,6,4,3,2,1,1]) (y:=[4,1,1]) (Route.start 28)
    routeAtom42x411 routeMove50x0 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[4,2,1,1,1,1,1,1]) H0
    routeAtom42x21111 routeMove50x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route50x78 : Reach 40 [2,2,2,2,2,2,2,2] := by
  have H0 := Route.step (v:=[11,9,7,6,3,2,2,1,1]) (y:=[2,2,2,2]) (Route.start 24)
    routeAtom44x2222 routeMove50x2 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[2,2,2,2,2,2,2,2]) H0
    routeAtom44x2222 routeMove50x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route50x79 : Reach 40 [3,2,2,2,2,2,2,1] := by
  have H0 := Route.step (v:=[11,9,7,6,4,2,2,1,1]) (y:=[3,2,2,2]) (Route.start 24)
    routeAtom54x3222 routeMove50x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[3,2,2,2,2,2,2,1]) H0
    routeAtom43x2221 routeMove50x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route50x80 : Reach 40 [4,2,2,2,2,2,1,1] := by
  have H0 := Route.step (v:=[11,9,7,6,4,2,2,1,1]) (y:=[4,2,2,1]) (Route.start 24)
    routeAtom54x4221 routeMove50x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[4,2,2,2,2,2,1,1]) H0
    routeAtom43x2221 routeMove50x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route50x81 : Reach 40 [3,2,2,2,2,2,2,2] := by
  have H0 := Route.step (v:=[11,9,7,4,4,3,2,1,1]) (y:=[3,2,2,2]) (Route.start 23)
    routeAtom63x3222 routeMove50x8 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[3,2,2,2,2,2,2,2]) H0
    routeAtom62x2222 routeMove50x9 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route50x82 : Reach 40 [5,4,3,2,2,2,1,1] := by
  have H0 := Route.step (v:=[10,8,7,6,4,2,1,1]) (y:=[4,3,2]) (Route.start 20)
    routeAtom54x432 routeMove50x10 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,4,3,2,1,1]) (y:=[5,4,3,2,2,2]) H0
    routeAtom432x522 routeMove50x11 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[5,4,3,2,2,2,1,1]) H1
    routeAtom2x11 routeMove50x12 (by decide +kernel)
  exact Route.reach H2 (by decide)

theorem route50x83 : Reach 40 [5,4,4,2,2,1,1,1] := by
  have H0 := Route.step (v:=[10,8,7,6,4,2,1,1]) (y:=[4,4,1]) (Route.start 20)
    routeAtom54x441 routeMove50x10 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,4,3,2,1,1]) (y:=[5,4,4,2,2,1]) H0
    routeAtom432x522 routeMove50x11 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[5,4,4,2,2,1,1,1]) H1
    routeAtom2x11 routeMove50x12 (by decide +kernel)
  exact Route.reach H2 (by decide)

theorem route50x84 : Reach 40 [7,3,2,2,2,2,1,1] := by
  have H0 := Route.step (v:=[10,8,7,6,4,2,1,1]) (y:=[3,2,2,2]) (Route.start 20)
    routeAtom54x3222 routeMove50x10 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,4,3,2,1,1]) (y:=[7,3,2,2,2,2]) H0
    routeAtom432x72 routeMove50x11 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,3,2,2,2,2,1,1]) H1
    routeAtom2x11 routeMove50x12 (by decide +kernel)
  exact Route.reach H2 (by decide)

theorem route50x85 : Reach 40 [7,4,2,2,2,1,1,1] := by
  have H0 := Route.step (v:=[10,8,7,6,4,2,1,1]) (y:=[4,2,2,1]) (Route.start 20)
    routeAtom54x4221 routeMove50x10 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,4,3,2,1,1]) (y:=[7,4,2,2,2,1]) H0
    routeAtom432x72 routeMove50x11 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,4,2,2,2,1,1,1]) H1
    routeAtom2x11 routeMove50x12 (by decide +kernel)
  exact Route.reach H2 (by decide)

theorem routeMove50x44 : ([7,6,5,4,3,2,1]++[4,4,1]).Perm [7,6,5,4,4,4,3,2,1,1] ∨ ShortTurn ([7,6,5,4,3,2,1]++[4,4,1]) [7,6,5,4,4,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

theorem routeMove50x45 : ([7,6,5,4,4,4,3,2,1,1]++[2]).Perm [11,9,7,6,3,2,1] ∨ ShortTurn ([7,6,5,4,4,4,3,2,1,1]++[2]) [11,9,7,6,3,2,1] :=
  Or.inr (by decide +kernel)

theorem routeMove50x46 : ([11,9,7,6,3,2,1]++[4,4,1]).Perm [11,9,7,6,4,4,3,2,1,1] ∨ ShortTurn ([11,9,7,6,3,2,1]++[4,4,1]) [11,9,7,6,4,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

theorem route50x86 : Reach 40 [6,5,4,3,1,1,1,1] := by
  have H0 := Route.step (v:=[7,6,5,4,4,4,3,2,1,1]) (y:=[5,4]) (Route.start 18)
    routeAtom441x54 routeMove50x44 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,3,2,1]) (y:=[5,4,1,1]) H0
    routeAtom2x11 routeMove50x45 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,2,1,1]) (y:=[6,5,4,3,1,1]) H1
    routeAtom441x63 routeMove50x46 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[6,5,4,3,1,1,1,1]) H2
    routeAtom2x11 routeMove50x12 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x87 : Reach 40 [6,6,3,3,1,1,1,1] := by
  have H0 := Route.step (v:=[7,6,5,4,4,4,3,2,1,1]) (y:=[6,3]) (Route.start 18)
    routeAtom441x63 routeMove50x44 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,3,2,1]) (y:=[6,3,1,1]) H0
    routeAtom2x11 routeMove50x45 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,2,1,1]) (y:=[6,6,3,3,1,1]) H1
    routeAtom441x63 routeMove50x46 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[6,6,3,3,1,1,1,1]) H2
    routeAtom2x11 routeMove50x12 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x88 : Reach 40 [7,3,3,2,2,2,2,1] := by
  have H0 := Route.step (v:=[7,6,5,5,4,4,3,2,1]) (y:=[3,2,2,2]) (Route.start 18)
    routeAtom54x3222 routeMove50x13 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,2,1]) (y:=[3,3,2,2,2]) H0
    routeAtom21x3 routeMove50x14 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1]) (y:=[7,3,3,2,2,2,2]) H1
    routeAtom432x72 routeMove50x15 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,3,3,2,2,2,2,1]) H2
    routeAtom1x1 routeMove50x16 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove50x47 : ([6,5,5,4,4,2,2,1,1]++[5,3]).Perm [11,9,7,6,4,1] ∨ ShortTurn ([6,5,5,4,4,2,2,1,1]++[5,3]) [11,9,7,6,4,1] :=
  Or.inr (by decide +kernel)

theorem routeMove50x48 : ([11,9,7,6,4,1]++[4,3,1]).Perm [11,9,7,6,4,4,3,1,1] ∨ ShortTurn ([11,9,7,6,4,1]++[4,3,1]) [11,9,7,6,4,4,3,1,1] :=
  Or.inl (by decide +kernel)

theorem route50x89 : Reach 40 [5,5,4,4,3,3,3,1] := by
  have H0 := Route.step (v:=[6,5,5,4,4,2,2,1,1]) (y:=[5,3]) (Route.start 12)
    routeAtom521x53 routeMove50x17 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,1]) (y:=[5,4,3,3,1]) H0
    routeAtom53x431 routeMove50x47 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,1,1]) (y:=[5,5,4,3,3,3,1]) H1
    routeAtom431x53 routeMove50x48 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[5,5,4,4,3,3,3,1]) H2
    routeAtom22x4 routeMove50x20 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x90 : Reach 40 [6,5,4,4,3,2,2,2] := by
  have H0 := Route.step (v:=[6,5,5,4,4,2,2,1,1]) (y:=[5,3]) (Route.start 12)
    routeAtom521x53 routeMove50x17 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,1]) (y:=[5,4,3,2,2]) H0
    routeAtom53x422 routeMove50x47 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,1,1]) (y:=[6,5,4,3,2,2,2]) H1
    routeAtom431x62 routeMove50x48 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[6,5,4,4,3,2,2,2]) H2
    routeAtom22x4 routeMove50x20 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove50x49 : ([6,5,4,4,2,1]++[5,3,1]).Perm [6,5,5,4,4,3,2,1,1] ∨ ShortTurn ([6,5,4,4,2,1]++[5,3,1]) [6,5,5,4,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

theorem routeMove50x50 : ([6,5,5,4,4,3,2,1,1]++[5,2]).Perm [11,9,7,6,4,1] ∨ ShortTurn ([6,5,5,4,4,3,2,1,1]++[5,2]) [11,9,7,6,4,1] :=
  Or.inr (by decide +kernel)

theorem routeMove50x51 : ([11,9,7,6,4,1]++[4,3,2]).Perm [11,9,7,6,4,4,3,2,1] ∨ ShortTurn ([11,9,7,6,4,1]++[4,3,2]) [11,9,7,6,4,4,3,2,1] :=
  Or.inl (by decide +kernel)

theorem route50x91 : Reach 40 [7,6,3,3,3,2,2,2] := by
  have H0 := Route.step (v:=[6,5,5,4,4,3,2,1,1]) (y:=[6,3]) (Route.start 12)
    routeAtom531x63 routeMove50x49 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,1]) (y:=[6,3,3,2,2]) H0
    routeAtom52x322 routeMove50x50 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,2,1]) (y:=[7,6,3,3,2,2,2]) H1
    routeAtom432x72 routeMove50x51 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,6,3,3,3,2,2,2]) H2
    routeAtom21x3 routeMove50x31 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove50x52 : ([6,5,4,4,2,1]++[3,1]).Perm [8,6,5,4,2,1] ∨ ShortTurn ([6,5,4,4,2,1]++[3,1]) [8,6,5,4,2,1] :=
  Or.inr (by decide +kernel)

theorem routeMove50x53 : ([8,6,5,4,2,1]++[5,4]).Perm [8,7,6,6,4,2,1,1] ∨ ShortTurn ([8,6,5,4,2,1]++[5,4]) [8,7,6,6,4,2,1,1] :=
  Or.inr (by decide +kernel)

theorem routeMove50x54 : ([8,7,6,6,4,2,1,1]++[4,3,2]).Perm [11,9,7,6,4,4,2,1] ∨ ShortTurn ([8,7,6,6,4,2,1,1]++[4,3,2]) [11,9,7,6,4,4,2,1] :=
  Or.inr (by decide +kernel)

theorem route50x92 : Reach 40 [7,6,4,3,2,2,2,2] := by
  have H0 := Route.step (v:=[8,6,5,4,2,1]) (y:=[2,2]) (Route.start 12)
    routeAtom31x22 routeMove50x52 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,6,4,2,1,1]) (y:=[4,3,2,2,2]) H0
    routeAtom54x432 routeMove50x53 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,2,1]) (y:=[7,4,3,2,2,2,2]) H1
    routeAtom432x72 routeMove50x54 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,6,4,3,2,2,2,2]) H2
    routeAtom321x6 routeMove50x27 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove50x55 : ([11,9,7,6,2,1]++[4,3,2]).Perm [11,9,7,6,4,3,2,2,1] ∨ ShortTurn ([11,9,7,6,2,1]++[4,3,2]) [11,9,7,6,4,3,2,2,1] :=
  Or.inl (by decide +kernel)

theorem routeMove50x56 : ([11,9,7,6,4,3,2,2,1]++[4,1]).Perm [11,9,7,6,4,4,3,2,2,1,1] ∨ ShortTurn ([11,9,7,6,4,3,2,2,1]++[4,1]) [11,9,7,6,4,4,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

theorem route50x93 : Reach 40 [7,6,4,4,2,2,2,1] := by
  have H0 := Route.step (v:=[6,5,4,4,4,4,2,1]) (y:=[4,4]) (Route.start 12)
    routeAtom44x44 routeMove50x21 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,2,1]) (y:=[6,4,4]) H0
    routeAtom321x6 routeMove50x22 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,2,2,1]) (y:=[7,6,4,4,2]) H1
    routeAtom432x72 routeMove50x55 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,6,4,4,2,2,2,1]) H2
    routeAtom41x221 routeMove50x56 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove50x57 : ([6,5,4,4,2,1]++[5,2,1]).Perm [9,7,5,5,3,1] ∨ ShortTurn ([6,5,4,4,2,1]++[5,2,1]) [9,7,5,5,3,1] :=
  Or.inr (by decide +kernel)

theorem routeMove50x58 : ([9,7,5,5,3,1]++[3,3,2]).Perm [9,8,7,4,4,2,2,1,1] ∨ ShortTurn ([9,7,5,5,3,1]++[3,3,2]) [9,8,7,4,4,2,2,1,1] :=
  Or.inr (by decide +kernel)

theorem routeMove50x59 : ([9,8,7,4,4,2,2,1,1]++[6,3]).Perm [11,9,7,6,4,4,3,2,1] ∨ ShortTurn ([9,8,7,4,4,2,2,1,1]++[6,3]) [11,9,7,6,4,4,3,2,1] :=
  Or.inr (by decide +kernel)

theorem route50x94 : Reach 40 [8,5,3,3,3,2,2,2] := by
  have H0 := Route.step (v:=[9,7,5,5,3,1]) (y:=[5,3]) (Route.start 12)
    routeAtom521x53 routeMove50x57 (by decide +kernel)
  have H1 := Route.step (v:=[9,8,7,4,4,2,2,1,1]) (y:=[8,5,3]) H0
    routeAtom332x8 routeMove50x58 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,2,1]) (y:=[8,5,3,3,2,2,2]) H1
    routeAtom63x3222 routeMove50x59 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,5,3,3,3,2,2,2]) H2
    routeAtom21x3 routeMove50x31 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove50x60 : ([6,5,4,4,2,1]++[5,3,1]).Perm [9,7,6,5,3,1] ∨ ShortTurn ([6,5,4,4,2,1]++[5,3,1]) [9,7,6,5,3,1] :=
  Or.inr (by decide +kernel)

theorem routeMove50x61 : ([9,7,6,5,3,1]++[3,3,2]).Perm [9,8,7,4,4,3,2,1,1] ∨ ShortTurn ([9,7,6,5,3,1]++[3,3,2]) [9,8,7,4,4,3,2,1,1] :=
  Or.inr (by decide +kernel)

theorem routeMove50x62 : ([9,8,7,4,4,3,2,1,1]++[6,2]).Perm [11,9,7,6,4,4,3,2,1] ∨ ShortTurn ([9,8,7,4,4,3,2,1,1]++[6,2]) [11,9,7,6,4,4,3,2,1] :=
  Or.inr (by decide +kernel)

theorem route50x95 : Reach 40 [8,5,4,3,2,2,2,2] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1]) (y:=[5,4]) (Route.start 12)
    routeAtom531x54 routeMove50x60 (by decide +kernel)
  have H1 := Route.step (v:=[9,8,7,4,4,3,2,1,1]) (y:=[8,5,4]) H0
    routeAtom332x8 routeMove50x61 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,2,1]) (y:=[8,5,4,2,2,2,2]) H1
    routeAtom62x2222 routeMove50x62 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,5,4,3,2,2,2,2]) H2
    routeAtom21x3 routeMove50x31 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove50x63 : ([6,5,4,4,2,1]++[3,3,2]).Perm [9,8,6,4,2,1] ∨ ShortTurn ([6,5,4,4,2,1]++[3,3,2]) [9,8,6,4,2,1] :=
  Or.inr (by decide +kernel)

theorem routeMove50x64 : ([9,8,6,4,2,1]++[5,2,1]).Perm [9,8,6,5,4,2,2,1,1] ∨ ShortTurn ([9,8,6,4,2,1]++[5,2,1]) [9,8,6,5,4,2,2,1,1] :=
  Or.inl (by decide +kernel)

theorem routeMove50x65 : ([9,8,6,5,4,2,2,1,1]++[4,3]).Perm [11,9,7,6,4,3,2,2,1] ∨ ShortTurn ([9,8,6,5,4,2,2,1,1]++[4,3]) [11,9,7,6,4,3,2,2,1] :=
  Or.inr (by decide +kernel)

theorem route50x96 : Reach 40 [8,5,4,3,3,2,2,1] := by
  have H0 := Route.step (v:=[9,8,6,4,2,1]) (y:=[8]) (Route.start 12)
    routeAtom332x8 routeMove50x63 (by decide +kernel)
  have H1 := Route.step (v:=[9,8,6,5,4,2,2,1,1]) (y:=[8,5,3]) H0
    routeAtom521x53 routeMove50x64 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,2,2,1]) (y:=[8,5,4,3,3]) H1
    routeAtom43x43 routeMove50x65 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,5,4,3,3,2,2,1]) H2
    routeAtom41x221 routeMove50x56 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x97 : Reach 40 [8,6,3,3,2,2,2,2] := by
  have H0 := Route.step (v:=[9,7,6,5,3,1]) (y:=[6,3]) (Route.start 12)
    routeAtom531x63 routeMove50x60 (by decide +kernel)
  have H1 := Route.step (v:=[9,8,7,4,4,3,2,1,1]) (y:=[8,6,3]) H0
    routeAtom332x8 routeMove50x61 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,2,1]) (y:=[8,6,3,2,2,2,2]) H1
    routeAtom62x2222 routeMove50x62 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,6,3,3,2,2,2,2]) H2
    routeAtom21x3 routeMove50x31 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove50x66 : ([9,8,6,4,2,1]++[5,4]).Perm [9,8,6,5,4,4,2,1] ∨ ShortTurn ([9,8,6,4,2,1]++[5,4]) [9,8,6,5,4,4,2,1] :=
  Or.inl (by decide +kernel)

theorem routeMove50x67 : ([9,8,6,5,4,4,2,1]++[3,2,1]).Perm [11,9,7,6,4,3,2,2,1] ∨ ShortTurn ([9,8,6,5,4,4,2,1]++[3,2,1]) [11,9,7,6,4,3,2,2,1] :=
  Or.inr (by decide +kernel)

theorem route50x98 : Reach 40 [8,6,4,3,2,2,2,1] := by
  have H0 := Route.step (v:=[9,8,6,4,2,1]) (y:=[8]) (Route.start 12)
    routeAtom332x8 routeMove50x63 (by decide +kernel)
  have H1 := Route.step (v:=[9,8,6,5,4,4,2,1]) (y:=[8,4,3,2]) H0
    routeAtom54x432 routeMove50x66 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,2,2,1]) (y:=[8,6,4,3,2]) H1
    routeAtom321x6 routeMove50x67 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,6,4,3,2,2,2,1]) H2
    routeAtom41x221 routeMove50x56 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x99 : Reach 40 [8,6,4,4,2,2,1,1] := by
  have H0 := Route.step (v:=[6,5,4,4,4,4,2,1]) (y:=[4,4]) (Route.start 12)
    routeAtom44x44 routeMove50x21 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,2,1]) (y:=[6,4,4]) H0
    routeAtom321x6 routeMove50x22 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,2,2,1]) (y:=[8,6,4,4,1]) H1
    routeAtom432x81 routeMove50x55 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,6,4,4,2,2,1,1]) H2
    routeAtom41x221 routeMove50x56 (by decide +kernel)
  exact Route.reach H3 (by decide)

def routeTable50Part0 : List (List ℕ) := [
  [3,3,3,3],
  [4,4,4,4],
  [3,3,3,2,1],
  [4,3,3,1,1],
  [4,4,3,3,2],
  [4,4,4,2,2],
  [4,4,4,3,1],
  [3,3,2,2,1,1],
  [3,3,3,1,1,1],
  [4,3,2,1,1,1],
  [4,4,1,1,1,1],
  [4,3,3,2,2,2],
  [4,4,2,2,2,2],
  [4,4,3,2,2,1],
  [4,4,4,2,1,1],
  [4,3,3,3,2,2],
  [3,2,2,2,1,1,1],
  [3,3,2,1,1,1,1],
  [4,2,2,1,1,1,1],
  [4,3,1,1,1,1,1],
  [3,3,2,2,2,2,2],
  [4,2,2,2,2,2,2],
  [4,3,2,2,2,2,1],
  [4,4,2,2,2,1,1],
  [3,3,3,2,2,2,2],
  [4,3,2,2,2,2,2],
  [5,4,4,3,2,1,1],
  [5,4,4,4,1,1,1],
  [6,4,4,3,1,1,1],
  [7,4,3,2,2,1,1],
  [7,4,4,2,1,1,1],
  [7,4,3,3,2,2,1],
  [7,4,4,3,2,1,1],
  [8,4,4,3,1,1,1],
  [5,5,4,4,4,3,3],
  [6,5,4,4,3,3,3],
  [6,5,4,4,4,3,2],
  [9,5,4,3,3,2,2],
  [9,5,4,3,3,3,1],
  [8,5,5,5,4,4,4],
  [8,6,5,5,4,4,3],
  [8,6,6,5,4,3,3],
  [8,6,6,6,3,3,3],
  [8,7,5,5,4,4,2],
  [8,7,6,5,4,3,2],
  [8,7,6,6,3,3,2],
  [8,8,5,5,4,4,1],
  [8,8,6,5,4,3,1],
  [8,8,6,6,3,3,1],
  [9,5,5,5,4,4,3],
  [9,6,5,4,4,4,3],
  [9,6,5,5,4,3,3],
  [9,6,6,4,4,3,3],
  [9,6,6,5,3,3,3],
  [9,7,5,4,4,4,2],
  [9,7,5,5,4,3,2],
  [9,7,6,4,4,3,2],
  [9,7,6,5,3,3,2],
  [9,8,5,4,3,3,3],
  [9,8,5,4,4,3,2],
  [9,8,5,4,4,4,1],
  [9,8,5,5,4,2,2],
  [9,8,5,5,4,3,1],
  [9,8,6,4,3,3,2],
  [9,8,6,4,4,3,1],
  [9,8,6,5,3,2,2],
  [9,8,6,5,3,3,1],
  [9,9,4,4,3,3,3],
  [9,9,4,4,4,3,2],
  [9,9,5,4,3,3,2],
  [9,9,5,4,4,2,2],
  [9,9,5,4,4,3,1],
  [9,9,5,5,3,2,2],
  [9,9,5,5,3,3,1],
  [2,2,2,2,1,1,1,1],
  [3,2,2,1,1,1,1,1],
  [3,3,1,1,1,1,1,1],
  [4,2,1,1,1,1,1,1],
  [2,2,2,2,2,2,2,2],
  [3,2,2,2,2,2,2,1],
  [4,2,2,2,2,2,1,1],
  [3,2,2,2,2,2,2,2],
  [5,4,3,2,2,2,1,1],
  [5,4,4,2,2,1,1,1],
  [7,3,2,2,2,2,1,1],
  [7,4,2,2,2,1,1,1],
  [6,5,4,3,1,1,1,1],
  [6,6,3,3,1,1,1,1],
  [7,3,3,2,2,2,2,1],
  [5,5,4,4,3,3,3,1],
  [6,5,4,4,3,2,2,2],
  [7,6,3,3,3,2,2,2],
  [7,6,4,3,2,2,2,2],
  [7,6,4,4,2,2,2,1],
  [8,5,3,3,3,2,2,2],
  [8,5,4,3,2,2,2,2],
  [8,5,4,3,3,2,2,1],
  [8,6,3,3,2,2,2,2],
  [8,6,4,3,2,2,2,1],
  [8,6,4,4,2,2,1,1]]

theorem routeTable50Part0_valid : ∀ w ∈ routeTable50Part0, Reach 40 w := by
  simp only [routeTable50Part0,List.forall_mem_cons]
  exact ⟨route50x0,
    route50x1,
    route50x2,
    route50x3,
    route50x4,
    route50x5,
    route50x6,
    route50x7,
    route50x8,
    route50x9,
    route50x10,
    route50x11,
    route50x12,
    route50x13,
    route50x14,
    route50x15,
    route50x16,
    route50x17,
    route50x18,
    route50x19,
    route50x20,
    route50x21,
    route50x22,
    route50x23,
    route50x24,
    route50x25,
    route50x26,
    route50x27,
    route50x28,
    route50x29,
    route50x30,
    route50x31,
    route50x32,
    route50x33,
    route50x34,
    route50x35,
    route50x36,
    route50x37,
    route50x38,
    route50x39,
    route50x40,
    route50x41,
    route50x42,
    route50x43,
    route50x44,
    route50x45,
    route50x46,
    route50x47,
    route50x48,
    route50x49,
    route50x50,
    route50x51,
    route50x52,
    route50x53,
    route50x54,
    route50x55,
    route50x56,
    route50x57,
    route50x58,
    route50x59,
    route50x60,
    route50x61,
    route50x62,
    route50x63,
    route50x64,
    route50x65,
    route50x66,
    route50x67,
    route50x68,
    route50x69,
    route50x70,
    route50x71,
    route50x72,
    route50x73,
    route50x74,
    route50x75,
    route50x76,
    route50x77,
    route50x78,
    route50x79,
    route50x80,
    route50x81,
    route50x82,
    route50x83,
    route50x84,
    route50x85,
    route50x86,
    route50x87,
    route50x88,
    route50x89,
    route50x90,
    route50x91,
    route50x92,
    route50x93,
    route50x94,
    route50x95,
    route50x96,
    route50x97,
    route50x98,
    route50x99,by simp⟩

#print axioms routeTable50Part0_valid
end
end KiwiLean.S0047.FiniteCore
