import KiwiLean.S0047.FiniteRouteAtoms27
import KiwiLean.S0047.FiniteRouteAtoms30
import KiwiLean.S0047.FiniteRouteAtoms37
import KiwiLean.S0047.FiniteRouteAtoms46
import KiwiLean.S0047.FiniteRouteAtoms48

/-! Column patterns restored from earlier source degrees at degree 48. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem routeMove48x0 : ([9,7,6,5,4,3,2,1,1]++[3,2]).Perm [11,9,7,5,4,3,2,1,1] ∨ ShortTurn ([9,7,6,5,4,3,2,1,1]++[3,2]) [11,9,7,5,4,3,2,1,1] :=
  Or.inr (by decide +kernel)

theorem routeMove48x1 : ([11,9,7,5,4,3,2,1,1]++[3,2]).Perm [11,9,7,5,4,3,3,2,2,1,1] ∨ ShortTurn ([11,9,7,5,4,3,2,1,1]++[3,2]) [11,9,7,5,4,3,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

theorem route48x0 : Reach 38 [3,3,2,2] := by
  have H0 := Route.step (v:=[11,9,7,5,4,3,2,1,1]) (y:=[3,2]) (Route.start 28)
    routeAtom32x32 routeMove48x0 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[3,3,2,2]) H0
    routeAtom32x32 routeMove48x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x1 : Reach 38 [4,3,2,1] := by
  have H0 := Route.step (v:=[11,9,7,5,4,3,2,1,1]) (y:=[3,2]) (Route.start 28)
    routeAtom32x32 routeMove48x0 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[4,3,2,1]) H0
    routeAtom32x41 routeMove48x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x2 : Reach 38 [4,4,1,1] := by
  have H0 := Route.step (v:=[11,9,7,5,4,3,2,1,1]) (y:=[4,1]) (Route.start 28)
    routeAtom32x41 routeMove48x0 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[4,4,1,1]) H0
    routeAtom32x41 routeMove48x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem routeMove48x2 : ([9,7,5,4,3,2,2,1,1]++[4,3]).Perm [11,9,7,5,3,2,2,1,1] ∨ ShortTurn ([9,7,5,4,3,2,2,1,1]++[4,3]) [11,9,7,5,3,2,2,1,1] :=
  Or.inr (by decide +kernel)

theorem routeMove48x3 : ([11,9,7,5,3,2,2,1,1]++[4,3]).Perm [11,9,7,5,4,3,3,2,2,1,1] ∨ ShortTurn ([11,9,7,5,3,2,2,1,1]++[4,3]) [11,9,7,5,4,3,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

theorem route48x3 : Reach 38 [4,4,3,3] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,2,1,1]) (y:=[4,3]) (Route.start 24)
    routeAtom43x43 routeMove48x2 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[4,4,3,3]) H0
    routeAtom43x43 routeMove48x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem routeMove48x4 : ([9,7,5,3,3,2,2,1,1]++[4,4]).Perm [11,9,7,5,3,2,2,1,1] ∨ ShortTurn ([9,7,5,3,3,2,2,1,1]++[4,4]) [11,9,7,5,3,2,2,1,1] :=
  Or.inr (by decide +kernel)

theorem route48x4 : Reach 38 [4,4,4,3] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,2,1,1]) (y:=[4,4]) (Route.start 23)
    routeAtom44x44 routeMove48x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[4,4,4,3]) H0
    routeAtom43x43 routeMove48x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem routeMove48x5 : ([8,6,5,4,3,2,1,1]++[4,3,2]).Perm [11,9,7,5,3,2,1,1] ∨ ShortTurn ([8,6,5,4,3,2,1,1]++[4,3,2]) [11,9,7,5,3,2,1,1] :=
  Or.inr (by decide +kernel)

theorem routeMove48x6 : ([11,9,7,5,3,2,1,1]++[4,3,2]).Perm [11,9,7,5,4,3,3,2,2,1,1] ∨ ShortTurn ([11,9,7,5,3,2,1,1]++[4,3,2]) [11,9,7,5,4,3,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

theorem route48x5 : Reach 38 [5,5,4,4] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[5,4]) (Route.start 20)
    routeAtom432x54 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[5,5,4,4]) H0
    routeAtom432x54 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x6 : Reach 38 [6,5,4,3] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[5,4]) (Route.start 20)
    routeAtom432x54 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[6,5,4,3]) H0
    routeAtom432x63 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x7 : Reach 38 [6,6,3,3] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[6,3]) (Route.start 20)
    routeAtom432x63 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[6,6,3,3]) H0
    routeAtom432x63 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x8 : Reach 38 [7,5,4,2] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[5,4]) (Route.start 20)
    routeAtom432x54 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[7,5,4,2]) H0
    routeAtom432x72 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x9 : Reach 38 [7,6,3,2] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[6,3]) (Route.start 20)
    routeAtom432x63 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[7,6,3,2]) H0
    routeAtom432x72 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x10 : Reach 38 [7,7,2,2] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[7,2]) (Route.start 20)
    routeAtom432x72 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[7,7,2,2]) H0
    routeAtom432x72 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x11 : Reach 38 [8,5,4,1] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[5,4]) (Route.start 20)
    routeAtom432x54 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,5,4,1]) H0
    routeAtom432x81 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x12 : Reach 38 [8,6,3,1] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[6,3]) (Route.start 20)
    routeAtom432x63 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,6,3,1]) H0
    routeAtom432x81 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x13 : Reach 38 [8,7,2,1] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[7,2]) (Route.start 20)
    routeAtom432x72 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,7,2,1]) H0
    routeAtom432x81 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x14 : Reach 38 [8,8,1,1] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[8,1]) (Route.start 20)
    routeAtom432x81 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,8,1,1]) H0
    routeAtom432x81 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x15 : Reach 38 [3,2,2,2,1] := by
  have H0 := Route.step (v:=[11,9,7,5,4,3,2,1,1]) (y:=[3,2]) (Route.start 28)
    routeAtom32x32 routeMove48x0 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[3,2,2,2,1]) H0
    routeAtom32x221 routeMove48x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x16 : Reach 38 [3,3,2,1,1] := by
  have H0 := Route.step (v:=[11,9,7,5,4,3,2,1,1]) (y:=[3,2]) (Route.start 28)
    routeAtom32x32 routeMove48x0 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[3,3,2,1,1]) H0
    routeAtom32x311 routeMove48x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x17 : Reach 38 [4,2,2,1,1] := by
  have H0 := Route.step (v:=[11,9,7,5,4,3,2,1,1]) (y:=[4,1]) (Route.start 28)
    routeAtom32x41 routeMove48x0 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[4,2,2,1,1]) H0
    routeAtom32x221 routeMove48x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x18 : Reach 38 [4,3,1,1,1] := by
  have H0 := Route.step (v:=[11,9,7,5,4,3,2,1,1]) (y:=[4,1]) (Route.start 28)
    routeAtom32x41 routeMove48x0 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[4,3,1,1,1]) H0
    routeAtom32x311 routeMove48x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem routeMove48x7 : ([9,7,5,4,3,2,2,1,1]++[5,3]).Perm [11,9,7,5,4,2,2,1,1] ∨ ShortTurn ([9,7,5,4,3,2,2,1,1]++[5,3]) [11,9,7,5,4,2,2,1,1] :=
  Or.inr (by decide +kernel)

theorem routeMove48x8 : ([11,9,7,5,4,2,2,1,1]++[3,3]).Perm [11,9,7,5,4,3,3,2,2,1,1] ∨ ShortTurn ([11,9,7,5,4,2,2,1,1]++[3,3]) [11,9,7,5,4,3,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

theorem route48x19 : Reach 38 [3,3,3,3,2] := by
  have H0 := Route.step (v:=[11,9,7,5,4,2,2,1,1]) (y:=[3,3,2]) (Route.start 24)
    routeAtom53x332 routeMove48x7 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[3,3,3,3,2]) H0
    routeAtom33x33 routeMove48x8 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x20 : Reach 38 [4,3,3,3,1] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,2,1,1]) (y:=[4,3]) (Route.start 24)
    routeAtom43x43 routeMove48x2 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[4,3,3,3,1]) H0
    routeAtom43x331 routeMove48x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem routeMove48x9 : ([9,7,5,3,3,2,2,1,1]++[5,4]).Perm [11,9,7,5,4,2,2,1,1] ∨ ShortTurn ([9,7,5,3,3,2,2,1,1]++[5,4]) [11,9,7,5,4,2,2,1,1] :=
  Or.inr (by decide +kernel)

theorem route48x21 : Reach 38 [3,3,3,3,3] := by
  have H0 := Route.step (v:=[11,9,7,5,4,2,2,1,1]) (y:=[3,3,3]) (Route.start 23)
    routeAtom54x333 routeMove48x9 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[3,3,3,3,3]) H0
    routeAtom33x33 routeMove48x8 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem routeMove48x10 : ([9,7,5,3,3,2,2,1,1]++[4,3]).Perm [11,9,7,4,3,2,2,1,1] ∨ ShortTurn ([9,7,5,3,3,2,2,1,1]++[4,3]) [11,9,7,4,3,2,2,1,1] :=
  Or.inr (by decide +kernel)

theorem routeMove48x11 : ([11,9,7,4,3,2,2,1,1]++[5,3]).Perm [11,9,7,5,4,3,3,2,2,1,1] ∨ ShortTurn ([11,9,7,4,3,2,2,1,1]++[5,3]) [11,9,7,5,4,3,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

theorem route48x22 : Reach 38 [4,3,3,3,2] := by
  have H0 := Route.step (v:=[11,9,7,4,3,2,2,1,1]) (y:=[4,3]) (Route.start 23)
    routeAtom43x43 routeMove48x10 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[4,3,3,3,2]) H0
    routeAtom53x332 routeMove48x11 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x23 : Reach 38 [4,4,3,2,2] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,2,1,1]) (y:=[4,4]) (Route.start 23)
    routeAtom44x44 routeMove48x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[4,4,3,2,2]) H0
    routeAtom43x322 routeMove48x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x24 : Reach 38 [4,4,4,2,1] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,2,1,1]) (y:=[4,4]) (Route.start 23)
    routeAtom44x44 routeMove48x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[4,4,4,2,1]) H0
    routeAtom43x421 routeMove48x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x25 : Reach 38 [5,4,3,3,3] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[5,4]) (Route.start 20)
    routeAtom432x54 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[5,4,3,3,3]) H0
    routeAtom432x333 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x26 : Reach 38 [5,4,4,3,2] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[5,4]) (Route.start 20)
    routeAtom432x54 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[5,4,4,3,2]) H0
    routeAtom432x432 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x27 : Reach 38 [5,4,4,4,1] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[5,4]) (Route.start 20)
    routeAtom432x54 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[5,4,4,4,1]) H0
    routeAtom432x441 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x28 : Reach 38 [5,5,4,2,2] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[5,4]) (Route.start 20)
    routeAtom432x54 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[5,5,4,2,2]) H0
    routeAtom432x522 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x29 : Reach 38 [5,5,4,3,1] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[5,4]) (Route.start 20)
    routeAtom432x54 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[5,5,4,3,1]) H0
    routeAtom432x531 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x30 : Reach 38 [6,3,3,3,3] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[6,3]) (Route.start 20)
    routeAtom432x63 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[6,3,3,3,3]) H0
    routeAtom432x333 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x31 : Reach 38 [6,4,3,3,2] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[6,3]) (Route.start 20)
    routeAtom432x63 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[6,4,3,3,2]) H0
    routeAtom432x432 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x32 : Reach 38 [6,4,4,3,1] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[6,3]) (Route.start 20)
    routeAtom432x63 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[6,4,4,3,1]) H0
    routeAtom432x441 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x33 : Reach 38 [6,5,3,2,2] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[6,3]) (Route.start 20)
    routeAtom432x63 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[6,5,3,2,2]) H0
    routeAtom432x522 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x34 : Reach 38 [6,5,3,3,1] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[6,3]) (Route.start 20)
    routeAtom432x63 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[6,5,3,3,1]) H0
    routeAtom432x531 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x35 : Reach 38 [6,5,4,2,1] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[5,4]) (Route.start 20)
    routeAtom432x54 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[6,5,4,2,1]) H0
    routeAtom432x621 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x36 : Reach 38 [6,6,3,2,1] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[6,3]) (Route.start 20)
    routeAtom432x63 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[6,6,3,2,1]) H0
    routeAtom432x621 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x37 : Reach 38 [7,3,3,3,2] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[7,2]) (Route.start 20)
    routeAtom432x72 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[7,3,3,3,2]) H0
    routeAtom432x333 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x38 : Reach 38 [7,4,3,2,2] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[7,2]) (Route.start 20)
    routeAtom432x72 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[7,4,3,2,2]) H0
    routeAtom432x432 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x39 : Reach 38 [7,4,4,2,1] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[7,2]) (Route.start 20)
    routeAtom432x72 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[7,4,4,2,1]) H0
    routeAtom432x441 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x40 : Reach 38 [7,5,2,2,2] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[7,2]) (Route.start 20)
    routeAtom432x72 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[7,5,2,2,2]) H0
    routeAtom432x522 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x41 : Reach 38 [7,5,3,2,1] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[7,2]) (Route.start 20)
    routeAtom432x72 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[7,5,3,2,1]) H0
    routeAtom432x531 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x42 : Reach 38 [7,5,4,1,1] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[5,4]) (Route.start 20)
    routeAtom432x54 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[7,5,4,1,1]) H0
    routeAtom432x711 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x43 : Reach 38 [7,6,2,2,1] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[7,2]) (Route.start 20)
    routeAtom432x72 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[7,6,2,2,1]) H0
    routeAtom432x621 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x44 : Reach 38 [7,6,3,1,1] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[6,3]) (Route.start 20)
    routeAtom432x63 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[7,6,3,1,1]) H0
    routeAtom432x711 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x45 : Reach 38 [7,7,2,1,1] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[7,2]) (Route.start 20)
    routeAtom432x72 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[7,7,2,1,1]) H0
    routeAtom432x711 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x46 : Reach 38 [8,3,3,3,1] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[8,1]) (Route.start 20)
    routeAtom432x81 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,3,3,3,1]) H0
    routeAtom432x333 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x47 : Reach 38 [8,5,2,2,1] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[8,1]) (Route.start 20)
    routeAtom432x81 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,5,2,2,1]) H0
    routeAtom432x522 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x48 : Reach 38 [8,5,3,1,1] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[8,1]) (Route.start 20)
    routeAtom432x81 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,5,3,1,1]) H0
    routeAtom432x531 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x49 : Reach 38 [8,6,2,1,1] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[8,1]) (Route.start 20)
    routeAtom432x81 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,6,2,1,1]) H0
    routeAtom432x621 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x50 : Reach 38 [8,7,1,1,1] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[8,1]) (Route.start 20)
    routeAtom432x81 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,7,1,1,1]) H0
    routeAtom432x711 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem routeMove48x12 : ([10,8,6,5,4,3,2,2,1,1]++[3]).Perm [11,9,7,5,4,3,2,2,1,1] ∨ ShortTurn ([10,8,6,5,4,3,2,2,1,1]++[3]) [11,9,7,5,4,3,2,2,1,1] :=
  Or.inr (by decide +kernel)

theorem routeMove48x13 : ([11,9,7,5,4,3,2,2,1,1]++[3]).Perm [11,9,7,5,4,3,3,2,2,1,1] ∨ ShortTurn ([11,9,7,5,4,3,2,2,1,1]++[3]) [11,9,7,5,4,3,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

theorem route48x51 : Reach 38 [1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[11,9,7,5,4,3,2,2,1,1]) (y:=[1,1,1]) (Route.start 32)
    routeAtom3x111 routeMove48x12 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[1,1,1,1,1,1]) H0
    routeAtom3x111 routeMove48x13 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x52 : Reach 38 [2,2,2,2,1,1] := by
  have H0 := Route.step (v:=[11,9,7,5,4,3,2,1,1]) (y:=[2,2,1]) (Route.start 28)
    routeAtom32x221 routeMove48x0 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[2,2,2,2,1,1]) H0
    routeAtom32x221 routeMove48x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x53 : Reach 38 [3,2,2,1,1,1] := by
  have H0 := Route.step (v:=[11,9,7,5,4,3,2,1,1]) (y:=[3,2]) (Route.start 28)
    routeAtom32x32 routeMove48x0 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[3,2,2,1,1,1]) H0
    routeAtom32x2111 routeMove48x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x54 : Reach 38 [3,3,1,1,1,1] := by
  have H0 := Route.step (v:=[11,9,7,5,4,3,2,1,1]) (y:=[3,1,1]) (Route.start 28)
    routeAtom32x311 routeMove48x0 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[3,3,1,1,1,1]) H0
    routeAtom32x311 routeMove48x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x55 : Reach 38 [4,2,1,1,1,1] := by
  have H0 := Route.step (v:=[11,9,7,5,4,3,2,1,1]) (y:=[4,1]) (Route.start 28)
    routeAtom32x41 routeMove48x0 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[4,2,1,1,1,1]) H0
    routeAtom32x2111 routeMove48x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x56 : Reach 38 [3,3,3,3,1,1] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,2,1,1]) (y:=[3,3,1]) (Route.start 24)
    routeAtom43x331 routeMove48x2 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[3,3,3,3,1,1]) H0
    routeAtom43x331 routeMove48x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x57 : Reach 38 [4,3,2,2,2,2] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,2,1,1]) (y:=[4,2,2]) (Route.start 23)
    routeAtom44x422 routeMove48x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[4,3,2,2,2,2]) H0
    routeAtom43x322 routeMove48x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x58 : Reach 38 [4,4,2,2,2,1] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,2,1,1]) (y:=[4,4]) (Route.start 23)
    routeAtom44x44 routeMove48x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[4,4,2,2,2,1]) H0
    routeAtom43x2221 routeMove48x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x59 : Reach 38 [5,3,3,3,3,1] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[3,3,3]) (Route.start 20)
    routeAtom432x333 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[5,3,3,3,3,1]) H0
    routeAtom432x531 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x60 : Reach 38 [5,4,3,2,2,2] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[5,4]) (Route.start 20)
    routeAtom432x54 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[5,4,3,2,2,2]) H0
    routeAtom432x3222 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x61 : Reach 38 [5,4,4,2,2,1] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[5,4]) (Route.start 20)
    routeAtom432x54 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[5,4,4,2,2,1]) H0
    routeAtom432x4221 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x62 : Reach 38 [5,5,2,2,2,2] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[5,2,2]) (Route.start 20)
    routeAtom432x522 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[5,5,2,2,2,2]) H0
    routeAtom432x522 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x63 : Reach 38 [5,5,3,2,2,1] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[5,2,2]) (Route.start 20)
    routeAtom432x522 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[5,5,3,2,2,1]) H0
    routeAtom432x531 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x64 : Reach 38 [5,5,3,3,1,1] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[5,3,1]) (Route.start 20)
    routeAtom432x531 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[5,5,3,3,1,1]) H0
    routeAtom432x531 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x65 : Reach 38 [5,5,4,2,1,1] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[5,4]) (Route.start 20)
    routeAtom432x54 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[5,5,4,2,1,1]) H0
    routeAtom432x5211 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x66 : Reach 38 [6,3,3,3,2,1] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[6,3]) (Route.start 20)
    routeAtom432x63 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[6,3,3,3,2,1]) H0
    routeAtom432x3321 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x67 : Reach 38 [6,4,3,3,1,1] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[6,3]) (Route.start 20)
    routeAtom432x63 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[6,4,3,3,1,1]) H0
    routeAtom432x4311 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x68 : Reach 38 [6,5,2,2,2,1] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[5,2,2]) (Route.start 20)
    routeAtom432x522 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[6,5,2,2,2,1]) H0
    routeAtom432x621 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x69 : Reach 38 [6,5,3,2,1,1] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[6,3]) (Route.start 20)
    routeAtom432x63 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[6,5,3,2,1,1]) H0
    routeAtom432x5211 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x70 : Reach 38 [6,5,4,1,1,1] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[5,4]) (Route.start 20)
    routeAtom432x54 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[6,5,4,1,1,1]) H0
    routeAtom432x6111 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x71 : Reach 38 [6,6,2,2,1,1] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[6,2,1]) (Route.start 20)
    routeAtom432x621 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[6,6,2,2,1,1]) H0
    routeAtom432x621 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x72 : Reach 38 [6,6,3,1,1,1] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[6,3]) (Route.start 20)
    routeAtom432x63 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[6,6,3,1,1,1]) H0
    routeAtom432x6111 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x73 : Reach 38 [7,3,2,2,2,2] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[7,2]) (Route.start 20)
    routeAtom432x72 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[7,3,2,2,2,2]) H0
    routeAtom432x3222 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x74 : Reach 38 [7,3,3,3,1,1] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[3,3,3]) (Route.start 20)
    routeAtom432x333 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[7,3,3,3,1,1]) H0
    routeAtom432x711 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x75 : Reach 38 [7,4,2,2,2,1] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[7,2]) (Route.start 20)
    routeAtom432x72 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[7,4,2,2,2,1]) H0
    routeAtom432x4221 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x76 : Reach 38 [7,5,2,2,1,1] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[7,2]) (Route.start 20)
    routeAtom432x72 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[7,5,2,2,1,1]) H0
    routeAtom432x5211 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x77 : Reach 38 [7,5,3,1,1,1] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[5,3,1]) (Route.start 20)
    routeAtom432x531 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[7,5,3,1,1,1]) H0
    routeAtom432x711 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x78 : Reach 38 [7,6,2,1,1,1] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[7,2]) (Route.start 20)
    routeAtom432x72 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[7,6,2,1,1,1]) H0
    routeAtom432x6111 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x79 : Reach 38 [7,7,1,1,1,1] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[7,1,1]) (Route.start 20)
    routeAtom432x711 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[7,7,1,1,1,1]) H0
    routeAtom432x711 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x80 : Reach 38 [8,5,2,1,1,1] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[8,1]) (Route.start 20)
    routeAtom432x81 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,5,2,1,1,1]) H0
    routeAtom432x5211 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x81 : Reach 38 [8,6,1,1,1,1] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[8,1]) (Route.start 20)
    routeAtom432x81 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,6,1,1,1,1]) H0
    routeAtom432x6111 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem routeMove48x14 : ([7,6,5,4,3,2,1]++[5,3]).Perm [7,6,5,5,4,3,3,2,1] ∨ ShortTurn ([7,6,5,4,3,2,1]++[5,3]) [7,6,5,5,4,3,3,2,1] :=
  Or.inl (by decide +kernel)

theorem routeMove48x15 : ([7,6,5,5,4,3,3,2,1]++[2,1]).Perm [11,9,7,5,4,2,1] ∨ ShortTurn ([7,6,5,5,4,3,3,2,1]++[2,1]) [11,9,7,5,4,2,1] :=
  Or.inr (by decide +kernel)

theorem routeMove48x16 : ([11,9,7,5,4,2,1]++[3,3,2]).Perm [11,9,7,5,4,3,3,2,2,1] ∨ ShortTurn ([11,9,7,5,4,2,1]++[3,3,2]) [11,9,7,5,4,3,3,2,2,1] :=
  Or.inl (by decide +kernel)

theorem routeMove48x17 : ([11,9,7,5,4,3,3,2,2,1]++[1]).Perm [11,9,7,5,4,3,3,2,2,1,1] ∨ ShortTurn ([11,9,7,5,4,3,3,2,2,1]++[1]) [11,9,7,5,4,3,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

theorem route48x82 : Reach 38 [8,4,3,3,1,1] := by
  have H0 := Route.step (v:=[7,6,5,5,4,3,3,2,1]) (y:=[4,3,1]) (Route.start 18)
    routeAtom53x431 routeMove48x14 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,2,1]) (y:=[4,3,3,1]) H0
    routeAtom21x3 routeMove48x15 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1]) (y:=[8,4,3,3,1]) H1
    routeAtom332x8 routeMove48x16 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,4,3,3,1,1]) H2
    routeAtom1x1 routeMove48x17 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove48x18 : ([6,5,4,4,2,1]++[3,3,3]).Perm [9,8,7,4,2,1] ∨ ShortTurn ([6,5,4,4,2,1]++[3,3,3]) [9,8,7,4,2,1] :=
  Or.inr (by decide +kernel)

theorem routeMove48x19 : ([9,8,7,4,2,1]++[5,2,1]).Perm [9,8,7,5,4,2,2,1,1] ∨ ShortTurn ([9,8,7,4,2,1]++[5,2,1]) [9,8,7,5,4,2,2,1,1] :=
  Or.inl (by decide +kernel)

theorem routeMove48x20 : ([9,8,7,5,4,2,2,1,1]++[3,3]).Perm [11,9,7,5,4,3,3,2,1] ∨ ShortTurn ([9,8,7,5,4,2,2,1,1]++[3,3]) [11,9,7,5,4,3,3,2,1] :=
  Or.inr (by decide +kernel)

theorem routeMove48x21 : ([11,9,7,5,4,3,3,2,1]++[2,1]).Perm [11,9,7,5,4,3,3,2,2,1,1] ∨ ShortTurn ([11,9,7,5,4,3,3,2,1]++[2,1]) [11,9,7,5,4,3,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

theorem route48x83 : Reach 38 [9,5,3,3,3,3] := by
  have H0 := Route.step (v:=[9,8,7,4,2,1]) (y:=[9]) (Route.start 12)
    routeAtom333x9 routeMove48x18 (by decide +kernel)
  have H1 := Route.step (v:=[9,8,7,5,4,2,2,1,1]) (y:=[9,5,3]) H0
    routeAtom521x53 routeMove48x19 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,3,3,2,1]) (y:=[9,5,3,3,3]) H1
    routeAtom33x33 routeMove48x20 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,5,3,3,3,3]) H2
    routeAtom21x3 routeMove48x21 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove48x22 : ([9,8,7,4,2,1]++[5,3,1]).Perm [9,8,7,5,4,3,2,1,1] ∨ ShortTurn ([9,8,7,4,2,1]++[5,3,1]) [9,8,7,5,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

theorem routeMove48x23 : ([9,8,7,5,4,3,2,1,1]++[3,2]).Perm [11,9,7,5,4,3,3,2,1] ∨ ShortTurn ([9,8,7,5,4,3,2,1,1]++[3,2]) [11,9,7,5,4,3,3,2,1] :=
  Or.inr (by decide +kernel)

theorem route48x84 : Reach 38 [9,5,4,3,3,2] := by
  have H0 := Route.step (v:=[9,8,7,4,2,1]) (y:=[9]) (Route.start 12)
    routeAtom333x9 routeMove48x18 (by decide +kernel)
  have H1 := Route.step (v:=[9,8,7,5,4,3,2,1,1]) (y:=[9,5,4]) H0
    routeAtom531x54 routeMove48x22 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,3,3,2,1]) (y:=[9,5,4,3,2]) H1
    routeAtom32x32 routeMove48x23 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,5,4,3,3,2]) H2
    routeAtom21x3 routeMove48x21 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x85 : Reach 38 [9,5,4,4,3,1] := by
  have H0 := Route.step (v:=[9,8,7,4,2,1]) (y:=[9]) (Route.start 12)
    routeAtom333x9 routeMove48x18 (by decide +kernel)
  have H1 := Route.step (v:=[9,8,7,5,4,3,2,1,1]) (y:=[9,5,4]) H0
    routeAtom531x54 routeMove48x22 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,3,3,2,1]) (y:=[9,5,4,4,1]) H1
    routeAtom32x41 routeMove48x23 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,5,4,4,3,1]) H2
    routeAtom21x3 routeMove48x21 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x86 : Reach 38 [9,6,3,3,3,2] := by
  have H0 := Route.step (v:=[9,8,7,4,2,1]) (y:=[9]) (Route.start 12)
    routeAtom333x9 routeMove48x18 (by decide +kernel)
  have H1 := Route.step (v:=[9,8,7,5,4,3,2,1,1]) (y:=[9,6,3]) H0
    routeAtom531x63 routeMove48x22 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,3,3,2,1]) (y:=[9,6,3,3,2]) H1
    routeAtom32x32 routeMove48x23 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,6,3,3,3,2]) H2
    routeAtom21x3 routeMove48x21 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove48x24 : ([9,8,7,4,2,1]++[5,3]).Perm [9,8,7,5,4,3,2,1] ∨ ShortTurn ([9,8,7,4,2,1]++[5,3]) [9,8,7,5,4,3,2,1] :=
  Or.inl (by decide +kernel)

theorem routeMove48x25 : ([9,8,7,5,4,3,2,1]++[3,2,1]).Perm [11,9,7,5,4,3,3,2,1] ∨ ShortTurn ([9,8,7,5,4,3,2,1]++[3,2,1]) [11,9,7,5,4,3,3,2,1] :=
  Or.inr (by decide +kernel)

theorem route48x87 : Reach 38 [9,6,4,3,2,2] := by
  have H0 := Route.step (v:=[9,8,7,4,2,1]) (y:=[9]) (Route.start 12)
    routeAtom333x9 routeMove48x18 (by decide +kernel)
  have H1 := Route.step (v:=[9,8,7,5,4,3,2,1]) (y:=[9,4,2,2]) H0
    routeAtom53x422 routeMove48x24 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,3,3,2,1]) (y:=[9,6,4,2,2]) H1
    routeAtom321x6 routeMove48x25 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,6,4,3,2,2]) H2
    routeAtom21x3 routeMove48x21 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x88 : Reach 38 [9,6,4,3,3,1] := by
  have H0 := Route.step (v:=[9,8,7,4,2,1]) (y:=[9]) (Route.start 12)
    routeAtom333x9 routeMove48x18 (by decide +kernel)
  have H1 := Route.step (v:=[9,8,7,5,4,3,2,1,1]) (y:=[9,6,3]) H0
    routeAtom531x63 routeMove48x22 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,3,3,2,1]) (y:=[9,6,4,3,1]) H1
    routeAtom32x41 routeMove48x23 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,6,4,3,3,1]) H2
    routeAtom21x3 routeMove48x21 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove48x26 : ([5,4,3,2,1]++[4,4,1]).Perm [5,4,4,4,3,2,1,1] ∨ ShortTurn ([5,4,3,2,1]++[4,4,1]) [5,4,4,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

theorem routeMove48x27 : ([5,4,4,4,3,2,1,1]++[3,3,2]).Perm [11,9,7,4,1] ∨ ShortTurn ([5,4,4,4,3,2,1,1]++[3,3,2]) [11,9,7,4,1] :=
  Or.inr (by decide +kernel)

theorem routeMove48x28 : ([11,9,7,4,1]++[5,2,1]).Perm [11,9,7,5,4,2,1,1] ∨ ShortTurn ([11,9,7,4,1]++[5,2,1]) [11,9,7,5,4,2,1,1] :=
  Or.inl (by decide +kernel)

theorem routeMove48x29 : ([11,9,7,5,4,2,1,1]++[3,3,2]).Perm [11,9,7,5,4,3,3,2,2,1,1] ∨ ShortTurn ([11,9,7,5,4,2,1,1]++[3,3,2]) [11,9,7,5,4,3,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

theorem route48x89 : Reach 38 [8,8,5,4,4,4] := by
  have H0 := Route.step (v:=[5,4,4,4,3,2,1,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove48x26 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1]) (y:=[8,5,4]) H0
    routeAtom332x8 routeMove48x27 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,2,1,1]) (y:=[8,5,4,4,4]) H1
    routeAtom521x44 routeMove48x28 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,8,5,4,4,4]) H2
    routeAtom332x8 routeMove48x29 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x90 : Reach 38 [8,8,5,5,4,3] := by
  have H0 := Route.step (v:=[5,4,4,4,3,2,1,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove48x26 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1]) (y:=[8,5,4]) H0
    routeAtom332x8 routeMove48x27 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,2,1,1]) (y:=[8,5,5,4,3]) H1
    routeAtom521x53 routeMove48x28 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,8,5,5,4,3]) H2
    routeAtom332x8 routeMove48x29 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x91 : Reach 38 [8,8,6,4,4,3] := by
  have H0 := Route.step (v:=[5,4,4,4,3,2,1,1]) (y:=[6,3]) (Route.start 5)
    routeAtom441x63 routeMove48x26 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1]) (y:=[8,6,3]) H0
    routeAtom332x8 routeMove48x27 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,2,1,1]) (y:=[8,6,4,4,3]) H1
    routeAtom521x44 routeMove48x28 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,8,6,4,4,3]) H2
    routeAtom332x8 routeMove48x29 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x92 : Reach 38 [8,8,6,5,3,3] := by
  have H0 := Route.step (v:=[5,4,4,4,3,2,1,1]) (y:=[6,3]) (Route.start 5)
    routeAtom441x63 routeMove48x26 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1]) (y:=[8,6,3]) H0
    routeAtom332x8 routeMove48x27 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,2,1,1]) (y:=[8,6,5,3,3]) H1
    routeAtom521x53 routeMove48x28 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,8,6,5,3,3]) H2
    routeAtom332x8 routeMove48x29 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove48x30 : ([5,4,3,2,1]++[3,3,2]).Perm [8,7,5,2,1] ∨ ShortTurn ([5,4,3,2,1]++[3,3,2]) [8,7,5,2,1] :=
  Or.inr (by decide +kernel)

theorem routeMove48x31 : ([8,7,5,2,1]++[4,4,1]).Perm [8,6,5,5,3,2,2,1] ∨ ShortTurn ([8,7,5,2,1]++[4,4,1]) [8,6,5,5,3,2,2,1] :=
  Or.inr (by decide +kernel)

theorem routeMove48x32 : ([8,6,5,5,3,2,2,1]++[4,3,1]).Perm [11,9,7,5,4,2,1,1] ∨ ShortTurn ([8,6,5,5,3,2,2,1]++[4,3,1]) [11,9,7,5,4,2,1,1] :=
  Or.inr (by decide +kernel)

theorem route48x93 : Reach 38 [8,8,6,5,4,2] := by
  have H0 := Route.step (v:=[8,7,5,2,1]) (y:=[8]) (Route.start 5)
    routeAtom332x8 routeMove48x30 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,5,3,2,2,1]) (y:=[8,5,4]) H0
    routeAtom441x54 routeMove48x31 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,2,1,1]) (y:=[8,6,5,4,2]) H1
    routeAtom431x62 routeMove48x32 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,8,6,5,4,2]) H2
    routeAtom332x8 routeMove48x29 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x94 : Reach 38 [8,8,6,6,3,2] := by
  have H0 := Route.step (v:=[8,7,5,2,1]) (y:=[8]) (Route.start 5)
    routeAtom332x8 routeMove48x30 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,5,3,2,2,1]) (y:=[8,6,3]) H0
    routeAtom441x63 routeMove48x31 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,2,1,1]) (y:=[8,6,6,3,2]) H1
    routeAtom431x62 routeMove48x32 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,8,6,6,3,2]) H2
    routeAtom332x8 routeMove48x29 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove48x33 : ([5,4,3,2,1]++[3,3,3]).Perm [8,7,6,2,1] ∨ ShortTurn ([5,4,3,2,1]++[3,3,3]) [8,7,6,2,1] :=
  Or.inr (by decide +kernel)

theorem routeMove48x34 : ([8,7,6,2,1]++[4,3,1]).Perm [8,6,5,4,3,3,2,1] ∨ ShortTurn ([8,7,6,2,1]++[4,3,1]) [8,6,5,4,3,3,2,1] :=
  Or.inr (by decide +kernel)

theorem routeMove48x35 : ([8,6,5,4,3,3,2,1]++[5,2,1]).Perm [11,9,7,5,4,2,1,1] ∨ ShortTurn ([8,6,5,4,3,3,2,1]++[5,2,1]) [11,9,7,5,4,2,1,1] :=
  Or.inr (by decide +kernel)

theorem route48x95 : Reach 38 [9,8,4,4,4,4] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove48x33 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,3,3,2,1]) (y:=[9,4,4]) H0
    routeAtom431x44 routeMove48x34 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,2,1,1]) (y:=[9,4,4,4,4]) H1
    routeAtom521x44 routeMove48x35 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,8,4,4,4,4]) H2
    routeAtom332x8 routeMove48x29 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove48x36 : ([8,7,6,2,1]++[4,4,1]).Perm [8,7,6,4,4,2,1,1] ∨ ShortTurn ([8,7,6,2,1]++[4,4,1]) [8,7,6,4,4,2,1,1] :=
  Or.inl (by decide +kernel)

theorem routeMove48x37 : ([8,7,6,4,4,2,1,1]++[3,3,2]).Perm [11,9,7,5,3,3,2,1] ∨ ShortTurn ([8,7,6,4,4,2,1,1]++[3,3,2]) [11,9,7,5,3,3,2,1] :=
  Or.inr (by decide +kernel)

theorem routeMove48x38 : ([11,9,7,5,3,3,2,1]++[4,2,1]).Perm [11,9,7,5,4,3,3,2,2,1,1] ∨ ShortTurn ([11,9,7,5,3,3,2,1]++[4,2,1]) [11,9,7,5,4,3,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

theorem route48x96 : Reach 38 [9,8,5,4,4,3] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove48x33 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,4,4,2,1,1]) (y:=[9,5,4]) H0
    routeAtom441x54 routeMove48x36 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,3,3,2,1]) (y:=[9,8,5,4]) H1
    routeAtom332x8 routeMove48x37 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,8,5,4,4,3]) H2
    routeAtom421x43 routeMove48x38 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x97 : Reach 38 [9,8,5,5,3,3] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove48x33 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,3,3,2,1]) (y:=[9,5,3]) H0
    routeAtom431x53 routeMove48x34 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,2,1,1]) (y:=[9,5,5,3,3]) H1
    routeAtom521x53 routeMove48x35 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,8,5,5,3,3]) H2
    routeAtom332x8 routeMove48x29 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x98 : Reach 38 [9,8,5,5,4,2] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove48x33 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,4,4,2,1,1]) (y:=[9,5,4]) H0
    routeAtom441x54 routeMove48x36 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,3,3,2,1]) (y:=[9,8,5,4]) H1
    routeAtom332x8 routeMove48x37 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,8,5,5,4,2]) H2
    routeAtom421x52 routeMove48x38 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x99 : Reach 38 [9,8,6,4,3,3] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove48x33 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,4,4,2,1,1]) (y:=[9,6,3]) H0
    routeAtom441x63 routeMove48x36 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,3,3,2,1]) (y:=[9,8,6,3]) H1
    routeAtom332x8 routeMove48x37 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,8,6,4,3,3]) H2
    routeAtom421x43 routeMove48x38 (by decide +kernel)
  exact Route.reach H3 (by decide)

def routeTable48Part0 : List (List ℕ) := [
  [3,3,2,2],
  [4,3,2,1],
  [4,4,1,1],
  [4,4,3,3],
  [4,4,4,3],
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
  [3,2,2,2,1],
  [3,3,2,1,1],
  [4,2,2,1,1],
  [4,3,1,1,1],
  [3,3,3,3,2],
  [4,3,3,3,1],
  [3,3,3,3,3],
  [4,3,3,3,2],
  [4,4,3,2,2],
  [4,4,4,2,1],
  [5,4,3,3,3],
  [5,4,4,3,2],
  [5,4,4,4,1],
  [5,5,4,2,2],
  [5,5,4,3,1],
  [6,3,3,3,3],
  [6,4,3,3,2],
  [6,4,4,3,1],
  [6,5,3,2,2],
  [6,5,3,3,1],
  [6,5,4,2,1],
  [6,6,3,2,1],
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
  [8,5,2,2,1],
  [8,5,3,1,1],
  [8,6,2,1,1],
  [8,7,1,1,1],
  [1,1,1,1,1,1],
  [2,2,2,2,1,1],
  [3,2,2,1,1,1],
  [3,3,1,1,1,1],
  [4,2,1,1,1,1],
  [3,3,3,3,1,1],
  [4,3,2,2,2,2],
  [4,4,2,2,2,1],
  [5,3,3,3,3,1],
  [5,4,3,2,2,2],
  [5,4,4,2,2,1],
  [5,5,2,2,2,2],
  [5,5,3,2,2,1],
  [5,5,3,3,1,1],
  [5,5,4,2,1,1],
  [6,3,3,3,2,1],
  [6,4,3,3,1,1],
  [6,5,2,2,2,1],
  [6,5,3,2,1,1],
  [6,5,4,1,1,1],
  [6,6,2,2,1,1],
  [6,6,3,1,1,1],
  [7,3,2,2,2,2],
  [7,3,3,3,1,1],
  [7,4,2,2,2,1],
  [7,5,2,2,1,1],
  [7,5,3,1,1,1],
  [7,6,2,1,1,1],
  [7,7,1,1,1,1],
  [8,5,2,1,1,1],
  [8,6,1,1,1,1],
  [8,4,3,3,1,1],
  [9,5,3,3,3,3],
  [9,5,4,3,3,2],
  [9,5,4,4,3,1],
  [9,6,3,3,3,2],
  [9,6,4,3,2,2],
  [9,6,4,3,3,1],
  [8,8,5,4,4,4],
  [8,8,5,5,4,3],
  [8,8,6,4,4,3],
  [8,8,6,5,3,3],
  [8,8,6,5,4,2],
  [8,8,6,6,3,2],
  [9,8,4,4,4,4],
  [9,8,5,4,4,3],
  [9,8,5,5,3,3],
  [9,8,5,5,4,2],
  [9,8,6,4,3,3]]

theorem routeTable48Part0_valid : ∀ w ∈ routeTable48Part0, Reach 38 w := by
  simp only [routeTable48Part0,List.forall_mem_cons]
  exact ⟨route48x0,
    route48x1,
    route48x2,
    route48x3,
    route48x4,
    route48x5,
    route48x6,
    route48x7,
    route48x8,
    route48x9,
    route48x10,
    route48x11,
    route48x12,
    route48x13,
    route48x14,
    route48x15,
    route48x16,
    route48x17,
    route48x18,
    route48x19,
    route48x20,
    route48x21,
    route48x22,
    route48x23,
    route48x24,
    route48x25,
    route48x26,
    route48x27,
    route48x28,
    route48x29,
    route48x30,
    route48x31,
    route48x32,
    route48x33,
    route48x34,
    route48x35,
    route48x36,
    route48x37,
    route48x38,
    route48x39,
    route48x40,
    route48x41,
    route48x42,
    route48x43,
    route48x44,
    route48x45,
    route48x46,
    route48x47,
    route48x48,
    route48x49,
    route48x50,
    route48x51,
    route48x52,
    route48x53,
    route48x54,
    route48x55,
    route48x56,
    route48x57,
    route48x58,
    route48x59,
    route48x60,
    route48x61,
    route48x62,
    route48x63,
    route48x64,
    route48x65,
    route48x66,
    route48x67,
    route48x68,
    route48x69,
    route48x70,
    route48x71,
    route48x72,
    route48x73,
    route48x74,
    route48x75,
    route48x76,
    route48x77,
    route48x78,
    route48x79,
    route48x80,
    route48x81,
    route48x82,
    route48x83,
    route48x84,
    route48x85,
    route48x86,
    route48x87,
    route48x88,
    route48x89,
    route48x90,
    route48x91,
    route48x92,
    route48x93,
    route48x94,
    route48x95,
    route48x96,
    route48x97,
    route48x98,
    route48x99,by simp⟩

#print axioms routeTable48Part0_valid
end
end KiwiLean.S0047.FiniteCore
