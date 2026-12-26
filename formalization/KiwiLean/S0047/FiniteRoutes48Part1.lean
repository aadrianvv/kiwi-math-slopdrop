import KiwiLean.S0047.FiniteRouteSupplement
import KiwiLean.S0047.FiniteRoutes48Part0

namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem route48x100 : Reach 38 [9,8,6,4,4,2] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove48x33 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,3,3,2,1]) (y:=[9,6,2]) H0
    routeAtom431x62 routeMove48x34 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,2,1,1]) (y:=[9,6,4,4,2]) H1
    routeAtom521x44 routeMove48x35 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,8,6,4,4,2]) H2
    routeAtom332x8 routeMove48x29 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x101 : Reach 38 [9,8,6,5,3,2] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove48x33 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,4,4,2,1,1]) (y:=[9,6,3]) H0
    routeAtom441x63 routeMove48x36 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,3,3,2,1]) (y:=[9,8,6,3]) H1
    routeAtom332x8 routeMove48x37 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,8,6,5,3,2]) H2
    routeAtom421x52 routeMove48x38 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove48x39 : ([8,7,6,2,1]++[3,3,3]).Perm [8,7,6,3,3,3,2,1] ∨ ShortTurn ([8,7,6,2,1]++[3,3,3]) [8,7,6,3,3,3,2,1] :=
  Or.inl (by decide +kernel)

theorem routeMove48x40 : ([8,7,6,3,3,3,2,1]++[4,2,1]).Perm [11,9,7,4,3,3,2,1] ∨ ShortTurn ([8,7,6,3,3,3,2,1]++[4,2,1]) [11,9,7,4,3,3,2,1] :=
  Or.inr (by decide +kernel)

theorem routeMove48x41 : ([11,9,7,4,3,3,2,1]++[5,2,1]).Perm [11,9,7,5,4,3,3,2,2,1,1] ∨ ShortTurn ([11,9,7,4,3,3,2,1]++[5,2,1]) [11,9,7,5,4,3,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

theorem route48x102 : Reach 38 [9,9,5,4,3,3] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove48x33 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove48x39 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,3,3,2,1]) (y:=[9,9,4,3]) H1
    routeAtom421x43 routeMove48x40 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,9,5,4,3,3]) H2
    routeAtom521x53 routeMove48x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x103 : Reach 38 [9,9,5,4,4,2] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove48x33 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove48x39 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,3,3,2,1]) (y:=[9,9,5,2]) H1
    routeAtom421x52 routeMove48x40 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,9,5,4,4,2]) H2
    routeAtom521x44 routeMove48x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x104 : Reach 38 [9,9,5,5,3,2] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove48x33 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove48x39 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,3,3,2,1]) (y:=[9,9,5,2]) H1
    routeAtom421x52 routeMove48x40 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,9,5,5,3,2]) H2
    routeAtom521x53 routeMove48x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x105 : Reach 38 [9,9,6,4,4,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove48x33 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove48x39 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,3,3,2,1]) (y:=[9,9,6,1]) H1
    routeAtom421x61 routeMove48x40 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,9,6,4,4,1]) H2
    routeAtom521x44 routeMove48x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x106 : Reach 38 [9,9,6,5,3,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove48x33 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove48x39 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,3,3,2,1]) (y:=[9,9,6,1]) H1
    routeAtom421x61 routeMove48x40 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,9,6,5,3,1]) H2
    routeAtom521x53 routeMove48x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x107 : Reach 38 [2,2,2,1,1,1,1] := by
  have H0 := Route.step (v:=[11,9,7,5,4,3,2,1,1]) (y:=[2,2,1]) (Route.start 28)
    routeAtom32x221 routeMove48x0 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[2,2,2,1,1,1,1]) H0
    routeAtom32x2111 routeMove48x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x108 : Reach 38 [3,2,1,1,1,1,1] := by
  have H0 := Route.step (v:=[11,9,7,5,4,3,2,1,1]) (y:=[3,2]) (Route.start 28)
    routeAtom32x32 routeMove48x0 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[3,2,1,1,1,1,1]) H0
    routeAtom32x11111 routeMove48x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x109 : Reach 38 [3,2,2,2,2,2,2] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,2,1,1]) (y:=[2,2,2,2]) (Route.start 23)
    routeAtom44x2222 routeMove48x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[3,2,2,2,2,2,2]) H0
    routeAtom43x322 routeMove48x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x110 : Reach 38 [4,2,2,2,2,2,1] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,2,1,1]) (y:=[4,2,2]) (Route.start 23)
    routeAtom44x422 routeMove48x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[4,2,2,2,2,2,1]) H0
    routeAtom43x2221 routeMove48x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x111 : Reach 38 [5,3,2,2,2,2,2] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[5,2,2]) (Route.start 20)
    routeAtom432x522 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[5,3,2,2,2,2,2]) H0
    routeAtom432x3222 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x112 : Reach 38 [5,4,2,2,2,2,1] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[5,4]) (Route.start 20)
    routeAtom432x54 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[5,4,2,2,2,2,1]) H0
    routeAtom432x22221 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x113 : Reach 38 [5,5,2,2,2,1,1] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[5,2,2]) (Route.start 20)
    routeAtom432x522 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[5,5,2,2,2,1,1]) H0
    routeAtom432x5211 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x114 : Reach 38 [5,5,3,2,1,1,1] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[5,3,1]) (Route.start 20)
    routeAtom432x531 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[5,5,3,2,1,1,1]) H0
    routeAtom432x5211 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x115 : Reach 38 [5,5,4,1,1,1,1] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[5,4]) (Route.start 20)
    routeAtom432x54 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[5,5,4,1,1,1,1]) H0
    routeAtom432x51111 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x116 : Reach 38 [6,3,3,3,1,1,1] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[6,3]) (Route.start 20)
    routeAtom432x63 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[6,3,3,3,1,1,1]) H0
    routeAtom432x33111 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x117 : Reach 38 [6,5,2,2,1,1,1] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[5,2,2]) (Route.start 20)
    routeAtom432x522 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[6,5,2,2,1,1,1]) H0
    routeAtom432x6111 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x118 : Reach 38 [6,5,3,1,1,1,1] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[6,3]) (Route.start 20)
    routeAtom432x63 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[6,5,3,1,1,1,1]) H0
    routeAtom432x51111 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x119 : Reach 38 [6,6,2,1,1,1,1] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[6,2,1]) (Route.start 20)
    routeAtom432x621 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[6,6,2,1,1,1,1]) H0
    routeAtom432x6111 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x120 : Reach 38 [7,2,2,2,2,2,1] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[7,2]) (Route.start 20)
    routeAtom432x72 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[7,2,2,2,2,2,1]) H0
    routeAtom432x22221 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x121 : Reach 38 [7,5,2,1,1,1,1] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[7,2]) (Route.start 20)
    routeAtom432x72 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[7,5,2,1,1,1,1]) H0
    routeAtom432x51111 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x122 : Reach 38 [7,6,1,1,1,1,1] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[7,1,1]) (Route.start 20)
    routeAtom432x711 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[7,6,1,1,1,1,1]) H0
    routeAtom432x6111 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x123 : Reach 38 [8,5,1,1,1,1,1] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[8,1]) (Route.start 20)
    routeAtom432x81 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,5,1,1,1,1,1]) H0
    routeAtom432x51111 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem routeMove48x42 : ([6,5,4,4,2,1]++[5,3]).Perm [6,5,5,4,4,3,2,1] ∨ ShortTurn ([6,5,4,4,2,1]++[5,3]) [6,5,5,4,4,3,2,1] :=
  Or.inl (by decide +kernel)

theorem routeMove48x43 : ([6,5,5,4,4,3,2,1]++[3,2,1]).Perm [11,9,7,5,3,1] ∨ ShortTurn ([6,5,5,4,4,3,2,1]++[3,2,1]) [11,9,7,5,3,1] :=
  Or.inr (by decide +kernel)

theorem routeMove48x44 : ([11,9,7,5,3,1]++[4,3,1]).Perm [11,9,7,5,4,3,3,1,1] ∨ ShortTurn ([11,9,7,5,3,1]++[4,3,1]) [11,9,7,5,4,3,3,1,1] :=
  Or.inl (by decide +kernel)

theorem routeMove48x45 : ([11,9,7,5,4,3,3,1,1]++[2,2]).Perm [11,9,7,5,4,3,3,2,2,1,1] ∨ ShortTurn ([11,9,7,5,4,3,3,1,1]++[2,2]) [11,9,7,5,4,3,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

theorem route48x124 : Reach 38 [6,4,4,4,4,2,2] := by
  have H0 := Route.step (v:=[6,5,5,4,4,3,2,1]) (y:=[4,2,2]) (Route.start 12)
    routeAtom53x422 routeMove48x42 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,3,1]) (y:=[6,4,2,2]) H0
    routeAtom321x6 routeMove48x43 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,3,3,1,1]) (y:=[6,4,4,4,2,2]) H1
    routeAtom431x44 routeMove48x44 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[6,4,4,4,4,2,2]) H2
    routeAtom22x4 routeMove48x45 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x125 : Reach 38 [6,6,4,4,2,2,2] := by
  have H0 := Route.step (v:=[6,5,5,4,4,3,2,1]) (y:=[4,2,2]) (Route.start 12)
    routeAtom53x422 routeMove48x42 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,3,1]) (y:=[6,4,2,2]) H0
    routeAtom321x6 routeMove48x43 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,3,3,1,1]) (y:=[6,6,4,2,2,2]) H1
    routeAtom431x62 routeMove48x44 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[6,6,4,4,2,2,2]) H2
    routeAtom22x4 routeMove48x45 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove48x46 : ([6,5,4,4,2,1]++[3,3,2]).Perm [9,8,6,4,2,1] ∨ ShortTurn ([6,5,4,4,2,1]++[3,3,2]) [9,8,6,4,2,1] :=
  Or.inr (by decide +kernel)

theorem routeMove48x47 : ([9,8,6,4,2,1]++[5,3]).Perm [9,8,6,5,4,3,2,1] ∨ ShortTurn ([9,8,6,4,2,1]++[5,3]) [9,8,6,5,4,3,2,1] :=
  Or.inl (by decide +kernel)

theorem routeMove48x48 : ([9,8,6,5,4,3,2,1]++[3,2,1]).Perm [11,9,7,5,4,3,2,2,1] ∨ ShortTurn ([9,8,6,5,4,3,2,1]++[3,2,1]) [11,9,7,5,4,3,2,2,1] :=
  Or.inr (by decide +kernel)

theorem routeMove48x49 : ([11,9,7,5,4,3,2,2,1]++[3,1]).Perm [11,9,7,5,4,3,3,2,2,1,1] ∨ ShortTurn ([11,9,7,5,4,3,2,2,1]++[3,1]) [11,9,7,5,4,3,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

theorem route48x126 : Reach 38 [8,6,4,2,2,2,2] := by
  have H0 := Route.step (v:=[9,8,6,4,2,1]) (y:=[8]) (Route.start 12)
    routeAtom332x8 routeMove48x46 (by decide +kernel)
  have H1 := Route.step (v:=[9,8,6,5,4,3,2,1]) (y:=[8,4,2,2]) H0
    routeAtom53x422 routeMove48x47 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,3,2,2,1]) (y:=[8,6,4,2,2]) H1
    routeAtom321x6 routeMove48x48 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,6,4,2,2,2,2]) H2
    routeAtom31x22 routeMove48x49 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x127 : Reach 38 [9,5,3,3,3,2,1] := by
  have H0 := Route.step (v:=[9,8,7,4,2,1]) (y:=[9]) (Route.start 12)
    routeAtom333x9 routeMove48x18 (by decide +kernel)
  have H1 := Route.step (v:=[9,8,7,5,4,2,2,1,1]) (y:=[9,5,3]) H0
    routeAtom521x53 routeMove48x19 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,3,3,2,1]) (y:=[9,5,3,3,3]) H1
    routeAtom33x33 routeMove48x20 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,5,3,3,3,2,1]) H2
    routeAtom21x21 routeMove48x21 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x128 : Reach 38 [9,5,4,3,3,1,1] := by
  have H0 := Route.step (v:=[9,8,7,4,2,1]) (y:=[9]) (Route.start 12)
    routeAtom333x9 routeMove48x18 (by decide +kernel)
  have H1 := Route.step (v:=[9,8,7,5,4,3,2,1,1]) (y:=[9,5,4]) H0
    routeAtom531x54 routeMove48x22 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,3,3,2,1]) (y:=[9,5,4,3,1,1]) H1
    routeAtom32x311 routeMove48x23 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,5,4,3,3,1,1]) H2
    routeAtom21x3 routeMove48x21 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x129 : Reach 38 [9,6,3,2,2,2,2] := by
  have H0 := Route.step (v:=[9,8,7,4,2,1]) (y:=[9]) (Route.start 12)
    routeAtom333x9 routeMove48x18 (by decide +kernel)
  have H1 := Route.step (v:=[9,8,7,5,4,3,2,1]) (y:=[9,2,2,2,2]) H0
    routeAtom53x2222 routeMove48x24 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,3,3,2,1]) (y:=[9,6,2,2,2,2]) H1
    routeAtom321x6 routeMove48x25 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,6,3,2,2,2,2]) H2
    routeAtom21x3 routeMove48x21 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x130 : Reach 38 [9,6,3,3,3,1,1] := by
  have H0 := Route.step (v:=[9,8,7,4,2,1]) (y:=[9]) (Route.start 12)
    routeAtom333x9 routeMove48x18 (by decide +kernel)
  have H1 := Route.step (v:=[9,8,7,5,4,3,2,1,1]) (y:=[9,6,3]) H0
    routeAtom531x63 routeMove48x22 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,3,3,2,1]) (y:=[9,6,3,3,1,1]) H1
    routeAtom32x311 routeMove48x23 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,6,3,3,3,1,1]) H2
    routeAtom21x3 routeMove48x21 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x131 : Reach 38 [9,6,4,2,2,2,1] := by
  have H0 := Route.step (v:=[9,8,7,4,2,1]) (y:=[9]) (Route.start 12)
    routeAtom333x9 routeMove48x18 (by decide +kernel)
  have H1 := Route.step (v:=[9,8,7,5,4,3,2,1]) (y:=[9,4,2,2]) H0
    routeAtom53x422 routeMove48x24 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,3,3,2,1]) (y:=[9,6,4,2,2]) H1
    routeAtom321x6 routeMove48x25 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,6,4,2,2,2,1]) H2
    routeAtom21x21 routeMove48x21 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove48x50 : ([9,8,7,4,2,1]++[3,3,2]).Perm [9,8,7,4,3,3,2,2,1] ∨ ShortTurn ([9,8,7,4,2,1]++[3,3,2]) [9,8,7,4,3,3,2,2,1] :=
  Or.inl (by decide +kernel)

theorem routeMove48x51 : ([9,8,7,4,3,3,2,2,1]++[5,1]).Perm [11,9,7,5,4,3,3,2,1] ∨ ShortTurn ([9,8,7,4,3,3,2,2,1]++[5,1]) [11,9,7,5,4,3,3,2,1] :=
  Or.inr (by decide +kernel)

theorem route48x132 : Reach 38 [9,8,3,2,2,1,1] := by
  have H0 := Route.step (v:=[9,8,7,4,2,1]) (y:=[9]) (Route.start 12)
    routeAtom333x9 routeMove48x18 (by decide +kernel)
  have H1 := Route.step (v:=[9,8,7,4,3,3,2,2,1]) (y:=[9,8]) H0
    routeAtom332x8 routeMove48x50 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,3,3,2,1]) (y:=[9,8,2,2,1,1]) H1
    routeAtom51x2211 routeMove48x51 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,8,3,2,2,1,1]) H2
    routeAtom21x3 routeMove48x21 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x133 : Reach 38 [9,8,3,3,1,1,1] := by
  have H0 := Route.step (v:=[9,8,7,4,2,1]) (y:=[9]) (Route.start 12)
    routeAtom333x9 routeMove48x18 (by decide +kernel)
  have H1 := Route.step (v:=[9,8,7,4,3,3,2,2,1]) (y:=[9,8]) H0
    routeAtom332x8 routeMove48x50 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,3,3,2,1]) (y:=[9,8,3,1,1,1]) H1
    routeAtom51x3111 routeMove48x51 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,8,3,3,1,1,1]) H2
    routeAtom21x3 routeMove48x21 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove48x52 : ([6,5,3,2,2,1]++[5,3,1]).Perm [6,5,5,3,3,2,2,1,1] ∨ ShortTurn ([6,5,3,2,2,1]++[5,3,1]) [6,5,5,3,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

theorem routeMove48x53 : ([6,5,5,3,3,2,2,1,1]++[4,4]).Perm [11,9,7,5,3,1] ∨ ShortTurn ([6,5,5,3,3,2,2,1,1]++[4,4]) [11,9,7,5,3,1] :=
  Or.inr (by decide +kernel)

theorem route48x134 : Reach 38 [5,4,4,4,4,4,4] := by
  have H0 := Route.step (v:=[6,5,5,3,3,2,2,1,1]) (y:=[5,4]) (Route.start 9)
    routeAtom531x54 routeMove48x52 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,3,1]) (y:=[5,4,4,4]) H0
    routeAtom44x44 routeMove48x53 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,3,3,1,1]) (y:=[5,4,4,4,4,4]) H1
    routeAtom431x44 routeMove48x44 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[5,4,4,4,4,4,4]) H2
    routeAtom22x4 routeMove48x45 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x135 : Reach 38 [6,5,4,4,4,4,2] := by
  have H0 := Route.step (v:=[6,5,5,3,3,2,2,1,1]) (y:=[5,4]) (Route.start 9)
    routeAtom531x54 routeMove48x52 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,3,1]) (y:=[5,4,4,4]) H0
    routeAtom44x44 routeMove48x53 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,3,3,1,1]) (y:=[6,5,4,4,4,2]) H1
    routeAtom431x62 routeMove48x44 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[6,5,4,4,4,4,2]) H2
    routeAtom22x4 routeMove48x45 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove48x54 : ([6,5,3,2,2,1]++[4,4]).Perm [8,7,5,4,2,1] ∨ ShortTurn ([6,5,3,2,2,1]++[4,4]) [8,7,5,4,2,1] :=
  Or.inr (by decide +kernel)

theorem routeMove48x55 : ([8,7,5,4,2,1]++[3,3,2]).Perm [9,8,6,4,3,2,2,1] ∨ ShortTurn ([8,7,5,4,2,1]++[3,3,2]) [9,8,6,4,3,2,2,1] :=
  Or.inr (by decide +kernel)

theorem routeMove48x56 : ([9,8,6,4,3,2,2,1]++[5,3,1]).Perm [11,9,7,5,4,3,2,2,1] ∨ ShortTurn ([9,8,6,4,3,2,2,1]++[5,3,1]) [11,9,7,5,4,3,2,2,1] :=
  Or.inr (by decide +kernel)

theorem route48x136 : Reach 38 [8,5,4,4,4,2,2] := by
  have H0 := Route.step (v:=[8,7,5,4,2,1]) (y:=[4,4]) (Route.start 9)
    routeAtom44x44 routeMove48x54 (by decide +kernel)
  have H1 := Route.step (v:=[9,8,6,4,3,2,2,1]) (y:=[8,4,4]) H0
    routeAtom332x8 routeMove48x55 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,3,2,2,1]) (y:=[8,5,4,4,4]) H1
    routeAtom531x54 routeMove48x56 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,5,4,4,4,2,2]) H2
    routeAtom31x22 routeMove48x49 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove48x57 : ([6,4,3,2,1,1]++[3,3,3]).Perm [9,7,6,2,1,1] ∨ ShortTurn ([6,4,3,2,1,1]++[3,3,3]) [9,7,6,2,1,1] :=
  Or.inr (by decide +kernel)

theorem routeMove48x58 : ([9,7,6,2,1,1]++[3,3,3]).Perm [9,7,6,3,3,3,2,1,1] ∨ ShortTurn ([9,7,6,2,1,1]++[3,3,3]) [9,7,6,3,3,3,2,1,1] :=
  Or.inl (by decide +kernel)

theorem routeMove48x59 : ([9,7,6,3,3,3,2,1,1]++[4,2]).Perm [11,9,7,4,3,3,2,1,1] ∨ ShortTurn ([9,7,6,3,3,3,2,1,1]++[4,2]) [11,9,7,4,3,3,2,1,1] :=
  Or.inr (by decide +kernel)

theorem routeMove48x60 : ([11,9,7,4,3,3,2,1,1]++[5,2]).Perm [11,9,7,5,4,3,3,2,2,1,1] ∨ ShortTurn ([11,9,7,4,3,3,2,1,1]++[5,2]) [11,9,7,5,4,3,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

theorem route48x137 : Reach 38 [9,9,3,3,3,3,1] := by
  have H0 := Route.step (v:=[9,7,6,2,1,1]) (y:=[9]) (Route.start 7)
    routeAtom333x9 routeMove48x57 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,3,3,3,2,1,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove48x58 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,3,3,2,1,1]) (y:=[9,9,3,3]) H1
    routeAtom42x33 routeMove48x59 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,9,3,3,3,3,1]) H2
    routeAtom52x331 routeMove48x60 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove48x61 : ([6,4,2,2,1,1]++[3,3,2]).Perm [9,7,4,2,1,1] ∨ ShortTurn ([6,4,2,2,1,1]++[3,3,2]) [9,7,4,2,1,1] :=
  Or.inr (by decide +kernel)

theorem routeMove48x62 : ([9,7,4,2,1,1]++[5,4]).Perm [9,7,5,4,4,2,1,1] ∨ ShortTurn ([9,7,4,2,1,1]++[5,4]) [9,7,5,4,4,2,1,1] :=
  Or.inl (by decide +kernel)

theorem routeMove48x63 : ([9,7,5,4,4,2,1,1]++[3,3,2]).Perm [11,9,7,5,3,2,2,1,1] ∨ ShortTurn ([9,7,5,4,4,2,1,1]++[3,3,2]) [11,9,7,5,3,2,2,1,1] :=
  Or.inr (by decide +kernel)

theorem route48x138 : Reach 38 [8,8,4,3,3,3,3] := by
  have H0 := Route.step (v:=[9,7,4,2,1,1]) (y:=[8]) (Route.start 6)
    routeAtom332x8 routeMove48x61 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,4,2,1,1]) (y:=[8,3,3,3]) H0
    routeAtom54x333 routeMove48x62 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,3,2,2,1,1]) (y:=[8,8,3,3,3]) H1
    routeAtom332x8 routeMove48x63 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,8,4,3,3,3,3]) H2
    routeAtom43x43 routeMove48x3 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove48x64 : ([5,4,3,2,1]++[4,3,1]).Perm [5,4,4,3,3,2,1,1] ∨ ShortTurn ([5,4,3,2,1]++[4,3,1]) [5,4,4,3,3,2,1,1] :=
  Or.inl (by decide +kernel)

theorem routeMove48x65 : ([5,4,4,3,3,2,1,1]++[3,3,2]).Perm [11,9,7,3,1] ∨ ShortTurn ([5,4,4,3,3,2,1,1]++[3,3,2]) [11,9,7,3,1] :=
  Or.inr (by decide +kernel)

theorem routeMove48x66 : ([11,9,7,3,1]++[5,3,1]).Perm [11,9,7,5,3,3,1,1] ∨ ShortTurn ([11,9,7,3,1]++[5,3,1]) [11,9,7,5,3,3,1,1] :=
  Or.inl (by decide +kernel)

theorem routeMove48x67 : ([11,9,7,5,3,3,1,1]++[4,2,2]).Perm [11,9,7,5,4,3,3,2,2,1,1] ∨ ShortTurn ([11,9,7,5,3,3,1,1]++[4,2,2]) [11,9,7,5,4,3,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

theorem route48x139 : Reach 38 [8,5,4,4,4,4,4] := by
  have H0 := Route.step (v:=[5,4,4,3,3,2,1,1]) (y:=[4,4]) (Route.start 5)
    routeAtom431x44 routeMove48x64 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,3,1]) (y:=[8,4,4]) H0
    routeAtom332x8 routeMove48x65 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,3,3,1,1]) (y:=[8,5,4,4,4]) H1
    routeAtom531x54 routeMove48x66 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,5,4,4,4,4,4]) H2
    routeAtom422x44 routeMove48x67 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x140 : Reach 38 [8,5,5,5,4,3,3] := by
  have H0 := Route.step (v:=[5,4,4,3,3,2,1,1]) (y:=[5,3]) (Route.start 5)
    routeAtom431x53 routeMove48x64 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,3,1]) (y:=[8,5,3]) H0
    routeAtom332x8 routeMove48x65 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,3,3,1,1]) (y:=[8,5,5,4,3]) H1
    routeAtom531x54 routeMove48x66 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,5,5,5,4,3,3]) H2
    routeAtom422x53 routeMove48x67 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x141 : Reach 38 [8,6,5,4,4,4,2] := by
  have H0 := Route.step (v:=[5,4,4,3,3,2,1,1]) (y:=[4,4]) (Route.start 5)
    routeAtom431x44 routeMove48x64 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,3,1]) (y:=[8,4,4]) H0
    routeAtom332x8 routeMove48x65 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,3,3,1,1]) (y:=[8,5,4,4,4]) H1
    routeAtom531x54 routeMove48x66 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,6,5,4,4,4,2]) H2
    routeAtom422x62 routeMove48x67 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x142 : Reach 38 [8,6,5,5,3,3,3] := by
  have H0 := Route.step (v:=[5,4,4,3,3,2,1,1]) (y:=[5,3]) (Route.start 5)
    routeAtom431x53 routeMove48x64 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,3,1]) (y:=[8,5,3]) H0
    routeAtom332x8 routeMove48x65 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,3,3,1,1]) (y:=[8,6,5,3,3]) H1
    routeAtom531x63 routeMove48x66 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,6,5,5,3,3,3]) H2
    routeAtom422x53 routeMove48x67 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x143 : Reach 38 [8,6,6,4,4,3,2] := by
  have H0 := Route.step (v:=[5,4,4,3,3,2,1,1]) (y:=[4,4]) (Route.start 5)
    routeAtom431x44 routeMove48x64 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,3,1]) (y:=[8,4,4]) H0
    routeAtom332x8 routeMove48x65 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,3,3,1,1]) (y:=[8,6,4,4,3]) H1
    routeAtom531x63 routeMove48x66 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,6,6,4,4,3,2]) H2
    routeAtom422x62 routeMove48x67 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x144 : Reach 38 [8,6,6,5,4,2,2] := by
  have H0 := Route.step (v:=[5,4,4,3,3,2,1,1]) (y:=[6,2]) (Route.start 5)
    routeAtom431x62 routeMove48x64 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,3,1]) (y:=[8,6,2]) H0
    routeAtom332x8 routeMove48x65 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,3,3,1,1]) (y:=[8,6,5,4,2]) H1
    routeAtom531x54 routeMove48x66 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,6,6,5,4,2,2]) H2
    routeAtom422x62 routeMove48x67 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x145 : Reach 38 [8,6,6,6,3,2,2] := by
  have H0 := Route.step (v:=[5,4,4,3,3,2,1,1]) (y:=[6,2]) (Route.start 5)
    routeAtom431x62 routeMove48x64 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,3,1]) (y:=[8,6,2]) H0
    routeAtom332x8 routeMove48x65 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,3,3,1,1]) (y:=[8,6,6,3,2]) H1
    routeAtom531x63 routeMove48x66 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,6,6,6,3,2,2]) H2
    routeAtom422x62 routeMove48x67 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove48x68 : ([5,4,3,2,1]++[3,3,2,1]).Perm [5,4,3,3,3,2,2,1,1] ∨ ShortTurn ([5,4,3,2,1]++[3,3,2,1]) [5,4,3,3,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

theorem routeMove48x69 : ([5,4,3,3,3,2,2,1,1]++[4,4]).Perm [11,9,7,4,1] ∨ ShortTurn ([5,4,3,3,3,2,2,1,1]++[4,4]) [11,9,7,4,1] :=
  Or.inr (by decide +kernel)

theorem route48x146 : Reach 38 [8,7,4,4,4,4,2] := by
  have H0 := Route.step (v:=[5,4,3,3,3,2,2,1,1]) (y:=[7,2]) (Route.start 5)
    routeAtom3321x72 routeMove48x68 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1]) (y:=[7,4,4,2]) H0
    routeAtom44x44 routeMove48x69 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,2,1,1]) (y:=[7,4,4,4,4,2]) H1
    routeAtom521x44 routeMove48x28 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,7,4,4,4,4,2]) H2
    routeAtom332x8 routeMove48x29 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove48x70 : ([5,4,3,2,1]++[4,3,2]).Perm [5,4,4,3,3,2,2,1] ∨ ShortTurn ([5,4,3,2,1]++[4,3,2]) [5,4,4,3,3,2,2,1] :=
  Or.inl (by decide +kernel)

theorem routeMove48x71 : ([5,4,4,3,3,2,2,1]++[4,3,1]).Perm [11,9,7,4,1] ∨ ShortTurn ([5,4,4,3,3,2,2,1]++[4,3,1]) [11,9,7,4,1] :=
  Or.inr (by decide +kernel)

theorem route48x147 : Reach 38 [8,7,5,5,3,3,2] := by
  have H0 := Route.step (v:=[5,4,4,3,3,2,2,1]) (y:=[7,2]) (Route.start 5)
    routeAtom432x72 routeMove48x70 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1]) (y:=[7,5,3,2]) H0
    routeAtom431x53 routeMove48x71 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,2,1,1]) (y:=[7,5,5,3,3,2]) H1
    routeAtom521x53 routeMove48x28 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,7,5,5,3,3,2]) H2
    routeAtom332x8 routeMove48x29 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x148 : Reach 38 [8,7,6,4,4,2,2] := by
  have H0 := Route.step (v:=[5,4,4,3,3,2,2,1]) (y:=[7,2]) (Route.start 5)
    routeAtom432x72 routeMove48x70 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1]) (y:=[7,6,2,2]) H0
    routeAtom431x62 routeMove48x71 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,2,1,1]) (y:=[7,6,4,4,2,2]) H1
    routeAtom521x44 routeMove48x28 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,7,6,4,4,2,2]) H2
    routeAtom332x8 routeMove48x29 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove48x72 : ([8,7,5,2,1]++[4,3,2]).Perm [8,7,5,4,3,2,2,1] ∨ ShortTurn ([8,7,5,2,1]++[4,3,2]) [8,7,5,4,3,2,2,1] :=
  Or.inl (by decide +kernel)

theorem routeMove48x73 : ([8,7,5,4,3,2,2,1]++[4,3,1]).Perm [11,9,7,5,3,2,2,1] ∨ ShortTurn ([8,7,5,4,3,2,2,1]++[4,3,1]) [11,9,7,5,3,2,2,1] :=
  Or.inr (by decide +kernel)

theorem routeMove48x74 : ([11,9,7,5,3,2,2,1]++[4,3,1]).Perm [11,9,7,5,4,3,3,2,2,1,1] ∨ ShortTurn ([11,9,7,5,3,2,2,1]++[4,3,1]) [11,9,7,5,4,3,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

theorem route48x149 : Reach 38 [8,7,6,6,2,2,2] := by
  have H0 := Route.step (v:=[8,7,5,2,1]) (y:=[8]) (Route.start 5)
    routeAtom332x8 routeMove48x30 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,5,4,3,2,2,1]) (y:=[8,7,2]) H0
    routeAtom432x72 routeMove48x72 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,3,2,2,1]) (y:=[8,7,6,2,2]) H1
    routeAtom431x62 routeMove48x73 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,7,6,6,2,2,2]) H2
    routeAtom431x62 routeMove48x74 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove48x75 : ([5,4,3,2,1]++[4,4]).Perm [7,6,5,4,1] ∨ ShortTurn ([5,4,3,2,1]++[4,4]) [7,6,5,4,1] :=
  Or.inr (by decide +kernel)

theorem routeMove48x76 : ([7,6,5,4,1]++[5,2,1]).Perm [7,6,5,5,4,2,1,1] ∨ ShortTurn ([7,6,5,4,1]++[5,2,1]) [7,6,5,5,4,2,1,1] :=
  Or.inl (by decide +kernel)

theorem routeMove48x77 : ([7,6,5,5,4,2,1,1]++[3,3,2]).Perm [11,9,7,5,4,2,1] ∨ ShortTurn ([7,6,5,5,4,2,1,1]++[3,3,2]) [11,9,7,5,4,2,1] :=
  Or.inr (by decide +kernel)

theorem route48x150 : Reach 38 [8,8,4,4,4,4,1] := by
  have H0 := Route.step (v:=[7,6,5,4,1]) (y:=[4,4]) (Route.start 5)
    routeAtom44x44 routeMove48x75 (by decide +kernel)
  have H1 := Route.step (v:=[7,6,5,5,4,2,1,1]) (y:=[4,4,4,4]) H0
    routeAtom521x44 routeMove48x76 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,2,1]) (y:=[8,4,4,4,4]) H1
    routeAtom332x8 routeMove48x77 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1]) (y:=[8,8,4,4,4,4]) H2
    routeAtom332x8 routeMove48x16 (by decide +kernel)
  have H4 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,8,4,4,4,4,1]) H3
    routeAtom1x1 routeMove48x17 (by decide +kernel)
  exact Route.reach H4 (by decide)

theorem route48x151 : Reach 38 [8,8,5,3,3,3,3] := by
  have H0 := Route.step (v:=[5,4,4,4,3,2,1,1]) (y:=[3,3,3]) (Route.start 5)
    routeAtom441x333 routeMove48x26 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1]) (y:=[8,3,3,3]) H0
    routeAtom332x8 routeMove48x27 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,2,1,1]) (y:=[8,5,3,3,3,3]) H1
    routeAtom521x53 routeMove48x28 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,8,5,3,3,3,3]) H2
    routeAtom332x8 routeMove48x29 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove48x78 : ([5,4,3,2,1]++[5,3,1]).Perm [5,5,4,3,3,2,1,1] ∨ ShortTurn ([5,4,3,2,1]++[5,3,1]) [5,5,4,3,3,2,1,1] :=
  Or.inl (by decide +kernel)

theorem routeMove48x79 : ([5,5,4,3,3,2,1,1]++[3,3,2]).Perm [11,9,7,3,2] ∨ ShortTurn ([5,5,4,3,3,2,1,1]++[3,3,2]) [11,9,7,3,2] :=
  Or.inr (by decide +kernel)

theorem routeMove48x80 : ([11,9,7,3,2]++[4,2,1,1]).Perm [11,9,7,4,3,2,2,1,1] ∨ ShortTurn ([11,9,7,3,2]++[4,2,1,1]) [11,9,7,4,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

theorem route48x152 : Reach 38 [8,8,5,4,3,3,2] := by
  have H0 := Route.step (v:=[5,5,4,3,3,2,1,1]) (y:=[5,4]) (Route.start 5)
    routeAtom531x54 routeMove48x78 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,3,2]) (y:=[8,5,4]) H0
    routeAtom332x8 routeMove48x79 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,3,2,2,1,1]) (y:=[8,8,5,4]) H1
    routeAtom4211x8 routeMove48x80 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,8,5,4,3,3,2]) H2
    routeAtom53x332 routeMove48x11 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x153 : Reach 38 [8,8,5,4,4,2,2] := by
  have H0 := Route.step (v:=[5,5,4,3,3,2,1,1]) (y:=[5,4]) (Route.start 5)
    routeAtom531x54 routeMove48x78 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,3,2]) (y:=[8,5,4]) H0
    routeAtom332x8 routeMove48x79 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,3,2,2,1,1]) (y:=[8,8,5,4]) H1
    routeAtom4211x8 routeMove48x80 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,8,5,4,4,2,2]) H2
    routeAtom53x422 routeMove48x11 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x154 : Reach 38 [8,8,5,5,3,2,2] := by
  have H0 := Route.step (v:=[5,4,4,4,3,2,1,1]) (y:=[5,2,2]) (Route.start 5)
    routeAtom441x522 routeMove48x26 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1]) (y:=[8,5,2,2]) H0
    routeAtom332x8 routeMove48x27 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,2,1,1]) (y:=[8,5,5,3,2,2]) H1
    routeAtom521x53 routeMove48x28 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,8,5,5,3,2,2]) H2
    routeAtom332x8 routeMove48x29 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x155 : Reach 38 [8,8,5,5,3,3,1] := by
  have H0 := Route.step (v:=[5,4,4,4,3,2,1,1]) (y:=[5,3,1]) (Route.start 5)
    routeAtom441x531 routeMove48x26 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1]) (y:=[8,5,3,1]) H0
    routeAtom332x8 routeMove48x27 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,2,1,1]) (y:=[8,5,5,3,3,1]) H1
    routeAtom521x53 routeMove48x28 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,8,5,5,3,3,1]) H2
    routeAtom332x8 routeMove48x29 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x156 : Reach 38 [8,8,6,3,3,3,2] := by
  have H0 := Route.step (v:=[5,5,4,3,3,2,1,1]) (y:=[6,3]) (Route.start 5)
    routeAtom531x63 routeMove48x78 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,3,2]) (y:=[8,6,3]) H0
    routeAtom332x8 routeMove48x79 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,3,2,2,1,1]) (y:=[8,8,6,3]) H1
    routeAtom4211x8 routeMove48x80 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,8,6,3,3,3,2]) H2
    routeAtom53x332 routeMove48x11 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x157 : Reach 38 [8,8,6,4,3,2,2] := by
  have H0 := Route.step (v:=[5,5,4,3,3,2,1,1]) (y:=[6,3]) (Route.start 5)
    routeAtom531x63 routeMove48x78 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,3,2]) (y:=[8,6,3]) H0
    routeAtom332x8 routeMove48x79 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,3,2,2,1,1]) (y:=[8,8,6,3]) H1
    routeAtom4211x8 routeMove48x80 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,8,6,4,3,2,2]) H2
    routeAtom53x422 routeMove48x11 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove48x81 : ([8,7,5,2,1]++[4,4]).Perm [7,6,5,5,3,2,2,1] ∨ ShortTurn ([8,7,5,2,1]++[4,4]) [7,6,5,5,3,2,2,1] :=
  Or.inr (by decide +kernel)

theorem routeMove48x82 : ([7,6,5,5,3,2,2,1]++[4,3,1]).Perm [11,9,7,5,4,2,1] ∨ ShortTurn ([7,6,5,5,3,2,2,1]++[4,3,1]) [11,9,7,5,4,2,1] :=
  Or.inr (by decide +kernel)

theorem route48x158 : Reach 38 [8,8,6,4,4,2,1] := by
  have H0 := Route.step (v:=[8,7,5,2,1]) (y:=[8]) (Route.start 5)
    routeAtom332x8 routeMove48x30 (by decide +kernel)
  have H1 := Route.step (v:=[7,6,5,5,3,2,2,1]) (y:=[8,4,4]) H0
    routeAtom44x44 routeMove48x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,2,1]) (y:=[8,6,4,4,2]) H1
    routeAtom431x62 routeMove48x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1]) (y:=[8,8,6,4,4,2]) H2
    routeAtom332x8 routeMove48x16 (by decide +kernel)
  have H4 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,8,6,4,4,2,1]) H3
    routeAtom1x1 routeMove48x17 (by decide +kernel)
  exact Route.reach H4 (by decide)

theorem route48x159 : Reach 38 [8,8,6,5,2,2,2] := by
  have H0 := Route.step (v:=[8,7,5,2,1]) (y:=[8]) (Route.start 5)
    routeAtom332x8 routeMove48x30 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,5,3,2,2,1]) (y:=[8,5,2,2]) H0
    routeAtom441x522 routeMove48x31 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,2,1,1]) (y:=[8,6,5,2,2,2]) H1
    routeAtom431x62 routeMove48x32 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,8,6,5,2,2,2]) H2
    routeAtom332x8 routeMove48x29 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x160 : Reach 38 [8,8,6,6,2,2,1] := by
  have H0 := Route.step (v:=[8,7,5,2,1]) (y:=[8]) (Route.start 5)
    routeAtom332x8 routeMove48x30 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,5,3,2,2,1]) (y:=[8,6,2,1]) H0
    routeAtom441x621 routeMove48x31 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,2,1,1]) (y:=[8,6,6,2,2,1]) H1
    routeAtom431x62 routeMove48x32 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,8,6,6,2,2,1]) H2
    routeAtom332x8 routeMove48x29 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x161 : Reach 38 [9,4,4,4,4,4,4] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove48x33 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,3,3,2,1]) (y:=[9,4,4]) H0
    routeAtom431x44 routeMove48x34 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,2,1,1]) (y:=[9,4,4,4,4]) H1
    routeAtom521x44 routeMove48x35 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,4,4,4,4,4,4]) H2
    routeAtom332x44 routeMove48x29 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x162 : Reach 38 [9,5,5,5,3,3,3] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove48x33 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,3,3,2,1]) (y:=[9,5,3]) H0
    routeAtom431x53 routeMove48x34 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,2,1,1]) (y:=[9,5,5,3,3]) H1
    routeAtom521x53 routeMove48x35 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,5,5,5,3,3,3]) H2
    routeAtom332x53 routeMove48x29 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove48x83 : ([8,7,6,2,1]++[4,3,2]).Perm [8,7,5,4,3,3,2,1] ∨ ShortTurn ([8,7,6,2,1]++[4,3,2]) [8,7,5,4,3,3,2,1] :=
  Or.inr (by decide +kernel)

theorem routeMove48x84 : ([8,7,5,4,3,3,2,1]++[5,2,1]).Perm [11,9,7,5,4,2,2,1] ∨ ShortTurn ([8,7,5,4,3,3,2,1]++[5,2,1]) [11,9,7,5,4,2,2,1] :=
  Or.inr (by decide +kernel)

theorem routeMove48x85 : ([11,9,7,5,4,2,2,1]++[3,3,1]).Perm [11,9,7,5,4,3,3,2,2,1,1] ∨ ShortTurn ([11,9,7,5,4,2,2,1]++[3,3,1]) [11,9,7,5,4,3,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

theorem route48x163 : Reach 38 [9,5,5,5,4,3,2] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove48x33 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,5,4,3,3,2,1]) (y:=[9,5,4]) H0
    routeAtom432x54 routeMove48x83 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,2,2,1]) (y:=[9,5,5,4,3]) H1
    routeAtom521x53 routeMove48x84 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,5,5,5,4,3,2]) H2
    routeAtom331x52 routeMove48x85 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x164 : Reach 38 [9,6,4,4,4,4,2] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove48x33 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,3,3,2,1]) (y:=[9,4,4]) H0
    routeAtom431x44 routeMove48x34 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,2,1,1]) (y:=[9,4,4,4,4]) H1
    routeAtom521x44 routeMove48x35 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,6,4,4,4,4,2]) H2
    routeAtom332x62 routeMove48x29 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x165 : Reach 38 [9,6,5,5,3,3,2] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove48x33 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,5,4,3,3,2,1]) (y:=[9,6,3]) H0
    routeAtom432x63 routeMove48x83 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,2,2,1]) (y:=[9,6,5,3,3]) H1
    routeAtom521x53 routeMove48x84 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,6,5,5,3,3,2]) H2
    routeAtom331x52 routeMove48x85 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x166 : Reach 38 [9,6,6,4,4,2,2] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove48x33 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,3,3,2,1]) (y:=[9,6,2]) H0
    routeAtom431x62 routeMove48x34 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,2,1,1]) (y:=[9,6,4,4,2]) H1
    routeAtom521x44 routeMove48x35 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,6,6,4,4,2,2]) H2
    routeAtom332x62 routeMove48x29 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x167 : Reach 38 [9,7,4,4,4,4,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove48x33 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,3,3,2,1]) (y:=[9,4,4]) H0
    routeAtom431x44 routeMove48x34 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,2,1,1]) (y:=[9,4,4,4,4]) H1
    routeAtom521x44 routeMove48x35 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,7,4,4,4,4,1]) H2
    routeAtom332x71 routeMove48x29 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x168 : Reach 38 [9,7,5,5,3,2,2] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove48x33 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,5,4,3,3,2,1]) (y:=[9,7,2]) H0
    routeAtom432x72 routeMove48x83 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,2,2,1]) (y:=[9,7,5,3,2]) H1
    routeAtom521x53 routeMove48x84 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,7,5,5,3,2,2]) H2
    routeAtom331x52 routeMove48x85 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x169 : Reach 38 [9,7,5,5,3,3,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove48x33 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,3,3,2,1]) (y:=[9,5,3]) H0
    routeAtom431x53 routeMove48x34 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,2,1,1]) (y:=[9,5,5,3,3]) H1
    routeAtom521x53 routeMove48x35 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,7,5,5,3,3,1]) H2
    routeAtom332x71 routeMove48x29 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x170 : Reach 38 [9,8,4,3,3,3,3] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove48x33 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,4,4,2,1,1]) (y:=[9,3,3,3]) H0
    routeAtom441x333 routeMove48x36 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,3,3,2,1]) (y:=[9,8,3,3,3]) H1
    routeAtom332x8 routeMove48x37 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,8,4,3,3,3,3]) H2
    routeAtom421x43 routeMove48x38 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove48x86 : ([5,4,3,2,1]++[3,3,3]).Perm [5,4,3,3,3,3,2,1] ∨ ShortTurn ([5,4,3,2,1]++[3,3,3]) [5,4,3,3,3,3,2,1] :=
  Or.inl (by decide +kernel)

theorem routeMove48x87 : ([5,4,3,3,3,3,2,1]++[5,2,1]).Perm [11,9,7,3,2] ∨ ShortTurn ([5,4,3,3,3,3,2,1]++[5,2,1]) [11,9,7,3,2] :=
  Or.inr (by decide +kernel)

theorem route48x171 : Reach 38 [9,8,4,4,4,2,2] := by
  have H0 := Route.step (v:=[5,4,3,3,3,3,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove48x86 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,3,2]) (y:=[9,4,4]) H0
    routeAtom521x44 routeMove48x87 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,3,2,2,1,1]) (y:=[9,8,4,4]) H1
    routeAtom4211x8 routeMove48x80 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,8,4,4,4,2,2]) H2
    routeAtom53x422 routeMove48x11 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x172 : Reach 38 [9,8,5,3,3,3,2] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove48x33 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,4,4,2,1,1]) (y:=[9,3,3,3]) H0
    routeAtom441x333 routeMove48x36 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,3,3,2,1]) (y:=[9,8,3,3,3]) H1
    routeAtom332x8 routeMove48x37 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,8,5,3,3,3,2]) H2
    routeAtom421x52 routeMove48x38 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x173 : Reach 38 [9,8,5,4,3,2,2] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove48x33 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,4,4,2,1,1]) (y:=[9,5,4]) H0
    routeAtom441x54 routeMove48x36 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,3,3,2,1]) (y:=[9,8,5,4]) H1
    routeAtom332x8 routeMove48x37 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,8,5,4,3,2,2]) H2
    routeAtom421x322 routeMove48x38 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x174 : Reach 38 [9,8,5,5,2,2,2] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove48x33 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,4,4,2,1,1]) (y:=[9,5,2,2]) H0
    routeAtom441x522 routeMove48x36 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,3,3,2,1]) (y:=[9,8,5,2,2]) H1
    routeAtom332x8 routeMove48x37 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,8,5,5,2,2,2]) H2
    routeAtom421x52 routeMove48x38 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x175 : Reach 38 [9,8,5,5,3,2,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove48x33 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,5,4,3,3,2,1]) (y:=[9,8,1]) H0
    routeAtom432x81 routeMove48x83 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,2,2,1]) (y:=[9,8,5,3,1]) H1
    routeAtom521x53 routeMove48x84 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,8,5,5,3,2,1]) H2
    routeAtom331x52 routeMove48x85 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x176 : Reach 38 [9,8,6,4,2,2,2] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove48x33 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,3,3,2,1]) (y:=[9,6,2]) H0
    routeAtom431x62 routeMove48x34 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,2,1,1]) (y:=[9,6,4,2,2,2]) H1
    routeAtom521x422 routeMove48x35 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,8,6,4,2,2,2]) H2
    routeAtom332x8 routeMove48x29 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x177 : Reach 38 [9,9,5,3,3,3,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove48x33 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove48x39 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,3,3,2,1]) (y:=[9,9,3,3,1]) H1
    routeAtom421x331 routeMove48x40 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,9,5,3,3,3,1]) H2
    routeAtom521x53 routeMove48x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x178 : Reach 38 [9,9,5,4,2,2,2] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove48x33 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove48x39 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,3,3,2,1]) (y:=[9,9,5,2]) H1
    routeAtom421x52 routeMove48x40 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,9,5,4,2,2,2]) H2
    routeAtom521x422 routeMove48x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x179 : Reach 38 [9,9,5,5,2,2,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove48x33 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove48x39 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,3,3,2,1]) (y:=[9,9,5,2]) H1
    routeAtom421x52 routeMove48x40 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,9,5,5,2,2,1]) H2
    routeAtom521x521 routeMove48x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x180 : Reach 38 [9,9,5,5,3,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove48x33 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove48x39 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,3,3,2,1]) (y:=[9,9,5,1,1]) H1
    routeAtom421x511 routeMove48x40 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,9,5,5,3,1,1]) H2
    routeAtom521x53 routeMove48x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x181 : Reach 38 [9,9,6,3,3,2,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove48x33 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove48x39 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,3,3,2,1]) (y:=[9,9,6,1]) H1
    routeAtom421x61 routeMove48x40 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,9,6,3,3,2,1]) H2
    routeAtom521x332 routeMove48x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x182 : Reach 38 [9,9,6,4,2,2,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove48x33 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove48x39 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,3,3,2,1]) (y:=[9,9,6,1]) H1
    routeAtom421x61 routeMove48x40 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,9,6,4,2,2,1]) H2
    routeAtom521x422 routeMove48x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x183 : Reach 38 [9,9,6,4,3,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove48x33 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove48x39 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,3,3,2,1]) (y:=[9,9,4,3]) H1
    routeAtom421x43 routeMove48x40 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,9,6,4,3,1,1]) H2
    routeAtom521x611 routeMove48x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x184 : Reach 38 [9,9,6,5,2,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove48x33 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove48x39 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,3,3,2,1]) (y:=[9,9,5,2]) H1
    routeAtom421x52 routeMove48x40 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,9,6,5,2,1,1]) H2
    routeAtom521x611 routeMove48x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x185 : Reach 38 [9,9,6,6,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove48x33 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove48x39 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,3,3,2,1]) (y:=[9,9,6,1]) H1
    routeAtom421x61 routeMove48x40 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,9,6,6,1,1,1]) H2
    routeAtom521x611 routeMove48x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x186 : Reach 38 [2,2,2,2,2,2,2,1] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,2,1,1]) (y:=[2,2,2,2]) (Route.start 23)
    routeAtom44x2222 routeMove48x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[2,2,2,2,2,2,2,1]) H0
    routeAtom43x2221 routeMove48x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x187 : Reach 38 [5,2,2,2,2,2,2,1] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[5,2,2]) (Route.start 20)
    routeAtom432x522 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[5,2,2,2,2,2,2,1]) H0
    routeAtom432x22221 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x188 : Reach 38 [5,5,2,2,1,1,1,1] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[5,2,2]) (Route.start 20)
    routeAtom432x522 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[5,5,2,2,1,1,1,1]) H0
    routeAtom432x51111 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x189 : Reach 38 [5,5,3,1,1,1,1,1] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[5,3,1]) (Route.start 20)
    routeAtom432x531 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[5,5,3,1,1,1,1,1]) H0
    routeAtom432x51111 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route48x190 : Reach 38 [6,5,2,1,1,1,1,1] := by
  have H0 := Route.step (v:=[11,9,7,5,3,2,1,1]) (y:=[6,2,1]) (Route.start 20)
    routeAtom432x621 routeMove48x5 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[6,5,2,1,1,1,1,1]) H0
    routeAtom432x51111 routeMove48x6 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem routeMove48x88 : ([7,6,5,4,3,2,1]++[6,2]).Perm [9,8,6,5,4,3,1] ∨ ShortTurn ([7,6,5,4,3,2,1]++[6,2]) [9,8,6,5,4,3,1] :=
  Or.inr (by decide +kernel)

theorem routeMove48x89 : ([9,8,6,5,4,3,1]++[3,2,2,1]).Perm [11,9,7,5,4,3,2,2,1] ∨ ShortTurn ([9,8,6,5,4,3,1]++[3,2,2,1]) [11,9,7,5,4,3,2,2,1] :=
  Or.inr (by decide +kernel)

theorem route48x191 : Reach 38 [4,4,2,2,2,2,2,2] := by
  have H0 := Route.step (v:=[9,8,6,5,4,3,1]) (y:=[2,2,2,2]) (Route.start 18)
    routeAtom62x2222 routeMove48x88 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,2,2,1]) (y:=[4,4,2,2,2,2]) H0
    routeAtom3221x44 routeMove48x89 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[4,4,2,2,2,2,2,2]) H1
    routeAtom31x22 routeMove48x49 (by decide +kernel)
  exact Route.reach H2 (by decide)

theorem route48x192 : Reach 38 [6,2,2,2,2,2,2,2] := by
  have H0 := Route.step (v:=[9,8,6,5,4,3,1]) (y:=[2,2,2,2]) (Route.start 18)
    routeAtom62x2222 routeMove48x88 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,2,2,1]) (y:=[6,2,2,2,2,2]) H0
    routeAtom3221x62 routeMove48x89 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[6,2,2,2,2,2,2,2]) H1
    routeAtom31x22 routeMove48x49 (by decide +kernel)
  exact Route.reach H2 (by decide)

theorem route48x193 : Reach 38 [4,4,4,4,4,2,2,2] := by
  have H0 := Route.step (v:=[6,5,5,4,4,3,2,1]) (y:=[4,2,2]) (Route.start 12)
    routeAtom53x422 routeMove48x42 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,3,1]) (y:=[4,4,2,2,2]) H0
    routeAtom321x42 routeMove48x43 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,3,3,1,1]) (y:=[4,4,4,4,2,2,2]) H1
    routeAtom431x44 routeMove48x44 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[4,4,4,4,4,2,2,2]) H2
    routeAtom22x4 routeMove48x45 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x194 : Reach 38 [6,4,4,4,2,2,2,2] := by
  have H0 := Route.step (v:=[6,5,5,4,4,3,2,1]) (y:=[4,2,2]) (Route.start 12)
    routeAtom53x422 routeMove48x42 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,3,1]) (y:=[6,4,2,2]) H0
    routeAtom321x6 routeMove48x43 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,3,3,1,1]) (y:=[6,4,4,4,2,2]) H1
    routeAtom431x44 routeMove48x44 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[6,4,4,4,2,2,2,2]) H2
    routeAtom22x22 routeMove48x45 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x195 : Reach 38 [6,6,4,2,2,2,2,2] := by
  have H0 := Route.step (v:=[6,5,5,4,4,3,2,1]) (y:=[4,2,2]) (Route.start 12)
    routeAtom53x422 routeMove48x42 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,3,1]) (y:=[6,4,2,2]) H0
    routeAtom321x6 routeMove48x43 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,3,3,1,1]) (y:=[6,6,4,2,2,2]) H1
    routeAtom431x62 routeMove48x44 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[6,6,4,2,2,2,2,2]) H2
    routeAtom22x22 routeMove48x45 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x196 : Reach 38 [8,4,4,2,2,2,2,2] := by
  have H0 := Route.step (v:=[9,8,6,4,2,1]) (y:=[8]) (Route.start 12)
    routeAtom332x8 routeMove48x46 (by decide +kernel)
  have H1 := Route.step (v:=[9,8,6,5,4,3,2,1]) (y:=[8,4,2,2]) H0
    routeAtom53x422 routeMove48x47 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,3,2,2,1]) (y:=[8,4,4,2,2,2]) H1
    routeAtom321x42 routeMove48x48 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,4,4,2,2,2,2,2]) H2
    routeAtom31x22 routeMove48x49 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x197 : Reach 38 [8,6,2,2,2,2,2,2] := by
  have H0 := Route.step (v:=[9,8,6,4,2,1]) (y:=[8]) (Route.start 12)
    routeAtom332x8 routeMove48x46 (by decide +kernel)
  have H1 := Route.step (v:=[9,8,6,5,4,3,2,1]) (y:=[8,2,2,2,2]) H0
    routeAtom53x2222 routeMove48x47 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,3,2,2,1]) (y:=[8,6,2,2,2,2]) H1
    routeAtom321x6 routeMove48x48 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,6,2,2,2,2,2,2]) H2
    routeAtom31x22 routeMove48x49 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x198 : Reach 38 [9,6,2,2,2,2,2,1] := by
  have H0 := Route.step (v:=[9,8,7,4,2,1]) (y:=[9]) (Route.start 12)
    routeAtom333x9 routeMove48x18 (by decide +kernel)
  have H1 := Route.step (v:=[9,8,7,5,4,3,2,1]) (y:=[9,2,2,2,2]) H0
    routeAtom53x2222 routeMove48x24 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,3,3,2,1]) (y:=[9,6,2,2,2,2]) H1
    routeAtom321x6 routeMove48x25 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,6,2,2,2,2,2,1]) H2
    routeAtom21x21 routeMove48x21 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x199 : Reach 38 [9,8,2,2,2,1,1,1] := by
  have H0 := Route.step (v:=[9,8,7,4,2,1]) (y:=[9]) (Route.start 12)
    routeAtom333x9 routeMove48x18 (by decide +kernel)
  have H1 := Route.step (v:=[9,8,7,4,3,3,2,2,1]) (y:=[9,8]) H0
    routeAtom332x8 routeMove48x50 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,3,3,2,1]) (y:=[9,8,2,2,1,1]) H1
    routeAtom51x2211 routeMove48x51 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,8,2,2,2,1,1,1]) H2
    routeAtom21x21 routeMove48x21 (by decide +kernel)
  exact Route.reach H3 (by decide)

def routeTable48Part1 : List (List ℕ) := [
  [9,8,6,4,4,2],
  [9,8,6,5,3,2],
  [9,9,5,4,3,3],
  [9,9,5,4,4,2],
  [9,9,5,5,3,2],
  [9,9,6,4,4,1],
  [9,9,6,5,3,1],
  [2,2,2,1,1,1,1],
  [3,2,1,1,1,1,1],
  [3,2,2,2,2,2,2],
  [4,2,2,2,2,2,1],
  [5,3,2,2,2,2,2],
  [5,4,2,2,2,2,1],
  [5,5,2,2,2,1,1],
  [5,5,3,2,1,1,1],
  [5,5,4,1,1,1,1],
  [6,3,3,3,1,1,1],
  [6,5,2,2,1,1,1],
  [6,5,3,1,1,1,1],
  [6,6,2,1,1,1,1],
  [7,2,2,2,2,2,1],
  [7,5,2,1,1,1,1],
  [7,6,1,1,1,1,1],
  [8,5,1,1,1,1,1],
  [6,4,4,4,4,2,2],
  [6,6,4,4,2,2,2],
  [8,6,4,2,2,2,2],
  [9,5,3,3,3,2,1],
  [9,5,4,3,3,1,1],
  [9,6,3,2,2,2,2],
  [9,6,3,3,3,1,1],
  [9,6,4,2,2,2,1],
  [9,8,3,2,2,1,1],
  [9,8,3,3,1,1,1],
  [5,4,4,4,4,4,4],
  [6,5,4,4,4,4,2],
  [8,5,4,4,4,2,2],
  [9,9,3,3,3,3,1],
  [8,8,4,3,3,3,3],
  [8,5,4,4,4,4,4],
  [8,5,5,5,4,3,3],
  [8,6,5,4,4,4,2],
  [8,6,5,5,3,3,3],
  [8,6,6,4,4,3,2],
  [8,6,6,5,4,2,2],
  [8,6,6,6,3,2,2],
  [8,7,4,4,4,4,2],
  [8,7,5,5,3,3,2],
  [8,7,6,4,4,2,2],
  [8,7,6,6,2,2,2],
  [8,8,4,4,4,4,1],
  [8,8,5,3,3,3,3],
  [8,8,5,4,3,3,2],
  [8,8,5,4,4,2,2],
  [8,8,5,5,3,2,2],
  [8,8,5,5,3,3,1],
  [8,8,6,3,3,3,2],
  [8,8,6,4,3,2,2],
  [8,8,6,4,4,2,1],
  [8,8,6,5,2,2,2],
  [8,8,6,6,2,2,1],
  [9,4,4,4,4,4,4],
  [9,5,5,5,3,3,3],
  [9,5,5,5,4,3,2],
  [9,6,4,4,4,4,2],
  [9,6,5,5,3,3,2],
  [9,6,6,4,4,2,2],
  [9,7,4,4,4,4,1],
  [9,7,5,5,3,2,2],
  [9,7,5,5,3,3,1],
  [9,8,4,3,3,3,3],
  [9,8,4,4,4,2,2],
  [9,8,5,3,3,3,2],
  [9,8,5,4,3,2,2],
  [9,8,5,5,2,2,2],
  [9,8,5,5,3,2,1],
  [9,8,6,4,2,2,2],
  [9,9,5,3,3,3,1],
  [9,9,5,4,2,2,2],
  [9,9,5,5,2,2,1],
  [9,9,5,5,3,1,1],
  [9,9,6,3,3,2,1],
  [9,9,6,4,2,2,1],
  [9,9,6,4,3,1,1],
  [9,9,6,5,2,1,1],
  [9,9,6,6,1,1,1],
  [2,2,2,2,2,2,2,1],
  [5,2,2,2,2,2,2,1],
  [5,5,2,2,1,1,1,1],
  [5,5,3,1,1,1,1,1],
  [6,5,2,1,1,1,1,1],
  [4,4,2,2,2,2,2,2],
  [6,2,2,2,2,2,2,2],
  [4,4,4,4,4,2,2,2],
  [6,4,4,4,2,2,2,2],
  [6,6,4,2,2,2,2,2],
  [8,4,4,2,2,2,2,2],
  [8,6,2,2,2,2,2,2],
  [9,6,2,2,2,2,2,1],
  [9,8,2,2,2,1,1,1]]

theorem routeTable48Part1_valid : ∀ w ∈ routeTable48Part1, Reach 38 w := by
  simp only [routeTable48Part1,List.forall_mem_cons]
  exact ⟨route48x100,
    route48x101,
    route48x102,
    route48x103,
    route48x104,
    route48x105,
    route48x106,
    route48x107,
    route48x108,
    route48x109,
    route48x110,
    route48x111,
    route48x112,
    route48x113,
    route48x114,
    route48x115,
    route48x116,
    route48x117,
    route48x118,
    route48x119,
    route48x120,
    route48x121,
    route48x122,
    route48x123,
    route48x124,
    route48x125,
    route48x126,
    route48x127,
    route48x128,
    route48x129,
    route48x130,
    route48x131,
    route48x132,
    route48x133,
    route48x134,
    route48x135,
    route48x136,
    route48x137,
    route48x138,
    route48x139,
    route48x140,
    route48x141,
    route48x142,
    route48x143,
    route48x144,
    route48x145,
    route48x146,
    route48x147,
    route48x148,
    route48x149,
    route48x150,
    route48x151,
    route48x152,
    route48x153,
    route48x154,
    route48x155,
    route48x156,
    route48x157,
    route48x158,
    route48x159,
    route48x160,
    route48x161,
    route48x162,
    route48x163,
    route48x164,
    route48x165,
    route48x166,
    route48x167,
    route48x168,
    route48x169,
    route48x170,
    route48x171,
    route48x172,
    route48x173,
    route48x174,
    route48x175,
    route48x176,
    route48x177,
    route48x178,
    route48x179,
    route48x180,
    route48x181,
    route48x182,
    route48x183,
    route48x184,
    route48x185,
    route48x186,
    route48x187,
    route48x188,
    route48x189,
    route48x190,
    route48x191,
    route48x192,
    route48x193,
    route48x194,
    route48x195,
    route48x196,
    route48x197,
    route48x198,
    route48x199,by simp⟩

#print axioms routeTable48Part1_valid
end
end KiwiLean.S0047.FiniteCore
