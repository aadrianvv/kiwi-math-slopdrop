import KiwiLean.S0047.FiniteRoutes48Part1

namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem route48x200 : Reach 38 [9,8,3,2,1,1,1,1] := by
  have H0 := Route.step (v:=[9,8,7,4,2,1]) (y:=[9]) (Route.start 12)
    routeAtom333x9 routeMove48x18 (by decide +kernel)
  have H1 := Route.step (v:=[9,8,7,4,3,3,2,2,1]) (y:=[9,8]) H0
    routeAtom332x8 routeMove48x50 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,3,3,2,1]) (y:=[9,8,3,1,1,1]) H1
    routeAtom51x3111 routeMove48x51 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,8,3,2,1,1,1,1]) H2
    routeAtom21x21 routeMove48x21 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove48x90 : ([6,5,3,2,2,1]++[4,3,1]).Perm [6,5,4,3,3,2,2,1,1] ∨ ShortTurn ([6,5,3,2,2,1]++[4,3,1]) [6,5,4,3,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

theorem routeMove48x91 : ([6,5,4,3,3,2,2,1,1]++[4,4]).Perm [11,9,7,5,2,1] ∨ ShortTurn ([6,5,4,3,3,2,2,1,1]++[4,4]) [11,9,7,5,2,1] :=
  Or.inr (by decide +kernel)

theorem routeMove48x92 : ([11,9,7,5,2,1]++[4,3,1]).Perm [11,9,7,5,4,3,2,1,1] ∨ ShortTurn ([11,9,7,5,2,1]++[4,3,1]) [11,9,7,5,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

theorem route48x201 : Reach 38 [4,4,4,4,4,4,4,1] := by
  have H0 := Route.step (v:=[6,5,4,3,3,2,2,1,1]) (y:=[4,4]) (Route.start 9)
    routeAtom431x44 routeMove48x90 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,2,1]) (y:=[4,4,4,4]) H0
    routeAtom44x44 routeMove48x91 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,3,2,1,1]) (y:=[4,4,4,4,4,4]) H1
    routeAtom431x44 routeMove48x92 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[4,4,4,4,4,4,4,1]) H2
    routeAtom32x41 routeMove48x1 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x202 : Reach 38 [5,4,4,4,4,4,2,2] := by
  have H0 := Route.step (v:=[6,5,5,3,3,2,2,1,1]) (y:=[5,4]) (Route.start 9)
    routeAtom531x54 routeMove48x52 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,3,1]) (y:=[5,4,4,4]) H0
    routeAtom44x44 routeMove48x53 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,3,3,1,1]) (y:=[5,4,4,4,4,4]) H1
    routeAtom431x44 routeMove48x44 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[5,4,4,4,4,4,2,2]) H2
    routeAtom22x22 routeMove48x45 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove48x93 : ([6,5,3,2,2,1]++[4,4]).Perm [6,5,4,4,3,2,2,1] ∨ ShortTurn ([6,5,3,2,2,1]++[4,4]) [6,5,4,4,3,2,2,1] :=
  Or.inl (by decide +kernel)

theorem routeMove48x94 : ([6,5,4,4,3,2,2,1]++[3,3,1]).Perm [11,9,7,4,2,1] ∨ ShortTurn ([6,5,4,4,3,2,2,1]++[3,3,1]) [11,9,7,4,2,1] :=
  Or.inr (by decide +kernel)

theorem routeMove48x95 : ([11,9,7,4,2,1]++[5,3]).Perm [11,9,7,5,4,3,2,1] ∨ ShortTurn ([11,9,7,4,2,1]++[5,3]) [11,9,7,5,4,3,2,1] :=
  Or.inl (by decide +kernel)

theorem routeMove48x96 : ([11,9,7,5,4,3,2,1]++[3,2,1]).Perm [11,9,7,5,4,3,3,2,2,1,1] ∨ ShortTurn ([11,9,7,5,4,3,2,1]++[3,2,1]) [11,9,7,5,4,3,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

theorem route48x203 : Reach 38 [6,5,4,4,4,2,2,2] := by
  have H0 := Route.step (v:=[6,5,4,4,3,2,2,1]) (y:=[4,4]) (Route.start 9)
    routeAtom44x44 routeMove48x93 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,2,1]) (y:=[5,4,4,2]) H0
    routeAtom331x52 routeMove48x94 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,3,2,1]) (y:=[5,4,4,4,2,2,2]) H1
    routeAtom53x422 routeMove48x95 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[6,5,4,4,4,2,2,2]) H2
    routeAtom321x6 routeMove48x96 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove48x97 : ([11,9,7,5,2,1]++[4,3,2]).Perm [11,9,7,5,4,3,2,2,1] ∨ ShortTurn ([11,9,7,5,2,1]++[4,3,2]) [11,9,7,5,4,3,2,2,1] :=
  Or.inl (by decide +kernel)

theorem route48x204 : Reach 38 [7,4,4,4,4,2,2,2] := by
  have H0 := Route.step (v:=[6,5,4,3,3,2,2,1,1]) (y:=[4,4]) (Route.start 9)
    routeAtom431x44 routeMove48x90 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,2,1]) (y:=[4,4,4,4]) H0
    routeAtom44x44 routeMove48x91 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,3,2,2,1]) (y:=[7,4,4,4,4,2]) H1
    routeAtom432x72 routeMove48x97 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[7,4,4,4,4,2,2,2]) H2
    routeAtom31x22 routeMove48x49 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x205 : Reach 38 [7,6,4,4,2,2,2,2] := by
  have H0 := Route.step (v:=[6,5,4,3,3,2,2,1,1]) (y:=[6,2]) (Route.start 9)
    routeAtom431x62 routeMove48x90 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,2,1]) (y:=[6,4,4,2]) H0
    routeAtom44x44 routeMove48x91 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,3,2,2,1]) (y:=[7,6,4,4,2,2]) H1
    routeAtom432x72 routeMove48x97 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[7,6,4,4,2,2,2,2]) H2
    routeAtom31x22 routeMove48x49 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove48x98 : ([6,5,3,2,2,1]++[4,4,1]).Perm [9,7,5,4,2,1] ∨ ShortTurn ([6,5,3,2,2,1]++[4,4,1]) [9,7,5,4,2,1] :=
  Or.inr (by decide +kernel)

theorem routeMove48x99 : ([9,7,5,4,2,1]++[3,3,2]).Perm [9,8,6,4,3,2,2,1,1] ∨ ShortTurn ([9,7,5,4,2,1]++[3,3,2]) [9,8,6,4,3,2,2,1,1] :=
  Or.inr (by decide +kernel)

theorem routeMove48x100 : ([9,8,6,4,3,2,2,1,1]++[5,3]).Perm [11,9,7,5,4,3,2,2,1] ∨ ShortTurn ([9,8,6,4,3,2,2,1,1]++[5,3]) [11,9,7,5,4,3,2,2,1] :=
  Or.inr (by decide +kernel)

theorem route48x206 : Reach 38 [8,5,4,4,2,2,2,2] := by
  have H0 := Route.step (v:=[9,7,5,4,2,1]) (y:=[5,4]) (Route.start 9)
    routeAtom441x54 routeMove48x98 (by decide +kernel)
  have H1 := Route.step (v:=[9,8,6,4,3,2,2,1,1]) (y:=[8,5,4]) H0
    routeAtom332x8 routeMove48x99 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,3,2,2,1]) (y:=[8,5,4,4,2,2]) H1
    routeAtom53x422 routeMove48x100 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,5,4,4,2,2,2,2]) H2
    routeAtom31x22 routeMove48x49 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove48x101 : ([6,5,3,2,2,1]++[3,3,3]).Perm [9,8,6,2,2,1] ∨ ShortTurn ([6,5,3,2,2,1]++[3,3,3]) [9,8,6,2,2,1] :=
  Or.inr (by decide +kernel)

theorem routeMove48x102 : ([9,8,6,2,2,1]++[4,3,1]).Perm [9,8,6,4,3,2,2,1,1] ∨ ShortTurn ([9,8,6,2,2,1]++[4,3,1]) [9,8,6,4,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

theorem route48x207 : Reach 38 [9,4,4,4,2,2,2,2] := by
  have H0 := Route.step (v:=[9,8,6,2,2,1]) (y:=[9]) (Route.start 9)
    routeAtom333x9 routeMove48x101 (by decide +kernel)
  have H1 := Route.step (v:=[9,8,6,4,3,2,2,1,1]) (y:=[9,4,4]) H0
    routeAtom431x44 routeMove48x102 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,3,2,2,1]) (y:=[9,4,4,4,2,2]) H1
    routeAtom53x422 routeMove48x100 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,4,4,4,2,2,2,2]) H2
    routeAtom31x22 routeMove48x49 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x208 : Reach 38 [9,6,4,2,2,2,2,2] := by
  have H0 := Route.step (v:=[9,8,6,2,2,1]) (y:=[9]) (Route.start 9)
    routeAtom333x9 routeMove48x101 (by decide +kernel)
  have H1 := Route.step (v:=[9,8,6,4,3,2,2,1,1]) (y:=[9,6,2]) H0
    routeAtom431x62 routeMove48x102 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,3,2,2,1]) (y:=[9,6,4,2,2,2]) H1
    routeAtom53x422 routeMove48x100 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,6,4,2,2,2,2,2]) H2
    routeAtom31x22 routeMove48x49 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove48x103 : ([6,4,3,2,1,1]++[5,3]).Perm [8,6,5,3,2,1] ∨ ShortTurn ([6,4,3,2,1,1]++[5,3]) [8,6,5,3,2,1] :=
  Or.inr (by decide +kernel)

theorem routeMove48x104 : ([8,6,5,3,2,1]++[4,4]).Perm [8,7,6,5,3,2,1,1] ∨ ShortTurn ([8,6,5,3,2,1]++[4,4]) [8,7,6,5,3,2,1,1] :=
  Or.inr (by decide +kernel)

theorem routeMove48x105 : ([8,7,6,5,3,2,1,1]++[4,3,2]).Perm [11,9,7,5,4,3,2,1] ∨ ShortTurn ([8,7,6,5,3,2,1,1]++[4,3,2]) [11,9,7,5,4,3,2,1] :=
  Or.inr (by decide +kernel)

theorem route48x209 : Reach 38 [7,6,4,4,4,2,2,2] := by
  have H0 := Route.step (v:=[8,6,5,3,2,1]) (y:=[4,2,2]) (Route.start 7)
    routeAtom53x422 routeMove48x103 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,5,3,2,1,1]) (y:=[4,4,4,2,2]) H0
    routeAtom44x44 routeMove48x104 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,3,2,1]) (y:=[7,4,4,4,2,2,2]) H1
    routeAtom432x72 routeMove48x105 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[7,6,4,4,4,2,2,2]) H2
    routeAtom321x6 routeMove48x96 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove48x106 : ([9,7,4,2,1,1]++[3,3,2]).Perm [9,7,4,3,3,2,2,1,1] ∨ ShortTurn ([9,7,4,2,1,1]++[3,3,2]) [9,7,4,3,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

theorem routeMove48x107 : ([9,7,4,3,3,2,2,1,1]++[5,3]).Perm [11,9,7,4,3,2,2,1,1] ∨ ShortTurn ([9,7,4,3,3,2,2,1,1]++[5,3]) [11,9,7,4,3,2,2,1,1] :=
  Or.inr (by decide +kernel)

theorem route48x210 : Reach 38 [8,8,4,4,2,2,2,2] := by
  have H0 := Route.step (v:=[9,7,4,2,1,1]) (y:=[8]) (Route.start 6)
    routeAtom332x8 routeMove48x61 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,4,3,3,2,2,1,1]) (y:=[8,8]) H0
    routeAtom332x8 routeMove48x106 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,3,2,2,1,1]) (y:=[8,8,4,2,2]) H1
    routeAtom53x422 routeMove48x107 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,8,4,4,2,2,2,2]) H2
    routeAtom53x422 routeMove48x11 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove48x108 : ([6,4,2,2,1,1]++[3,3,3]).Perm [6,4,3,3,3,2,2,1,1] ∨ ShortTurn ([6,4,2,2,1,1]++[3,3,3]) [6,4,3,3,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

theorem routeMove48x109 : ([6,4,3,3,3,2,2,1,1]++[4,4]).Perm [11,9,7,4,1,1] ∨ ShortTurn ([6,4,3,3,3,2,2,1,1]++[4,4]) [11,9,7,4,1,1] :=
  Or.inr (by decide +kernel)

theorem routeMove48x110 : ([11,9,7,4,1,1]++[5,3]).Perm [11,9,7,5,4,3,1,1] ∨ ShortTurn ([11,9,7,4,1,1]++[5,3]) [11,9,7,5,4,3,1,1] :=
  Or.inl (by decide +kernel)

theorem routeMove48x111 : ([11,9,7,5,4,3,1,1]++[3,2,2]).Perm [11,9,7,5,4,3,3,2,2,1,1] ∨ ShortTurn ([11,9,7,5,4,3,1,1]++[3,2,2]) [11,9,7,5,4,3,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

theorem route48x211 : Reach 38 [9,5,4,4,4,2,2,2] := by
  have H0 := Route.step (v:=[6,4,3,3,3,2,2,1,1]) (y:=[9]) (Route.start 6)
    routeAtom333x9 routeMove48x108 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1,1]) (y:=[9,4,4]) H0
    routeAtom44x44 routeMove48x109 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,3,1,1]) (y:=[9,4,4,4,2,2]) H1
    routeAtom53x422 routeMove48x110 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,5,4,4,4,2,2,2]) H2
    routeAtom322x52 routeMove48x111 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x212 : Reach 38 [6,6,5,4,4,4,2,2] := by
  have H0 := Route.step (v:=[5,4,4,3,3,2,1,1]) (y:=[4,4]) (Route.start 5)
    routeAtom431x44 routeMove48x64 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,3,1]) (y:=[6,4,4,2]) H0
    routeAtom332x62 routeMove48x65 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,3,3,1,1]) (y:=[6,5,4,4,4,2]) H1
    routeAtom531x54 routeMove48x66 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[6,6,5,4,4,4,2,2]) H2
    routeAtom422x62 routeMove48x67 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x213 : Reach 38 [6,6,6,5,4,2,2,2] := by
  have H0 := Route.step (v:=[5,4,4,3,3,2,1,1]) (y:=[6,2]) (Route.start 5)
    routeAtom431x62 routeMove48x64 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,3,1]) (y:=[6,6,2,2]) H0
    routeAtom332x62 routeMove48x65 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,3,3,1,1]) (y:=[6,6,5,4,2,2]) H1
    routeAtom531x54 routeMove48x66 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[6,6,6,5,4,2,2,2]) H2
    routeAtom422x62 routeMove48x67 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x214 : Reach 38 [6,6,6,6,3,2,2,2] := by
  have H0 := Route.step (v:=[5,4,4,3,3,2,1,1]) (y:=[6,2]) (Route.start 5)
    routeAtom431x62 routeMove48x64 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,3,1]) (y:=[6,6,2,2]) H0
    routeAtom332x62 routeMove48x65 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,3,3,1,1]) (y:=[6,6,6,3,2,2]) H1
    routeAtom531x63 routeMove48x66 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[6,6,6,6,3,2,2,2]) H2
    routeAtom422x62 routeMove48x67 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove48x112 : ([5,4,3,2,1]++[4,3,2]).Perm [8,7,5,3,1] ∨ ShortTurn ([5,4,3,2,1]++[4,3,2]) [8,7,5,3,1] :=
  Or.inr (by decide +kernel)

theorem routeMove48x113 : ([8,7,5,3,1]++[4,3,1]).Perm [8,6,6,4,3,2,2,1] ∨ ShortTurn ([8,7,5,3,1]++[4,3,1]) [8,6,6,4,3,2,2,1] :=
  Or.inr (by decide +kernel)

theorem routeMove48x114 : ([8,6,6,4,3,2,2,1]++[4,3,1]).Perm [11,9,7,5,3,3,1,1] ∨ ShortTurn ([8,6,6,4,3,2,2,1]++[4,3,1]) [11,9,7,5,3,3,1,1] :=
  Or.inr (by decide +kernel)

theorem route48x215 : Reach 38 [7,4,4,4,4,4,4,2] := by
  have H0 := Route.step (v:=[8,7,5,3,1]) (y:=[7,2]) (Route.start 5)
    routeAtom432x72 routeMove48x112 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,4,3,2,2,1]) (y:=[7,4,4,2]) H0
    routeAtom431x44 routeMove48x113 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,3,3,1,1]) (y:=[7,4,4,4,4,2]) H1
    routeAtom431x44 routeMove48x114 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[7,4,4,4,4,4,4,2]) H2
    routeAtom422x44 routeMove48x67 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x216 : Reach 38 [7,6,6,6,2,2,2,2] := by
  have H0 := Route.step (v:=[8,7,5,3,1]) (y:=[7,2]) (Route.start 5)
    routeAtom432x72 routeMove48x112 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,4,3,2,2,1]) (y:=[7,6,2,2]) H0
    routeAtom431x62 routeMove48x113 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,3,3,1,1]) (y:=[7,6,6,2,2,2]) H1
    routeAtom431x62 routeMove48x114 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[7,6,6,6,2,2,2,2]) H2
    routeAtom422x62 routeMove48x67 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x217 : Reach 38 [8,4,4,4,4,4,4,1] := by
  have H0 := Route.step (v:=[7,6,5,4,1]) (y:=[4,4]) (Route.start 5)
    routeAtom44x44 routeMove48x75 (by decide +kernel)
  have H1 := Route.step (v:=[7,6,5,5,4,2,1,1]) (y:=[4,4,4,4]) H0
    routeAtom521x44 routeMove48x76 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,2,1]) (y:=[8,4,4,4,4]) H1
    routeAtom332x8 routeMove48x77 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1]) (y:=[8,4,4,4,4,4,4]) H2
    routeAtom332x44 routeMove48x16 (by decide +kernel)
  have H4 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,4,4,4,4,4,4,1]) H3
    routeAtom1x1 routeMove48x17 (by decide +kernel)
  exact Route.reach H4 (by decide)

theorem route48x218 : Reach 38 [8,6,5,4,4,2,2,2] := by
  have H0 := Route.step (v:=[5,5,4,3,3,2,1,1]) (y:=[5,4]) (Route.start 5)
    routeAtom531x54 routeMove48x78 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,3,2]) (y:=[8,5,4]) H0
    routeAtom332x8 routeMove48x79 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,3,2,2,1,1]) (y:=[8,6,5,4,2]) H1
    routeAtom4211x62 routeMove48x80 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,6,5,4,4,2,2,2]) H2
    routeAtom53x422 routeMove48x11 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x219 : Reach 38 [8,6,6,4,3,2,2,2] := by
  have H0 := Route.step (v:=[5,5,4,3,3,2,1,1]) (y:=[6,3]) (Route.start 5)
    routeAtom531x63 routeMove48x78 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,3,2]) (y:=[8,6,3]) H0
    routeAtom332x8 routeMove48x79 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,3,2,2,1,1]) (y:=[8,6,6,3,2]) H1
    routeAtom4211x62 routeMove48x80 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,6,6,4,3,2,2,2]) H2
    routeAtom53x422 routeMove48x11 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x220 : Reach 38 [8,6,6,4,4,2,2,1] := by
  have H0 := Route.step (v:=[8,7,5,2,1]) (y:=[8]) (Route.start 5)
    routeAtom332x8 routeMove48x30 (by decide +kernel)
  have H1 := Route.step (v:=[7,6,5,5,3,2,2,1]) (y:=[8,4,4]) H0
    routeAtom44x44 routeMove48x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,2,1]) (y:=[8,6,4,4,2]) H1
    routeAtom431x62 routeMove48x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1]) (y:=[8,6,6,4,4,2,2]) H2
    routeAtom332x62 routeMove48x16 (by decide +kernel)
  have H4 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,6,6,4,4,2,2,1]) H3
    routeAtom1x1 routeMove48x17 (by decide +kernel)
  exact Route.reach H4 (by decide)

theorem route48x221 : Reach 38 [8,6,6,5,2,2,2,2] := by
  have H0 := Route.step (v:=[5,4,4,3,3,2,1,1]) (y:=[6,2]) (Route.start 5)
    routeAtom431x62 routeMove48x64 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,3,1]) (y:=[8,6,2]) H0
    routeAtom332x8 routeMove48x65 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,3,3,1,1]) (y:=[8,6,5,2,2,2]) H1
    routeAtom531x522 routeMove48x66 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,6,6,5,2,2,2,2]) H2
    routeAtom422x62 routeMove48x67 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x222 : Reach 38 [8,6,6,6,2,2,2,1] := by
  have H0 := Route.step (v:=[5,4,4,3,3,2,1,1]) (y:=[6,2]) (Route.start 5)
    routeAtom431x62 routeMove48x64 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,3,1]) (y:=[8,6,2]) H0
    routeAtom332x8 routeMove48x65 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,3,3,1,1]) (y:=[8,6,6,2,2,1]) H1
    routeAtom531x621 routeMove48x66 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,6,6,6,2,2,2,1]) H2
    routeAtom422x62 routeMove48x67 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x223 : Reach 38 [8,7,4,4,4,2,2,2] := by
  have H0 := Route.step (v:=[5,4,3,3,3,3,2,1]) (y:=[7,2]) (Route.start 5)
    routeAtom333x72 routeMove48x86 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,3,2]) (y:=[7,4,4,2]) H0
    routeAtom521x44 routeMove48x87 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,3,2,2,1,1]) (y:=[8,7,4,4,2]) H1
    routeAtom4211x8 routeMove48x80 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,7,4,4,4,2,2,2]) H2
    routeAtom53x422 routeMove48x11 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x224 : Reach 38 [8,8,5,4,2,2,2,2] := by
  have H0 := Route.step (v:=[5,5,4,3,3,2,1,1]) (y:=[5,4]) (Route.start 5)
    routeAtom531x54 routeMove48x78 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,3,2]) (y:=[8,5,4]) H0
    routeAtom332x8 routeMove48x79 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,3,2,2,1,1]) (y:=[8,8,5,4]) H1
    routeAtom4211x8 routeMove48x80 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,8,5,4,2,2,2,2]) H2
    routeAtom53x2222 routeMove48x11 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x225 : Reach 38 [8,8,6,3,2,2,2,2] := by
  have H0 := Route.step (v:=[5,5,4,3,3,2,1,1]) (y:=[6,3]) (Route.start 5)
    routeAtom531x63 routeMove48x78 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,3,2]) (y:=[8,6,3]) H0
    routeAtom332x8 routeMove48x79 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,3,2,2,1,1]) (y:=[8,8,6,3]) H1
    routeAtom4211x8 routeMove48x80 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,8,6,3,2,2,2,2]) H2
    routeAtom53x2222 routeMove48x11 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove48x115 : ([8,7,5,2,1]++[4,3,1]).Perm [8,7,5,4,3,2,1,1] ∨ ShortTurn ([8,7,5,2,1]++[4,3,1]) [8,7,5,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

theorem routeMove48x116 : ([8,7,5,4,3,2,1,1]++[3,3,2]).Perm [11,9,7,4,3,2,2,1] ∨ ShortTurn ([8,7,5,4,3,2,1,1]++[3,3,2]) [11,9,7,4,3,2,2,1] :=
  Or.inr (by decide +kernel)

theorem routeMove48x117 : ([11,9,7,4,3,2,2,1]++[5,3]).Perm [11,9,7,5,4,3,3,2,2,1] ∨ ShortTurn ([11,9,7,4,3,2,2,1]++[5,3]) [11,9,7,5,4,3,3,2,2,1] :=
  Or.inl (by decide +kernel)

theorem route48x226 : Reach 38 [8,8,6,4,2,2,2,1] := by
  have H0 := Route.step (v:=[8,7,5,2,1]) (y:=[8]) (Route.start 5)
    routeAtom332x8 routeMove48x30 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,5,4,3,2,1,1]) (y:=[8,6,2]) H0
    routeAtom431x62 routeMove48x115 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,3,2,2,1]) (y:=[8,8,6,2]) H1
    routeAtom332x8 routeMove48x116 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1]) (y:=[8,8,6,4,2,2,2]) H2
    routeAtom53x422 routeMove48x117 (by decide +kernel)
  have H4 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,8,6,4,2,2,2,1]) H3
    routeAtom1x1 routeMove48x17 (by decide +kernel)
  exact Route.reach H4 (by decide)

theorem route48x227 : Reach 38 [9,4,4,4,4,4,2,2] := by
  have H0 := Route.step (v:=[5,4,3,3,3,3,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove48x86 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,3,2]) (y:=[9,4,4]) H0
    routeAtom521x44 routeMove48x87 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,3,2,2,1,1]) (y:=[9,4,4,4,4]) H1
    routeAtom4211x44 routeMove48x80 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,4,4,4,4,4,2,2]) H2
    routeAtom53x422 routeMove48x11 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove48x118 : ([8,6,5,4,3,3,2,1]++[6,2,1]).Perm [11,9,7,5,4,3,1,1] ∨ ShortTurn ([8,6,5,4,3,3,2,1]++[6,2,1]) [11,9,7,5,4,3,1,1] :=
  Or.inr (by decide +kernel)

theorem route48x228 : Reach 38 [9,5,5,5,3,2,2,2] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove48x33 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,3,3,2,1]) (y:=[9,5,3]) H0
    routeAtom431x53 routeMove48x34 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,3,1,1]) (y:=[9,5,5,3,2,2]) H1
    routeAtom621x522 routeMove48x118 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,5,5,5,3,2,2,2]) H2
    routeAtom322x52 routeMove48x111 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x229 : Reach 38 [9,5,5,5,3,3,2,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove48x33 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,3,3,2,1]) (y:=[9,5,3]) H0
    routeAtom431x53 routeMove48x34 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,3,1,1]) (y:=[9,5,5,3,3,1]) H1
    routeAtom621x531 routeMove48x118 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,5,5,5,3,3,2,1]) H2
    routeAtom322x52 routeMove48x111 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x230 : Reach 38 [9,6,4,4,4,2,2,2] := by
  have H0 := Route.step (v:=[5,4,3,3,3,3,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove48x86 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,3,2]) (y:=[9,4,4]) H0
    routeAtom521x44 routeMove48x87 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,3,2,2,1,1]) (y:=[9,6,4,4,2]) H1
    routeAtom4211x62 routeMove48x80 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,6,4,4,4,2,2,2]) H2
    routeAtom53x422 routeMove48x11 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x231 : Reach 38 [9,6,6,4,2,2,2,2] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove48x33 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,3,3,2,1]) (y:=[9,6,2]) H0
    routeAtom431x62 routeMove48x34 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,2,1,1]) (y:=[9,6,4,2,2,2]) H1
    routeAtom521x422 routeMove48x35 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,6,6,4,2,2,2,2]) H2
    routeAtom332x62 routeMove48x29 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x232 : Reach 38 [9,8,4,4,2,2,2,2] := by
  have H0 := Route.step (v:=[5,4,3,3,3,3,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove48x86 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,3,2]) (y:=[9,4,4]) H0
    routeAtom521x44 routeMove48x87 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,3,2,2,1,1]) (y:=[9,8,4,4]) H1
    routeAtom4211x8 routeMove48x80 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,8,4,4,2,2,2,2]) H2
    routeAtom53x2222 routeMove48x11 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x233 : Reach 38 [9,8,5,3,2,2,2,2] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove48x33 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,4,4,2,1,1]) (y:=[9,5,2,2]) H0
    routeAtom441x522 routeMove48x36 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,3,3,2,1]) (y:=[9,8,5,2,2]) H1
    routeAtom332x8 routeMove48x37 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,8,5,3,2,2,2,2]) H2
    routeAtom421x322 routeMove48x38 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x234 : Reach 38 [9,8,6,2,2,2,2,2] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove48x33 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,3,3,2,1]) (y:=[9,6,2]) H0
    routeAtom431x62 routeMove48x34 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,2,1,1]) (y:=[9,6,2,2,2,2,2]) H1
    routeAtom521x2222 routeMove48x35 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,8,6,2,2,2,2,2]) H2
    routeAtom332x8 routeMove48x29 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x235 : Reach 38 [9,9,5,2,2,2,2,2] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove48x33 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove48x39 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,3,3,2,1]) (y:=[9,9,5,2]) H1
    routeAtom421x52 routeMove48x40 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,9,5,2,2,2,2,2]) H2
    routeAtom521x2222 routeMove48x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x236 : Reach 38 [9,9,5,5,2,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove48x33 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove48x39 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,3,3,2,1]) (y:=[9,9,5,2]) H1
    routeAtom421x52 routeMove48x40 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,9,5,5,2,1,1,1]) H2
    routeAtom521x5111 routeMove48x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x237 : Reach 38 [9,9,6,2,2,2,2,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove48x33 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove48x39 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,3,3,2,1]) (y:=[9,9,6,1]) H1
    routeAtom421x61 routeMove48x40 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,9,6,2,2,2,2,1]) H2
    routeAtom521x2222 routeMove48x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x238 : Reach 38 [9,9,6,3,2,2,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove48x33 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove48x39 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,3,3,2,1]) (y:=[9,9,6,1]) H1
    routeAtom421x61 routeMove48x40 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,9,6,3,2,2,1,1]) H2
    routeAtom521x3221 routeMove48x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x239 : Reach 38 [9,9,6,3,3,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove48x33 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove48x39 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,3,3,2,1]) (y:=[9,9,6,1]) H1
    routeAtom421x61 routeMove48x40 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,9,6,3,3,1,1,1]) H2
    routeAtom521x3311 routeMove48x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x240 : Reach 38 [9,9,6,4,2,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove48x33 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove48x39 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,3,3,2,1]) (y:=[9,9,6,1]) H1
    routeAtom421x61 routeMove48x40 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,9,6,4,2,1,1,1]) H2
    routeAtom521x4211 routeMove48x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x241 : Reach 38 [9,9,6,5,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove48x33 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove48x39 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,3,3,2,1]) (y:=[9,9,6,1]) H1
    routeAtom421x61 routeMove48x40 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,9,6,5,1,1,1,1]) H2
    routeAtom521x5111 routeMove48x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x242 : Reach 38 [4,2,2,2,2,2,2,2,2] := by
  have H0 := Route.step (v:=[9,8,6,5,4,3,1]) (y:=[2,2,2,2]) (Route.start 18)
    routeAtom62x2222 routeMove48x88 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,2,2,1]) (y:=[4,2,2,2,2,2,2]) H0
    routeAtom3221x422 routeMove48x89 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[4,2,2,2,2,2,2,2,2]) H1
    routeAtom31x22 routeMove48x49 (by decide +kernel)
  exact Route.reach H2 (by decide)

theorem routeMove48x119 : ([7,5,4,3,2,1,1]++[6,2]).Perm [9,7,5,4,3,2,1] ∨ ShortTurn ([7,5,4,3,2,1,1]++[6,2]) [9,7,5,4,3,2,1] :=
  Or.inr (by decide +kernel)

theorem routeMove48x120 : ([9,7,5,4,3,2,1]++[3,3,2,1]).Perm [11,9,7,4,3,2,2,1,1] ∨ ShortTurn ([9,7,5,4,3,2,1]++[3,3,2,1]) [11,9,7,4,3,2,2,1,1] :=
  Or.inr (by decide +kernel)

theorem route48x243 : Reach 38 [7,4,2,2,2,2,2,2,2] := by
  have H0 := Route.step (v:=[9,7,5,4,3,2,1]) (y:=[2,2,2,2]) (Route.start 13)
    routeAtom62x2222 routeMove48x119 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,3,2,2,1,1]) (y:=[7,2,2,2,2,2]) H0
    routeAtom3321x72 routeMove48x120 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[7,4,2,2,2,2,2,2,2]) H1
    routeAtom53x422 routeMove48x11 (by decide +kernel)
  exact Route.reach H2 (by decide)

theorem route48x244 : Reach 38 [4,4,4,4,2,2,2,2,2] := by
  have H0 := Route.step (v:=[6,5,5,4,4,3,2,1]) (y:=[4,2,2]) (Route.start 12)
    routeAtom53x422 routeMove48x42 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,3,1]) (y:=[4,4,2,2,2]) H0
    routeAtom321x42 routeMove48x43 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,3,3,1,1]) (y:=[4,4,4,4,2,2,2]) H1
    routeAtom431x44 routeMove48x44 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[4,4,4,4,2,2,2,2,2]) H2
    routeAtom22x22 routeMove48x45 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x245 : Reach 38 [8,4,2,2,2,2,2,2,2] := by
  have H0 := Route.step (v:=[9,8,6,4,2,1]) (y:=[8]) (Route.start 12)
    routeAtom332x8 routeMove48x46 (by decide +kernel)
  have H1 := Route.step (v:=[9,8,6,5,4,3,2,1]) (y:=[8,4,2,2]) H0
    routeAtom53x422 routeMove48x47 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,3,2,2,1]) (y:=[8,4,2,2,2,2,2]) H1
    routeAtom321x222 routeMove48x48 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,4,2,2,2,2,2,2,2]) H2
    routeAtom31x22 routeMove48x49 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x246 : Reach 38 [9,8,2,2,1,1,1,1,1] := by
  have H0 := Route.step (v:=[9,8,7,4,2,1]) (y:=[9]) (Route.start 12)
    routeAtom333x9 routeMove48x18 (by decide +kernel)
  have H1 := Route.step (v:=[9,8,7,4,3,3,2,2,1]) (y:=[9,8]) H0
    routeAtom332x8 routeMove48x50 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,3,3,2,1]) (y:=[9,8,2,2,1,1]) H1
    routeAtom51x2211 routeMove48x51 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,8,2,2,1,1,1,1,1]) H2
    routeAtom21x111 routeMove48x21 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x247 : Reach 38 [5,4,4,4,4,2,2,2,2] := by
  have H0 := Route.step (v:=[6,5,4,4,3,2,2,1]) (y:=[4,4]) (Route.start 9)
    routeAtom44x44 routeMove48x93 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,2,1]) (y:=[5,4,4,2]) H0
    routeAtom331x52 routeMove48x94 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,3,2,1]) (y:=[5,4,4,4,2,2,2]) H1
    routeAtom53x422 routeMove48x95 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[5,4,4,4,4,2,2,2,2]) H2
    routeAtom321x42 routeMove48x96 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x248 : Reach 38 [6,5,4,4,2,2,2,2,2] := by
  have H0 := Route.step (v:=[6,5,4,4,3,2,2,1]) (y:=[4,4]) (Route.start 9)
    routeAtom44x44 routeMove48x93 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,2,1]) (y:=[5,4,4,2]) H0
    routeAtom331x52 routeMove48x94 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,3,2,1]) (y:=[5,4,4,2,2,2,2,2]) H1
    routeAtom53x2222 routeMove48x95 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[6,5,4,4,2,2,2,2,2]) H2
    routeAtom321x6 routeMove48x96 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x249 : Reach 38 [7,4,4,4,2,2,2,2,2] := by
  have H0 := Route.step (v:=[6,5,4,3,3,2,2,1,1]) (y:=[4,4]) (Route.start 9)
    routeAtom431x44 routeMove48x90 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,2,1]) (y:=[4,4,4,2,2]) H0
    routeAtom44x422 routeMove48x91 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,3,2,2,1]) (y:=[7,4,4,4,2,2,2]) H1
    routeAtom432x72 routeMove48x97 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[7,4,4,4,2,2,2,2,2]) H2
    routeAtom31x22 routeMove48x49 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x250 : Reach 38 [7,6,4,2,2,2,2,2,2] := by
  have H0 := Route.step (v:=[6,5,4,3,3,2,2,1,1]) (y:=[6,2]) (Route.start 9)
    routeAtom431x62 routeMove48x90 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,2,1]) (y:=[6,4,2,2,2]) H0
    routeAtom44x422 routeMove48x91 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,3,2,2,1]) (y:=[7,6,4,2,2,2,2]) H1
    routeAtom432x72 routeMove48x97 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[7,6,4,2,2,2,2,2,2]) H2
    routeAtom31x22 routeMove48x49 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x251 : Reach 38 [8,5,4,2,2,2,2,2,2] := by
  have H0 := Route.step (v:=[9,7,5,4,2,1]) (y:=[5,4]) (Route.start 9)
    routeAtom441x54 routeMove48x98 (by decide +kernel)
  have H1 := Route.step (v:=[9,8,6,4,3,2,2,1,1]) (y:=[8,5,4]) H0
    routeAtom332x8 routeMove48x99 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,3,2,2,1]) (y:=[8,5,4,2,2,2,2]) H1
    routeAtom53x2222 routeMove48x100 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,5,4,2,2,2,2,2,2]) H2
    routeAtom31x22 routeMove48x49 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove48x121 : ([6,4,2,2,1,1]++[4,2,2]).Perm [9,7,3,3,1,1] ∨ ShortTurn ([6,4,2,2,1,1]++[4,2,2]) [9,7,3,3,1,1] :=
  Or.inr (by decide +kernel)

theorem routeMove48x122 : ([9,7,3,3,1,1]++[5,3]).Perm [8,6,6,3,3,2,2,1,1] ∨ ShortTurn ([9,7,3,3,1,1]++[5,3]) [8,6,6,3,3,2,2,1,1] :=
  Or.inr (by decide +kernel)

theorem routeMove48x123 : ([8,6,6,3,3,2,2,1,1]++[4,4]).Perm [11,9,7,5,3,3,1,1] ∨ ShortTurn ([8,6,6,3,3,2,2,1,1]++[4,4]) [11,9,7,5,3,3,1,1] :=
  Or.inr (by decide +kernel)

theorem route48x252 : Reach 38 [4,4,4,4,4,4,4,2,2] := by
  have H0 := Route.step (v:=[9,7,3,3,1,1]) (y:=[4,4]) (Route.start 6)
    routeAtom422x44 routeMove48x121 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,3,3,2,2,1,1]) (y:=[4,4,4,2,2]) H0
    routeAtom53x422 routeMove48x122 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,3,3,1,1]) (y:=[4,4,4,4,4,2,2]) H1
    routeAtom44x44 routeMove48x123 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[4,4,4,4,4,4,4,2,2]) H2
    routeAtom422x44 routeMove48x67 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x253 : Reach 38 [8,4,4,4,4,2,2,2,2] := by
  have H0 := Route.step (v:=[9,7,4,2,1,1]) (y:=[8]) (Route.start 6)
    routeAtom332x8 routeMove48x61 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,4,3,3,2,2,1,1]) (y:=[8,4,4]) H0
    routeAtom332x44 routeMove48x106 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,3,2,2,1,1]) (y:=[8,4,4,4,2,2]) H1
    routeAtom53x422 routeMove48x107 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,4,4,4,4,2,2,2,2]) H2
    routeAtom53x422 routeMove48x11 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x254 : Reach 38 [8,8,4,2,2,2,2,2,2] := by
  have H0 := Route.step (v:=[9,7,4,2,1,1]) (y:=[8]) (Route.start 6)
    routeAtom332x8 routeMove48x61 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,4,3,3,2,2,1,1]) (y:=[8,8]) H0
    routeAtom332x8 routeMove48x106 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,3,2,2,1,1]) (y:=[8,8,4,2,2]) H1
    routeAtom53x422 routeMove48x107 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,8,4,2,2,2,2,2,2]) H2
    routeAtom53x2222 routeMove48x11 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x255 : Reach 38 [9,5,4,4,2,2,2,2,2] := by
  have H0 := Route.step (v:=[6,4,3,3,3,2,2,1,1]) (y:=[9]) (Route.start 6)
    routeAtom333x9 routeMove48x108 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1,1]) (y:=[9,4,4]) H0
    routeAtom44x44 routeMove48x109 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,3,1,1]) (y:=[9,4,4,2,2,2,2]) H1
    routeAtom53x2222 routeMove48x110 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,5,4,4,2,2,2,2,2]) H2
    routeAtom322x52 routeMove48x111 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x256 : Reach 38 [6,6,6,5,2,2,2,2,2] := by
  have H0 := Route.step (v:=[5,4,4,3,3,2,1,1]) (y:=[6,2]) (Route.start 5)
    routeAtom431x62 routeMove48x64 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,3,1]) (y:=[6,6,2,2]) H0
    routeAtom332x62 routeMove48x65 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,3,3,1,1]) (y:=[6,6,5,2,2,2,2]) H1
    routeAtom531x522 routeMove48x66 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[6,6,6,5,2,2,2,2,2]) H2
    routeAtom422x62 routeMove48x67 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x257 : Reach 38 [6,6,6,6,2,2,2,2,1] := by
  have H0 := Route.step (v:=[5,4,4,3,3,2,1,1]) (y:=[6,2]) (Route.start 5)
    routeAtom431x62 routeMove48x64 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,3,1]) (y:=[6,6,2,2]) H0
    routeAtom332x62 routeMove48x65 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,3,3,1,1]) (y:=[6,6,6,2,2,2,1]) H1
    routeAtom531x621 routeMove48x66 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[6,6,6,6,2,2,2,2,1]) H2
    routeAtom422x62 routeMove48x67 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x258 : Reach 38 [8,6,6,3,2,2,2,2,2] := by
  have H0 := Route.step (v:=[5,5,4,3,3,2,1,1]) (y:=[6,3]) (Route.start 5)
    routeAtom531x63 routeMove48x78 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,3,2]) (y:=[8,6,3]) H0
    routeAtom332x8 routeMove48x79 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,3,2,2,1,1]) (y:=[8,6,6,3,2]) H1
    routeAtom4211x62 routeMove48x80 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,6,6,3,2,2,2,2,2]) H2
    routeAtom53x2222 routeMove48x11 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x259 : Reach 38 [8,8,5,2,2,2,2,2,2] := by
  have H0 := Route.step (v:=[5,5,4,3,3,2,1,1]) (y:=[5,2,2]) (Route.start 5)
    routeAtom531x522 routeMove48x78 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,3,2]) (y:=[8,5,2,2]) H0
    routeAtom332x8 routeMove48x79 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,3,2,2,1,1]) (y:=[8,8,5,2,2]) H1
    routeAtom4211x8 routeMove48x80 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,8,5,2,2,2,2,2,2]) H2
    routeAtom53x2222 routeMove48x11 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x260 : Reach 38 [8,8,6,2,2,2,2,2,1] := by
  have H0 := Route.step (v:=[8,7,5,2,1]) (y:=[8]) (Route.start 5)
    routeAtom332x8 routeMove48x30 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,5,4,3,2,1,1]) (y:=[8,6,2]) H0
    routeAtom431x62 routeMove48x115 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,3,2,2,1]) (y:=[8,8,6,2]) H1
    routeAtom332x8 routeMove48x116 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1]) (y:=[8,8,6,2,2,2,2,2]) H2
    routeAtom53x2222 routeMove48x117 (by decide +kernel)
  have H4 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,8,6,2,2,2,2,2,1]) H3
    routeAtom1x1 routeMove48x17 (by decide +kernel)
  exact Route.reach H4 (by decide)

theorem route48x261 : Reach 38 [9,6,6,2,2,2,2,2,2] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove48x33 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,3,3,2,1]) (y:=[9,6,2]) H0
    routeAtom431x62 routeMove48x34 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,2,1,1]) (y:=[9,6,2,2,2,2,2]) H1
    routeAtom521x2222 routeMove48x35 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,6,6,2,2,2,2,2,2]) H2
    routeAtom332x62 routeMove48x29 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x262 : Reach 38 [9,8,4,2,2,2,2,2,2] := by
  have H0 := Route.step (v:=[5,4,3,3,3,3,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove48x86 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,3,2]) (y:=[9,4,2,2]) H0
    routeAtom521x422 routeMove48x87 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,3,2,2,1,1]) (y:=[9,8,4,2,2]) H1
    routeAtom4211x8 routeMove48x80 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,8,4,2,2,2,2,2,2]) H2
    routeAtom53x2222 routeMove48x11 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x263 : Reach 38 [9,9,5,5,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove48x33 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove48x39 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,3,3,2,1]) (y:=[9,9,5,1,1]) H1
    routeAtom421x511 routeMove48x40 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,9,5,5,1,1,1,1,1]) H2
    routeAtom521x5111 routeMove48x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x264 : Reach 38 [9,9,6,2,2,2,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove48x33 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove48x39 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,3,3,2,1]) (y:=[9,9,6,1]) H1
    routeAtom421x61 routeMove48x40 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,9,6,2,2,2,1,1,1]) H2
    routeAtom521x22211 routeMove48x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x265 : Reach 38 [9,9,6,4,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove48x33 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove48x39 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,3,3,2,1]) (y:=[9,9,6,1]) H1
    routeAtom421x61 routeMove48x40 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,9,6,4,1,1,1,1,1]) H2
    routeAtom521x41111 routeMove48x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x266 : Reach 38 [2,2,2,2,2,2,2,2,2,2] := by
  have H0 := Route.step (v:=[9,8,6,5,4,3,1]) (y:=[2,2,2,2]) (Route.start 18)
    routeAtom62x2222 routeMove48x88 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,5,4,3,2,2,1]) (y:=[2,2,2,2,2,2,2,2]) H0
    routeAtom3221x2222 routeMove48x89 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[2,2,2,2,2,2,2,2,2,2]) H1
    routeAtom31x22 routeMove48x49 (by decide +kernel)
  exact Route.reach H2 (by decide)

theorem route48x267 : Reach 38 [7,2,2,2,2,2,2,2,2,2] := by
  have H0 := Route.step (v:=[9,7,5,4,3,2,1]) (y:=[2,2,2,2]) (Route.start 13)
    routeAtom62x2222 routeMove48x119 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,3,2,2,1,1]) (y:=[7,2,2,2,2,2]) H0
    routeAtom3321x72 routeMove48x120 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[7,2,2,2,2,2,2,2,2,2]) H1
    routeAtom53x2222 routeMove48x11 (by decide +kernel)
  exact Route.reach H2 (by decide)

theorem route48x268 : Reach 38 [8,2,2,2,2,2,2,2,2,2] := by
  have H0 := Route.step (v:=[9,8,6,4,2,1]) (y:=[8]) (Route.start 12)
    routeAtom332x8 routeMove48x46 (by decide +kernel)
  have H1 := Route.step (v:=[9,8,6,5,4,3,2,1]) (y:=[8,2,2,2,2]) H0
    routeAtom53x2222 routeMove48x47 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,3,2,2,1]) (y:=[8,2,2,2,2,2,2,2]) H1
    routeAtom321x222 routeMove48x48 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,2,2,2,2,2,2,2,2,2]) H2
    routeAtom31x22 routeMove48x49 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x269 : Reach 38 [8,5,2,2,2,2,2,2,2,2] := by
  have H0 := Route.step (v:=[9,7,5,4,2,1]) (y:=[5,2,2]) (Route.start 9)
    routeAtom441x522 routeMove48x98 (by decide +kernel)
  have H1 := Route.step (v:=[9,8,6,4,3,2,2,1,1]) (y:=[8,5,2,2]) H0
    routeAtom332x8 routeMove48x99 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,3,2,2,1]) (y:=[8,5,2,2,2,2,2,2]) H1
    routeAtom53x2222 routeMove48x100 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,5,2,2,2,2,2,2,2,2]) H2
    routeAtom31x22 routeMove48x49 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x270 : Reach 38 [8,8,2,2,2,2,2,2,2,2] := by
  have H0 := Route.step (v:=[9,7,4,2,1,1]) (y:=[8]) (Route.start 6)
    routeAtom332x8 routeMove48x61 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,4,3,3,2,2,1,1]) (y:=[8,8]) H0
    routeAtom332x8 routeMove48x106 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,3,2,2,1,1]) (y:=[8,8,2,2,2,2]) H1
    routeAtom53x2222 routeMove48x107 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[8,8,2,2,2,2,2,2,2,2]) H2
    routeAtom53x2222 routeMove48x11 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x271 : Reach 38 [9,5,4,2,2,2,2,2,2,2] := by
  have H0 := Route.step (v:=[6,4,3,3,3,2,2,1,1]) (y:=[9]) (Route.start 6)
    routeAtom333x9 routeMove48x108 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1,1]) (y:=[9,4,2,2]) H0
    routeAtom44x422 routeMove48x109 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,3,1,1]) (y:=[9,4,2,2,2,2,2,2]) H1
    routeAtom53x2222 routeMove48x110 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,5,4,2,2,2,2,2,2,2]) H2
    routeAtom322x52 routeMove48x111 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x272 : Reach 38 [9,8,2,2,2,2,2,2,2,2] := by
  have H0 := Route.step (v:=[5,4,3,3,3,3,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove48x86 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,3,2]) (y:=[9,2,2,2,2]) H0
    routeAtom521x2222 routeMove48x87 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,3,2,2,1,1]) (y:=[9,8,2,2,2,2]) H1
    routeAtom4211x8 routeMove48x80 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,8,2,2,2,2,2,2,2,2]) H2
    routeAtom53x2222 routeMove48x11 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route48x273 : Reach 38 [9,5,2,2,2,2,2,2,2,2,2] := by
  have H0 := Route.step (v:=[6,4,3,3,3,2,2,1,1]) (y:=[9]) (Route.start 6)
    routeAtom333x9 routeMove48x108 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1,1]) (y:=[9,2,2,2,2]) H0
    routeAtom44x2222 routeMove48x109 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,5,4,3,1,1]) (y:=[9,2,2,2,2,2,2,2,2]) H1
    routeAtom53x2222 routeMove48x110 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,5,4,3,3,2,2,1,1]) (y:=[9,5,2,2,2,2,2,2,2,2,2]) H2
    routeAtom322x52 routeMove48x111 (by decide +kernel)
  exact Route.reach H3 (by decide)

def routeTable48Part2 : List (List ℕ) := [
  [9,8,3,2,1,1,1,1],
  [4,4,4,4,4,4,4,1],
  [5,4,4,4,4,4,2,2],
  [6,5,4,4,4,2,2,2],
  [7,4,4,4,4,2,2,2],
  [7,6,4,4,2,2,2,2],
  [8,5,4,4,2,2,2,2],
  [9,4,4,4,2,2,2,2],
  [9,6,4,2,2,2,2,2],
  [7,6,4,4,4,2,2,2],
  [8,8,4,4,2,2,2,2],
  [9,5,4,4,4,2,2,2],
  [6,6,5,4,4,4,2,2],
  [6,6,6,5,4,2,2,2],
  [6,6,6,6,3,2,2,2],
  [7,4,4,4,4,4,4,2],
  [7,6,6,6,2,2,2,2],
  [8,4,4,4,4,4,4,1],
  [8,6,5,4,4,2,2,2],
  [8,6,6,4,3,2,2,2],
  [8,6,6,4,4,2,2,1],
  [8,6,6,5,2,2,2,2],
  [8,6,6,6,2,2,2,1],
  [8,7,4,4,4,2,2,2],
  [8,8,5,4,2,2,2,2],
  [8,8,6,3,2,2,2,2],
  [8,8,6,4,2,2,2,1],
  [9,4,4,4,4,4,2,2],
  [9,5,5,5,3,2,2,2],
  [9,5,5,5,3,3,2,1],
  [9,6,4,4,4,2,2,2],
  [9,6,6,4,2,2,2,2],
  [9,8,4,4,2,2,2,2],
  [9,8,5,3,2,2,2,2],
  [9,8,6,2,2,2,2,2],
  [9,9,5,2,2,2,2,2],
  [9,9,5,5,2,1,1,1],
  [9,9,6,2,2,2,2,1],
  [9,9,6,3,2,2,1,1],
  [9,9,6,3,3,1,1,1],
  [9,9,6,4,2,1,1,1],
  [9,9,6,5,1,1,1,1],
  [4,2,2,2,2,2,2,2,2],
  [7,4,2,2,2,2,2,2,2],
  [4,4,4,4,2,2,2,2,2],
  [8,4,2,2,2,2,2,2,2],
  [9,8,2,2,1,1,1,1,1],
  [5,4,4,4,4,2,2,2,2],
  [6,5,4,4,2,2,2,2,2],
  [7,4,4,4,2,2,2,2,2],
  [7,6,4,2,2,2,2,2,2],
  [8,5,4,2,2,2,2,2,2],
  [4,4,4,4,4,4,4,2,2],
  [8,4,4,4,4,2,2,2,2],
  [8,8,4,2,2,2,2,2,2],
  [9,5,4,4,2,2,2,2,2],
  [6,6,6,5,2,2,2,2,2],
  [6,6,6,6,2,2,2,2,1],
  [8,6,6,3,2,2,2,2,2],
  [8,8,5,2,2,2,2,2,2],
  [8,8,6,2,2,2,2,2,1],
  [9,6,6,2,2,2,2,2,2],
  [9,8,4,2,2,2,2,2,2],
  [9,9,5,5,1,1,1,1,1],
  [9,9,6,2,2,2,1,1,1],
  [9,9,6,4,1,1,1,1,1],
  [2,2,2,2,2,2,2,2,2,2],
  [7,2,2,2,2,2,2,2,2,2],
  [8,2,2,2,2,2,2,2,2,2],
  [8,5,2,2,2,2,2,2,2,2],
  [8,8,2,2,2,2,2,2,2,2],
  [9,5,4,2,2,2,2,2,2,2],
  [9,8,2,2,2,2,2,2,2,2],
  [9,5,2,2,2,2,2,2,2,2,2]]

theorem routeTable48Part2_valid : ∀ w ∈ routeTable48Part2, Reach 38 w := by
  simp only [routeTable48Part2,List.forall_mem_cons]
  exact ⟨route48x200,
    route48x201,
    route48x202,
    route48x203,
    route48x204,
    route48x205,
    route48x206,
    route48x207,
    route48x208,
    route48x209,
    route48x210,
    route48x211,
    route48x212,
    route48x213,
    route48x214,
    route48x215,
    route48x216,
    route48x217,
    route48x218,
    route48x219,
    route48x220,
    route48x221,
    route48x222,
    route48x223,
    route48x224,
    route48x225,
    route48x226,
    route48x227,
    route48x228,
    route48x229,
    route48x230,
    route48x231,
    route48x232,
    route48x233,
    route48x234,
    route48x235,
    route48x236,
    route48x237,
    route48x238,
    route48x239,
    route48x240,
    route48x241,
    route48x242,
    route48x243,
    route48x244,
    route48x245,
    route48x246,
    route48x247,
    route48x248,
    route48x249,
    route48x250,
    route48x251,
    route48x252,
    route48x253,
    route48x254,
    route48x255,
    route48x256,
    route48x257,
    route48x258,
    route48x259,
    route48x260,
    route48x261,
    route48x262,
    route48x263,
    route48x264,
    route48x265,
    route48x266,
    route48x267,
    route48x268,
    route48x269,
    route48x270,
    route48x271,
    route48x272,
    route48x273,by simp⟩

#print axioms routeTable48Part2_valid
end
end KiwiLean.S0047.FiniteCore
