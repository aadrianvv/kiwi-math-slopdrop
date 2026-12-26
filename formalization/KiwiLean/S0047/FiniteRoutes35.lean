import KiwiLean.S0047.FiniteRouteAtoms27
import KiwiLean.S0047.FiniteRouteAtoms30

/-! Column patterns restored from earlier source degrees at degree 35. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem routeMove35x0 : ([9,7,5,3,3,2,2,1,1]++[1]).Perm [10,7,5,3,3,2,2,1,1] ∨ ShortTurn ([9,7,5,3,3,2,2,1,1]++[1]) [10,7,5,3,3,2,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove35x1 : ([10,7,5,3,3,2,2,1,1]++[1]).Perm [10,7,5,3,3,2,2,1,1,1] ∨ ShortTurn ([10,7,5,3,3,2,2,1,1]++[1]) [10,7,5,3,3,2,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route35x0 : Reach 25 [1,1] := by
  have H0 := Route.step (v:=[10,7,5,3,3,2,2,1,1]) (y:=[1]) (Route.start 23)
    routeAtom1x1 routeMove35x0 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[1,1]) H0
    routeAtom1x1 routeMove35x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove35x2 : ([8,6,5,3,3,2,1,1]++[2,1]).Perm [10,7,5,3,3,2,1,1] ∨ ShortTurn ([8,6,5,3,3,2,1,1]++[2,1]) [10,7,5,3,3,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove35x3 : ([10,7,5,3,3,2,1,1]++[2,1]).Perm [10,7,5,3,3,2,2,1,1,1] ∨ ShortTurn ([10,7,5,3,3,2,1,1]++[2,1]) [10,7,5,3,3,2,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route35x1 : Reach 25 [3,3] := by
  have H0 := Route.step (v:=[10,7,5,3,3,2,1,1]) (y:=[3]) (Route.start 19)
    routeAtom21x3 routeMove35x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[3,3]) H0
    routeAtom21x3 routeMove35x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove35x4 : ([7,5,4,3,2,1,1]++[3,2,1]).Perm [10,7,5,3,2,1,1] ∨ ShortTurn ([7,5,4,3,2,1,1]++[3,2,1]) [10,7,5,3,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove35x5 : ([10,7,5,3,2,1,1]++[3,2,1]).Perm [10,7,5,3,3,2,2,1,1,1] ∨ ShortTurn ([10,7,5,3,2,1,1]++[3,2,1]) [10,7,5,3,3,2,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route35x2 : Reach 25 [6,6] := by
  have H0 := Route.step (v:=[10,7,5,3,2,1,1]) (y:=[6]) (Route.start 13)
    routeAtom321x6 routeMove35x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[6,6]) H0
    routeAtom321x6 routeMove35x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove35x6 : ([7,4,2,2,1,1,1]++[3,3,3]).Perm [10,7,5,2,1,1,1] ∨ ShortTurn ([7,4,2,2,1,1,1]++[3,3,3]) [10,7,5,2,1,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove35x7 : ([10,7,5,2,1,1,1]++[3,3,2]).Perm [10,7,5,3,3,2,2,1,1,1] ∨ ShortTurn ([10,7,5,2,1,1,1]++[3,3,2]) [10,7,5,3,3,2,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route35x3 : Reach 25 [9,8] := by
  have H0 := Route.step (v:=[10,7,5,2,1,1,1]) (y:=[9]) (Route.start 8)
    routeAtom333x9 routeMove35x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[9,8]) H0
    routeAtom332x8 routeMove35x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route35x4 : Reach 25 [3,2,1] := by
  have H0 := Route.step (v:=[10,7,5,3,3,2,1,1]) (y:=[3]) (Route.start 19)
    routeAtom21x3 routeMove35x2 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[3,2,1]) H0
    routeAtom21x21 routeMove35x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route35x5 : Reach 25 [6,4,2] := by
  have H0 := Route.step (v:=[10,7,5,3,2,1,1]) (y:=[6]) (Route.start 13)
    routeAtom321x6 routeMove35x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[6,4,2]) H0
    routeAtom321x42 routeMove35x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route35x6 : Reach 25 [6,5,1] := by
  have H0 := Route.step (v:=[10,7,5,3,2,1,1]) (y:=[6]) (Route.start 13)
    routeAtom321x6 routeMove35x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[6,5,1]) H0
    routeAtom321x51 routeMove35x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove35x8 : ([7,5,3,2,2,1,1]++[4,3,1]).Perm [10,7,5,3,2,1,1] ∨ ShortTurn ([7,5,3,2,2,1,1]++[4,3,1]) [10,7,5,3,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem route35x7 : Reach 25 [6,4,4] := by
  have H0 := Route.step (v:=[10,7,5,3,2,1,1]) (y:=[4,4]) (Route.start 11)
    routeAtom431x44 routeMove35x8 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[6,4,4]) H0
    routeAtom321x6 routeMove35x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route35x8 : Reach 25 [6,5,3] := by
  have H0 := Route.step (v:=[10,7,5,3,2,1,1]) (y:=[5,3]) (Route.start 11)
    routeAtom431x53 routeMove35x8 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[6,5,3]) H0
    routeAtom321x6 routeMove35x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove35x9 : ([7,5,2,2,2,1,1]++[3,2,1]).Perm [10,7,3,2,2,1,1] ∨ ShortTurn ([7,5,2,2,2,1,1]++[3,2,1]) [10,7,3,2,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove35x10 : ([10,7,3,2,2,1,1]++[5,3,1]).Perm [10,7,5,3,3,2,2,1,1,1] ∨ ShortTurn ([10,7,3,2,2,1,1]++[5,3,1]) [10,7,5,3,3,2,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route35x9 : Reach 25 [6,5,4] := by
  have H0 := Route.step (v:=[10,7,3,2,2,1,1]) (y:=[6]) (Route.start 10)
    routeAtom321x6 routeMove35x9 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[6,5,4]) H0
    routeAtom531x54 routeMove35x10 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route35x10 : Reach 25 [8,6,3] := by
  have H0 := Route.step (v:=[10,7,5,2,1,1,1]) (y:=[6,3]) (Route.start 8)
    routeAtom333x63 routeMove35x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[8,6,3]) H0
    routeAtom332x8 routeMove35x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route35x11 : Reach 25 [8,7,2] := by
  have H0 := Route.step (v:=[10,7,5,2,1,1,1]) (y:=[7,2]) (Route.start 8)
    routeAtom333x72 routeMove35x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[8,7,2]) H0
    routeAtom332x8 routeMove35x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route35x12 : Reach 25 [9,4,4] := by
  have H0 := Route.step (v:=[10,7,5,2,1,1,1]) (y:=[9]) (Route.start 8)
    routeAtom333x9 routeMove35x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[9,4,4]) H0
    routeAtom332x44 routeMove35x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route35x13 : Reach 25 [9,5,3] := by
  have H0 := Route.step (v:=[10,7,5,2,1,1,1]) (y:=[9]) (Route.start 8)
    routeAtom333x9 routeMove35x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[9,5,3]) H0
    routeAtom332x53 routeMove35x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route35x14 : Reach 25 [9,6,2] := by
  have H0 := Route.step (v:=[10,7,5,2,1,1,1]) (y:=[9]) (Route.start 8)
    routeAtom333x9 routeMove35x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[9,6,2]) H0
    routeAtom332x62 routeMove35x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route35x15 : Reach 25 [9,7,1] := by
  have H0 := Route.step (v:=[10,7,5,2,1,1,1]) (y:=[9]) (Route.start 8)
    routeAtom333x9 routeMove35x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[9,7,1]) H0
    routeAtom332x71 routeMove35x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove35x11 : ([8,6,4,3,2,2,1,1]++[3,1]).Perm [10,7,5,3,2,2,1,1] ∨ ShortTurn ([8,6,4,3,2,2,1,1]++[3,1]) [10,7,5,3,2,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove35x12 : ([10,7,5,3,2,2,1,1]++[3,1]).Perm [10,7,5,3,3,2,2,1,1,1] ∨ ShortTurn ([10,7,5,3,2,2,1,1]++[3,1]) [10,7,5,3,3,2,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route35x16 : Reach 25 [2,2,2,2] := by
  have H0 := Route.step (v:=[10,7,5,3,2,2,1,1]) (y:=[2,2]) (Route.start 17)
    routeAtom31x22 routeMove35x11 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[2,2,2,2]) H0
    routeAtom31x22 routeMove35x12 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route35x17 : Reach 25 [4,4,2,2] := by
  have H0 := Route.step (v:=[10,7,5,3,2,1,1]) (y:=[4,2]) (Route.start 13)
    routeAtom321x42 routeMove35x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[4,4,2,2]) H0
    routeAtom321x42 routeMove35x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route35x18 : Reach 25 [5,4,2,1] := by
  have H0 := Route.step (v:=[10,7,5,3,2,1,1]) (y:=[4,2]) (Route.start 13)
    routeAtom321x42 routeMove35x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[5,4,2,1]) H0
    routeAtom321x51 routeMove35x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route35x19 : Reach 25 [6,2,2,2] := by
  have H0 := Route.step (v:=[10,7,5,3,2,1,1]) (y:=[6]) (Route.start 13)
    routeAtom321x6 routeMove35x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[6,2,2,2]) H0
    routeAtom321x222 routeMove35x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route35x20 : Reach 25 [4,4,4,2] := by
  have H0 := Route.step (v:=[10,7,5,3,2,1,1]) (y:=[4,4]) (Route.start 11)
    routeAtom431x44 routeMove35x8 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[4,4,4,2]) H0
    routeAtom321x42 routeMove35x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove35x13 : ([7,5,3,2,2,1,1]++[3,3,1]).Perm [10,7,5,2,2,1,1] ∨ ShortTurn ([7,5,3,2,2,1,1]++[3,3,1]) [10,7,5,2,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove35x14 : ([10,7,5,2,2,1,1]++[3,3,1]).Perm [10,7,5,3,3,2,2,1,1,1] ∨ ShortTurn ([10,7,5,2,2,1,1]++[3,3,1]) [10,7,5,3,3,2,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route35x21 : Reach 25 [5,4,3,2] := by
  have H0 := Route.step (v:=[10,7,5,2,2,1,1]) (y:=[4,3]) (Route.start 11)
    routeAtom331x43 routeMove35x13 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[5,4,3,2]) H0
    routeAtom331x52 routeMove35x14 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route35x22 : Reach 25 [5,4,4,1] := by
  have H0 := Route.step (v:=[10,7,5,3,2,1,1]) (y:=[4,4]) (Route.start 11)
    routeAtom431x44 routeMove35x8 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[5,4,4,1]) H0
    routeAtom321x51 routeMove35x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route35x23 : Reach 25 [5,5,2,2] := by
  have H0 := Route.step (v:=[10,7,5,2,2,1,1]) (y:=[5,2]) (Route.start 11)
    routeAtom331x52 routeMove35x13 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[5,5,2,2]) H0
    routeAtom331x52 routeMove35x14 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route35x24 : Reach 25 [5,5,3,1] := by
  have H0 := Route.step (v:=[10,7,5,3,2,1,1]) (y:=[5,3]) (Route.start 11)
    routeAtom431x53 routeMove35x8 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[5,5,3,1]) H0
    routeAtom321x51 routeMove35x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route35x25 : Reach 25 [6,4,3,1] := by
  have H0 := Route.step (v:=[10,7,5,2,2,1,1]) (y:=[4,3]) (Route.start 11)
    routeAtom331x43 routeMove35x13 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[6,4,3,1]) H0
    routeAtom331x61 routeMove35x14 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove35x15 : ([7,5,2,2,2,1,1]++[4,2,1]).Perm [10,7,3,3,2,1,1] ∨ ShortTurn ([7,5,2,2,2,1,1]++[4,2,1]) [10,7,3,3,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove35x16 : ([10,7,3,3,2,1,1]++[5,2,1]).Perm [10,7,5,3,3,2,2,1,1,1] ∨ ShortTurn ([10,7,3,3,2,1,1]++[5,2,1]) [10,7,5,3,3,2,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route35x26 : Reach 25 [4,4,4,3] := by
  have H0 := Route.step (v:=[10,7,3,3,2,1,1]) (y:=[4,3]) (Route.start 10)
    routeAtom421x43 routeMove35x15 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[4,4,4,3]) H0
    routeAtom521x44 routeMove35x16 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route35x27 : Reach 25 [5,4,4,2] := by
  have H0 := Route.step (v:=[10,7,3,3,2,1,1]) (y:=[5,2]) (Route.start 10)
    routeAtom421x52 routeMove35x15 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[5,4,4,2]) H0
    routeAtom521x44 routeMove35x16 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route35x28 : Reach 25 [5,5,3,2] := by
  have H0 := Route.step (v:=[10,7,3,3,2,1,1]) (y:=[5,2]) (Route.start 10)
    routeAtom421x52 routeMove35x15 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[5,5,3,2]) H0
    routeAtom521x53 routeMove35x16 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route35x29 : Reach 25 [5,5,4,1] := by
  have H0 := Route.step (v:=[10,7,3,2,2,1,1]) (y:=[5,1]) (Route.start 10)
    routeAtom321x51 routeMove35x9 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[5,5,4,1]) H0
    routeAtom531x54 routeMove35x10 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route35x30 : Reach 25 [6,5,2,2] := by
  have H0 := Route.step (v:=[10,7,3,2,2,1,1]) (y:=[6]) (Route.start 10)
    routeAtom321x6 routeMove35x9 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[6,5,2,2]) H0
    routeAtom531x522 routeMove35x10 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove35x17 : ([6,5,3,2,2,1]++[3,3,1,1]).Perm [10,7,5,2,2,1] ∨ ShortTurn ([6,5,3,2,2,1]++[3,3,1,1]) [10,7,5,2,2,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove35x18 : ([10,7,5,2,2,1]++[3,3,1,1]).Perm [10,7,5,3,3,2,2,1,1,1] ∨ ShortTurn ([10,7,5,2,2,1]++[3,3,1,1]) [10,7,5,3,3,2,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route35x31 : Reach 25 [4,4,4,4] := by
  have H0 := Route.step (v:=[10,7,5,2,2,1]) (y:=[4,4]) (Route.start 9)
    routeAtom3311x44 routeMove35x17 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[4,4,4,4]) H0
    routeAtom3311x44 routeMove35x18 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route35x32 : Reach 25 [5,4,4,3] := by
  have H0 := Route.step (v:=[10,7,5,2,2,1]) (y:=[4,4]) (Route.start 9)
    routeAtom3311x44 routeMove35x17 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[5,4,4,3]) H0
    routeAtom3311x53 routeMove35x18 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove35x19 : ([6,5,3,2,2,1]++[4,3,1,1]).Perm [10,7,5,3,2,1] ∨ ShortTurn ([6,5,3,2,2,1]++[4,3,1,1]) [10,7,5,3,2,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove35x20 : ([10,7,5,3,2,1]++[3,2,1,1]).Perm [10,7,5,3,3,2,2,1,1,1] ∨ ShortTurn ([10,7,5,3,2,1]++[3,2,1,1]) [10,7,5,3,3,2,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route35x33 : Reach 25 [5,5,4,2] := by
  have H0 := Route.step (v:=[10,7,5,3,2,1]) (y:=[5,4]) (Route.start 9)
    routeAtom4311x54 routeMove35x19 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[5,5,4,2]) H0
    routeAtom3211x52 routeMove35x20 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route35x34 : Reach 25 [7,4,3,2] := by
  have H0 := Route.step (v:=[10,7,5,3,2,1]) (y:=[7,2]) (Route.start 9)
    routeAtom4311x72 routeMove35x19 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[7,4,3,2]) H0
    routeAtom3211x43 routeMove35x20 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route35x35 : Reach 25 [7,5,2,2] := by
  have H0 := Route.step (v:=[10,7,5,3,2,1]) (y:=[7,2]) (Route.start 9)
    routeAtom4311x72 routeMove35x19 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[7,5,2,2]) H0
    routeAtom3211x52 routeMove35x20 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route35x36 : Reach 25 [7,6,2,1] := by
  have H0 := Route.step (v:=[10,7,5,3,2,1]) (y:=[7,2]) (Route.start 9)
    routeAtom4311x72 routeMove35x19 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[7,6,2,1]) H0
    routeAtom3211x61 routeMove35x20 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route35x37 : Reach 25 [8,4,3,1] := by
  have H0 := Route.step (v:=[10,7,5,3,2,1]) (y:=[8,1]) (Route.start 9)
    routeAtom4311x81 routeMove35x19 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[8,4,3,1]) H0
    routeAtom3211x43 routeMove35x20 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route35x38 : Reach 25 [8,5,2,1] := by
  have H0 := Route.step (v:=[10,7,5,3,2,1]) (y:=[8,1]) (Route.start 9)
    routeAtom4311x81 routeMove35x19 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[8,5,2,1]) H0
    routeAtom3211x52 routeMove35x20 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove35x21 : ([7,4,2,2,1,1,1]++[5,2,2]).Perm [10,7,3,3,2,1,1] ∨ ShortTurn ([7,4,2,2,1,1,1]++[5,2,2]) [10,7,3,3,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem route35x39 : Reach 25 [5,4,4,4] := by
  have H0 := Route.step (v:=[10,7,3,3,2,1,1]) (y:=[5,4]) (Route.start 8)
    routeAtom522x54 routeMove35x21 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[5,4,4,4]) H0
    routeAtom521x44 routeMove35x16 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route35x40 : Reach 25 [5,5,4,3] := by
  have H0 := Route.step (v:=[10,7,3,3,2,1,1]) (y:=[5,4]) (Route.start 8)
    routeAtom522x54 routeMove35x21 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[5,5,4,3]) H0
    routeAtom521x53 routeMove35x16 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route35x41 : Reach 25 [7,4,4,2] := by
  have H0 := Route.step (v:=[10,7,5,2,1,1,1]) (y:=[7,2]) (Route.start 8)
    routeAtom333x72 routeMove35x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[7,4,4,2]) H0
    routeAtom332x44 routeMove35x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route35x42 : Reach 25 [7,5,3,2] := by
  have H0 := Route.step (v:=[10,7,5,2,1,1,1]) (y:=[7,2]) (Route.start 8)
    routeAtom333x72 routeMove35x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[7,5,3,2]) H0
    routeAtom332x53 routeMove35x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route35x43 : Reach 25 [7,6,2,2] := by
  have H0 := Route.step (v:=[10,7,5,2,1,1,1]) (y:=[7,2]) (Route.start 8)
    routeAtom333x72 routeMove35x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[7,6,2,2]) H0
    routeAtom332x62 routeMove35x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route35x44 : Reach 25 [7,6,3,1] := by
  have H0 := Route.step (v:=[10,7,5,2,1,1,1]) (y:=[6,3]) (Route.start 8)
    routeAtom333x63 routeMove35x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[7,6,3,1]) H0
    routeAtom332x71 routeMove35x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route35x45 : Reach 25 [7,7,2,1] := by
  have H0 := Route.step (v:=[10,7,5,2,1,1,1]) (y:=[7,2]) (Route.start 8)
    routeAtom333x72 routeMove35x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[7,7,2,1]) H0
    routeAtom332x71 routeMove35x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route35x46 : Reach 25 [8,4,4,1] := by
  have H0 := Route.step (v:=[10,7,5,2,1,1,1]) (y:=[4,4,1]) (Route.start 8)
    routeAtom333x441 routeMove35x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[8,4,4,1]) H0
    routeAtom332x8 routeMove35x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route35x47 : Reach 25 [8,5,2,2] := by
  have H0 := Route.step (v:=[10,7,5,2,1,1,1]) (y:=[5,2,2]) (Route.start 8)
    routeAtom333x522 routeMove35x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[8,5,2,2]) H0
    routeAtom332x8 routeMove35x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route35x48 : Reach 25 [9,4,2,2] := by
  have H0 := Route.step (v:=[10,7,5,2,1,1,1]) (y:=[9]) (Route.start 8)
    routeAtom333x9 routeMove35x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[9,4,2,2]) H0
    routeAtom332x422 routeMove35x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route35x49 : Reach 25 [9,4,3,1] := by
  have H0 := Route.step (v:=[10,7,5,2,1,1,1]) (y:=[9]) (Route.start 8)
    routeAtom333x9 routeMove35x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[9,4,3,1]) H0
    routeAtom332x431 routeMove35x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route35x50 : Reach 25 [9,5,2,1] := by
  have H0 := Route.step (v:=[10,7,5,2,1,1,1]) (y:=[9]) (Route.start 8)
    routeAtom333x9 routeMove35x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[9,5,2,1]) H0
    routeAtom332x521 routeMove35x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove35x22 : ([6,4,3,2,1,1]++[3,3,2,1]).Perm [10,7,5,2,1,1] ∨ ShortTurn ([6,4,3,2,1,1]++[3,3,2,1]) [10,7,5,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove35x23 : ([10,7,5,2,1,1]++[3,3,2,1]).Perm [10,7,5,3,3,2,2,1,1,1] ∨ ShortTurn ([10,7,5,2,1,1]++[3,3,2,1]) [10,7,5,3,3,2,2,1,1,1] :=
  Or.inl (by decide +kernel)

private theorem route35x51 : Reach 25 [5,5,4,4] := by
  have H0 := Route.step (v:=[10,7,5,2,1,1]) (y:=[5,4]) (Route.start 7)
    routeAtom3321x54 routeMove35x22 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[5,5,4,4]) H0
    routeAtom3321x54 routeMove35x23 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route35x52 : Reach 25 [7,5,4,2] := by
  have H0 := Route.step (v:=[10,7,5,2,1,1]) (y:=[5,4]) (Route.start 7)
    routeAtom3321x54 routeMove35x22 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[7,5,4,2]) H0
    routeAtom3321x72 routeMove35x23 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route35x53 : Reach 25 [7,6,3,2] := by
  have H0 := Route.step (v:=[10,7,5,2,1,1]) (y:=[6,3]) (Route.start 7)
    routeAtom3321x63 routeMove35x22 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[7,6,3,2]) H0
    routeAtom3321x72 routeMove35x23 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route35x54 : Reach 25 [7,7,2,2] := by
  have H0 := Route.step (v:=[10,7,5,2,1,1]) (y:=[7,2]) (Route.start 7)
    routeAtom3321x72 routeMove35x22 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[7,7,2,2]) H0
    routeAtom3321x72 routeMove35x23 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route35x55 : Reach 25 [8,5,4,1] := by
  have H0 := Route.step (v:=[10,7,5,2,1,1]) (y:=[5,4]) (Route.start 7)
    routeAtom3321x54 routeMove35x22 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[8,5,4,1]) H0
    routeAtom3321x81 routeMove35x23 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove35x24 : ([6,4,2,2,1,1]++[3,3,3]).Perm [9,7,5,2,1,1] ∨ ShortTurn ([6,4,2,2,1,1]++[3,3,3]) [9,7,5,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove35x25 : ([9,7,5,2,1,1]++[3,3,2,1]).Perm [10,7,5,3,3,2,2,1,1] ∨ ShortTurn ([9,7,5,2,1,1]++[3,3,2,1]) [10,7,5,3,3,2,2,1,1] :=
  Or.inr (by decide +kernel)

private theorem route35x56 : Reach 25 [9,5,4,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[9]) (Route.start 6)
    routeAtom333x9 routeMove35x24 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1]) (y:=[9,5,4]) H0
    routeAtom3321x54 routeMove35x25 (by decide +kernel)
  have H2 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[9,5,4,1]) H1
    routeAtom1x1 routeMove35x1 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route35x57 : Reach 25 [9,6,3,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1,1]) (y:=[9]) (Route.start 6)
    routeAtom333x9 routeMove35x24 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1]) (y:=[9,6,3]) H0
    routeAtom3321x63 routeMove35x25 (by decide +kernel)
  have H2 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[9,6,3,1]) H1
    routeAtom1x1 routeMove35x1 (by decide +kernel)
  exact Route.reach H2 (by decide)

private theorem route35x58 : Reach 25 [5,2,2,2,1] := by
  have H0 := Route.step (v:=[10,7,5,3,2,1,1]) (y:=[5,1]) (Route.start 13)
    routeAtom321x51 routeMove35x4 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[5,2,2,2,1]) H0
    routeAtom321x222 routeMove35x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route35x59 : Reach 25 [5,3,2,2,2] := by
  have H0 := Route.step (v:=[10,7,5,2,2,1,1]) (y:=[5,2]) (Route.start 11)
    routeAtom331x52 routeMove35x13 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[5,3,2,2,2]) H0
    routeAtom331x322 routeMove35x14 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route35x60 : Reach 25 [5,4,2,2,2] := by
  have H0 := Route.step (v:=[10,7,3,3,2,1,1]) (y:=[5,2]) (Route.start 10)
    routeAtom421x52 routeMove35x15 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[5,4,2,2,2]) H0
    routeAtom521x422 routeMove35x16 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route35x61 : Reach 25 [7,3,2,2,2] := by
  have H0 := Route.step (v:=[10,7,5,3,2,1]) (y:=[7,2]) (Route.start 9)
    routeAtom4311x72 routeMove35x19 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[7,3,2,2,2]) H0
    routeAtom3211x322 routeMove35x20 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route35x62 : Reach 25 [7,4,2,2,1] := by
  have H0 := Route.step (v:=[10,7,5,3,2,1]) (y:=[7,2]) (Route.start 9)
    routeAtom4311x72 routeMove35x19 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[7,4,2,2,1]) H0
    routeAtom3211x421 routeMove35x20 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route35x63 : Reach 25 [7,4,2,2,2] := by
  have H0 := Route.step (v:=[10,7,5,2,1,1,1]) (y:=[7,2]) (Route.start 8)
    routeAtom333x72 routeMove35x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[7,4,2,2,2]) H0
    routeAtom332x422 routeMove35x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route35x64 : Reach 25 [8,3,2,2,2] := by
  have H0 := Route.step (v:=[10,7,5,2,1,1,1]) (y:=[3,2,2,2]) (Route.start 8)
    routeAtom333x3222 routeMove35x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[8,3,2,2,2]) H0
    routeAtom332x8 routeMove35x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route35x65 : Reach 25 [8,4,2,2,1] := by
  have H0 := Route.step (v:=[10,7,5,2,1,1,1]) (y:=[4,2,2,1]) (Route.start 8)
    routeAtom333x4221 routeMove35x6 (by decide +kernel)
  have H1 := Route.step (v:=[10,7,5,3,3,2,2,1,1,1]) (y:=[8,4,2,2,1]) H0
    routeAtom332x8 routeMove35x7 (by decide +kernel)
  exact Route.reach H1 (by decide)

def routeTable35 : List (List ℕ) := [
  [1,1],
  [3,3],
  [6,6],
  [9,8],
  [3,2,1],
  [6,4,2],
  [6,5,1],
  [6,4,4],
  [6,5,3],
  [6,5,4],
  [8,6,3],
  [8,7,2],
  [9,4,4],
  [9,5,3],
  [9,6,2],
  [9,7,1],
  [2,2,2,2],
  [4,4,2,2],
  [5,4,2,1],
  [6,2,2,2],
  [4,4,4,2],
  [5,4,3,2],
  [5,4,4,1],
  [5,5,2,2],
  [5,5,3,1],
  [6,4,3,1],
  [4,4,4,3],
  [5,4,4,2],
  [5,5,3,2],
  [5,5,4,1],
  [6,5,2,2],
  [4,4,4,4],
  [5,4,4,3],
  [5,5,4,2],
  [7,4,3,2],
  [7,5,2,2],
  [7,6,2,1],
  [8,4,3,1],
  [8,5,2,1],
  [5,4,4,4],
  [5,5,4,3],
  [7,4,4,2],
  [7,5,3,2],
  [7,6,2,2],
  [7,6,3,1],
  [7,7,2,1],
  [8,4,4,1],
  [8,5,2,2],
  [9,4,2,2],
  [9,4,3,1],
  [9,5,2,1],
  [5,5,4,4],
  [7,5,4,2],
  [7,6,3,2],
  [7,7,2,2],
  [8,5,4,1],
  [9,5,4,1],
  [9,6,3,1],
  [5,2,2,2,1],
  [5,3,2,2,2],
  [5,4,2,2,2],
  [7,3,2,2,2],
  [7,4,2,2,1],
  [7,4,2,2,2],
  [8,3,2,2,2],
  [8,4,2,2,1]]

theorem routeTable35_valid : ∀ w ∈ routeTable35, Reach 25 w := by
  simp only [routeTable35,List.forall_mem_cons]
  exact ⟨route35x0,
    route35x1,
    route35x2,
    route35x3,
    route35x4,
    route35x5,
    route35x6,
    route35x7,
    route35x8,
    route35x9,
    route35x10,
    route35x11,
    route35x12,
    route35x13,
    route35x14,
    route35x15,
    route35x16,
    route35x17,
    route35x18,
    route35x19,
    route35x20,
    route35x21,
    route35x22,
    route35x23,
    route35x24,
    route35x25,
    route35x26,
    route35x27,
    route35x28,
    route35x29,
    route35x30,
    route35x31,
    route35x32,
    route35x33,
    route35x34,
    route35x35,
    route35x36,
    route35x37,
    route35x38,
    route35x39,
    route35x40,
    route35x41,
    route35x42,
    route35x43,
    route35x44,
    route35x45,
    route35x46,
    route35x47,
    route35x48,
    route35x49,
    route35x50,
    route35x51,
    route35x52,
    route35x53,
    route35x54,
    route35x55,
    route35x56,
    route35x57,
    route35x58,
    route35x59,
    route35x60,
    route35x61,
    route35x62,
    route35x63,
    route35x64,
    route35x65,by simp⟩

#print axioms routeTable35_valid
end
end KiwiLean.S0047.FiniteCore
