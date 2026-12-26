import KiwiLean.S0047.FiniteRouteAtoms27

/-! Column patterns restored from earlier source degrees at degree 28. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

private theorem routeMove28x0 : ([5,4,3,2,1]++[4,3]).Perm [7,6,5,3,1] ∨ ShortTurn ([5,4,3,2,1]++[4,3]) [7,6,5,3,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove28x1 : ([7,6,5,3,1]++[4,2]).Perm [7,6,5,4,3,2,1] ∨ ShortTurn ([7,6,5,3,1]++[4,2]) [7,6,5,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem route28x0 : Reach 18 [4,3,3,3] := by
  have H0 := Route.step (v:=[7,6,5,3,1]) (y:=[4,3]) (Route.start 5)
    routeAtom43x43 routeMove28x0 (by decide +kernel)
  have H1 := Route.step (v:=[7,6,5,4,3,2,1]) (y:=[4,3,3,3]) H0
    routeAtom42x33 routeMove28x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove28x2 : ([5,4,3,2,1]++[4,4]).Perm [7,6,5,4,1] ∨ ShortTurn ([5,4,3,2,1]++[4,4]) [7,6,5,4,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove28x3 : ([7,6,5,4,1]++[3,2]).Perm [7,6,5,4,3,2,1] ∨ ShortTurn ([7,6,5,4,1]++[3,2]) [7,6,5,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem route28x1 : Reach 18 [4,4,3,2] := by
  have H0 := Route.step (v:=[7,6,5,4,1]) (y:=[4,4]) (Route.start 5)
    routeAtom44x44 routeMove28x2 (by decide +kernel)
  have H1 := Route.step (v:=[7,6,5,4,3,2,1]) (y:=[4,4,3,2]) H0
    routeAtom32x32 routeMove28x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route28x2 : Reach 18 [4,4,4,1] := by
  have H0 := Route.step (v:=[7,6,5,4,1]) (y:=[4,4]) (Route.start 5)
    routeAtom44x44 routeMove28x2 (by decide +kernel)
  have H1 := Route.step (v:=[7,6,5,4,3,2,1]) (y:=[4,4,4,1]) H0
    routeAtom32x41 routeMove28x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route28x3 : Reach 18 [3,3,3,2,2] := by
  have H0 := Route.step (v:=[7,6,5,3,1]) (y:=[3,2,2]) (Route.start 5)
    routeAtom43x322 routeMove28x0 (by decide +kernel)
  have H1 := Route.step (v:=[7,6,5,4,3,2,1]) (y:=[3,3,3,2,2]) H0
    routeAtom42x33 routeMove28x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route28x4 : Reach 18 [3,3,3,3,1] := by
  have H0 := Route.step (v:=[7,6,5,3,1]) (y:=[3,3,1]) (Route.start 5)
    routeAtom43x331 routeMove28x0 (by decide +kernel)
  have H1 := Route.step (v:=[7,6,5,4,3,2,1]) (y:=[3,3,3,3,1]) H0
    routeAtom42x33 routeMove28x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route28x5 : Reach 18 [4,3,2,2,2] := by
  have H0 := Route.step (v:=[7,6,5,4,1]) (y:=[4,2,2]) (Route.start 5)
    routeAtom44x422 routeMove28x2 (by decide +kernel)
  have H1 := Route.step (v:=[7,6,5,4,3,2,1]) (y:=[4,3,2,2,2]) H0
    routeAtom32x32 routeMove28x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route28x6 : Reach 18 [4,3,3,2,1] := by
  have H0 := Route.step (v:=[7,6,5,3,1]) (y:=[4,3]) (Route.start 5)
    routeAtom43x43 routeMove28x0 (by decide +kernel)
  have H1 := Route.step (v:=[7,6,5,4,3,2,1]) (y:=[4,3,3,2,1]) H0
    routeAtom42x321 routeMove28x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route28x7 : Reach 18 [4,4,2,2,1] := by
  have H0 := Route.step (v:=[7,6,5,4,1]) (y:=[4,4]) (Route.start 5)
    routeAtom44x44 routeMove28x2 (by decide +kernel)
  have H1 := Route.step (v:=[7,6,5,4,3,2,1]) (y:=[4,4,2,2,1]) H0
    routeAtom32x221 routeMove28x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route28x8 : Reach 18 [4,4,3,1,1] := by
  have H0 := Route.step (v:=[7,6,5,3,1]) (y:=[4,3]) (Route.start 5)
    routeAtom43x43 routeMove28x0 (by decide +kernel)
  have H1 := Route.step (v:=[7,6,5,4,3,2,1]) (y:=[4,4,3,1,1]) H0
    routeAtom42x411 routeMove28x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem routeMove28x4 : ([6,5,4,4,2,1]++[3]).Perm [7,6,5,4,2,1] ∨ ShortTurn ([6,5,4,4,2,1]++[3]) [7,6,5,4,2,1] :=
  Or.inr (by decide +kernel)

private theorem routeMove28x5 : ([7,6,5,4,2,1]++[3]).Perm [7,6,5,4,3,2,1] ∨ ShortTurn ([7,6,5,4,2,1]++[3]) [7,6,5,4,3,2,1] :=
  Or.inl (by decide +kernel)

private theorem route28x9 : Reach 18 [1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[7,6,5,4,2,1]) (y:=[1,1,1]) (Route.start 12)
    routeAtom3x111 routeMove28x4 (by decide +kernel)
  have H1 := Route.step (v:=[7,6,5,4,3,2,1]) (y:=[1,1,1,1,1,1]) H0
    routeAtom3x111 routeMove28x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route28x10 : Reach 18 [3,2,2,2,2,2] := by
  have H0 := Route.step (v:=[7,6,5,4,1]) (y:=[2,2,2,2]) (Route.start 5)
    routeAtom44x2222 routeMove28x2 (by decide +kernel)
  have H1 := Route.step (v:=[7,6,5,4,3,2,1]) (y:=[3,2,2,2,2,2]) H0
    routeAtom32x32 routeMove28x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route28x11 : Reach 18 [3,3,2,2,2,1] := by
  have H0 := Route.step (v:=[7,6,5,3,1]) (y:=[3,2,2]) (Route.start 5)
    routeAtom43x322 routeMove28x0 (by decide +kernel)
  have H1 := Route.step (v:=[7,6,5,4,3,2,1]) (y:=[3,3,2,2,2,1]) H0
    routeAtom42x321 routeMove28x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route28x12 : Reach 18 [3,3,3,2,1,1] := by
  have H0 := Route.step (v:=[7,6,5,3,1]) (y:=[3,3,1]) (Route.start 5)
    routeAtom43x331 routeMove28x0 (by decide +kernel)
  have H1 := Route.step (v:=[7,6,5,4,3,2,1]) (y:=[3,3,3,2,1,1]) H0
    routeAtom42x321 routeMove28x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route28x13 : Reach 18 [4,2,2,2,2,1] := by
  have H0 := Route.step (v:=[7,6,5,4,1]) (y:=[4,2,2]) (Route.start 5)
    routeAtom44x422 routeMove28x2 (by decide +kernel)
  have H1 := Route.step (v:=[7,6,5,4,3,2,1]) (y:=[4,2,2,2,2,1]) H0
    routeAtom32x221 routeMove28x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route28x14 : Reach 18 [4,3,2,2,1,1] := by
  have H0 := Route.step (v:=[7,6,5,3,1]) (y:=[4,3]) (Route.start 5)
    routeAtom43x43 routeMove28x0 (by decide +kernel)
  have H1 := Route.step (v:=[7,6,5,4,3,2,1]) (y:=[4,3,2,2,1,1]) H0
    routeAtom42x2211 routeMove28x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route28x15 : Reach 18 [4,3,3,1,1,1] := by
  have H0 := Route.step (v:=[7,6,5,3,1]) (y:=[4,3]) (Route.start 5)
    routeAtom43x43 routeMove28x0 (by decide +kernel)
  have H1 := Route.step (v:=[7,6,5,4,3,2,1]) (y:=[4,3,3,1,1,1]) H0
    routeAtom42x3111 routeMove28x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route28x16 : Reach 18 [4,4,2,1,1,1] := by
  have H0 := Route.step (v:=[7,6,5,3,1]) (y:=[4,2,1]) (Route.start 5)
    routeAtom43x421 routeMove28x0 (by decide +kernel)
  have H1 := Route.step (v:=[7,6,5,4,3,2,1]) (y:=[4,4,2,1,1,1]) H0
    routeAtom42x411 routeMove28x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route28x17 : Reach 18 [2,2,2,2,2,2,1] := by
  have H0 := Route.step (v:=[7,6,5,4,1]) (y:=[2,2,2,2]) (Route.start 5)
    routeAtom44x2222 routeMove28x2 (by decide +kernel)
  have H1 := Route.step (v:=[7,6,5,4,3,2,1]) (y:=[2,2,2,2,2,2,1]) H0
    routeAtom32x221 routeMove28x3 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route28x18 : Reach 18 [3,2,2,2,2,1,1] := by
  have H0 := Route.step (v:=[7,6,5,3,1]) (y:=[3,2,2]) (Route.start 5)
    routeAtom43x322 routeMove28x0 (by decide +kernel)
  have H1 := Route.step (v:=[7,6,5,4,3,2,1]) (y:=[3,2,2,2,2,1,1]) H0
    routeAtom42x2211 routeMove28x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route28x19 : Reach 18 [3,3,2,2,1,1,1] := by
  have H0 := Route.step (v:=[7,6,5,3,1]) (y:=[3,2,2]) (Route.start 5)
    routeAtom43x322 routeMove28x0 (by decide +kernel)
  have H1 := Route.step (v:=[7,6,5,4,3,2,1]) (y:=[3,3,2,2,1,1,1]) H0
    routeAtom42x3111 routeMove28x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route28x20 : Reach 18 [3,3,3,1,1,1,1] := by
  have H0 := Route.step (v:=[7,6,5,3,1]) (y:=[3,3,1]) (Route.start 5)
    routeAtom43x331 routeMove28x0 (by decide +kernel)
  have H1 := Route.step (v:=[7,6,5,4,3,2,1]) (y:=[3,3,3,1,1,1,1]) H0
    routeAtom42x3111 routeMove28x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route28x21 : Reach 18 [4,2,2,2,1,1,1] := by
  have H0 := Route.step (v:=[7,6,5,3,1]) (y:=[4,2,1]) (Route.start 5)
    routeAtom43x421 routeMove28x0 (by decide +kernel)
  have H1 := Route.step (v:=[7,6,5,4,3,2,1]) (y:=[4,2,2,2,1,1,1]) H0
    routeAtom42x2211 routeMove28x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route28x22 : Reach 18 [4,3,2,1,1,1,1] := by
  have H0 := Route.step (v:=[7,6,5,3,1]) (y:=[4,3]) (Route.start 5)
    routeAtom43x43 routeMove28x0 (by decide +kernel)
  have H1 := Route.step (v:=[7,6,5,4,3,2,1]) (y:=[4,3,2,1,1,1,1]) H0
    routeAtom42x21111 routeMove28x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route28x23 : Reach 18 [4,4,1,1,1,1,1] := by
  have H0 := Route.step (v:=[7,6,5,3,1]) (y:=[4,1,1,1]) (Route.start 5)
    routeAtom43x4111 routeMove28x0 (by decide +kernel)
  have H1 := Route.step (v:=[7,6,5,4,3,2,1]) (y:=[4,4,1,1,1,1,1]) H0
    routeAtom42x411 routeMove28x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route28x24 : Reach 18 [2,2,2,2,2,1,1,1] := by
  have H0 := Route.step (v:=[7,6,5,3,1]) (y:=[2,2,2,1]) (Route.start 5)
    routeAtom43x2221 routeMove28x0 (by decide +kernel)
  have H1 := Route.step (v:=[7,6,5,4,3,2,1]) (y:=[2,2,2,2,2,1,1,1]) H0
    routeAtom42x2211 routeMove28x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route28x25 : Reach 18 [3,2,2,2,1,1,1,1] := by
  have H0 := Route.step (v:=[7,6,5,3,1]) (y:=[3,2,2]) (Route.start 5)
    routeAtom43x322 routeMove28x0 (by decide +kernel)
  have H1 := Route.step (v:=[7,6,5,4,3,2,1]) (y:=[3,2,2,2,1,1,1,1]) H0
    routeAtom42x21111 routeMove28x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route28x26 : Reach 18 [3,3,2,1,1,1,1,1] := by
  have H0 := Route.step (v:=[7,6,5,3,1]) (y:=[3,3,1]) (Route.start 5)
    routeAtom43x331 routeMove28x0 (by decide +kernel)
  have H1 := Route.step (v:=[7,6,5,4,3,2,1]) (y:=[3,3,2,1,1,1,1,1]) H0
    routeAtom42x21111 routeMove28x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route28x27 : Reach 18 [4,2,2,1,1,1,1,1] := by
  have H0 := Route.step (v:=[7,6,5,3,1]) (y:=[4,2,1]) (Route.start 5)
    routeAtom43x421 routeMove28x0 (by decide +kernel)
  have H1 := Route.step (v:=[7,6,5,4,3,2,1]) (y:=[4,2,2,1,1,1,1,1]) H0
    routeAtom42x21111 routeMove28x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

private theorem route28x28 : Reach 18 [2,2,2,2,1,1,1,1,1] := by
  have H0 := Route.step (v:=[7,6,5,3,1]) (y:=[2,2,2,1]) (Route.start 5)
    routeAtom43x2221 routeMove28x0 (by decide +kernel)
  have H1 := Route.step (v:=[7,6,5,4,3,2,1]) (y:=[2,2,2,2,1,1,1,1,1]) H0
    routeAtom42x21111 routeMove28x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

def routeTable28 : List (List ℕ) := [
  [4,3,3,3],
  [4,4,3,2],
  [4,4,4,1],
  [3,3,3,2,2],
  [3,3,3,3,1],
  [4,3,2,2,2],
  [4,3,3,2,1],
  [4,4,2,2,1],
  [4,4,3,1,1],
  [1,1,1,1,1,1],
  [3,2,2,2,2,2],
  [3,3,2,2,2,1],
  [3,3,3,2,1,1],
  [4,2,2,2,2,1],
  [4,3,2,2,1,1],
  [4,3,3,1,1,1],
  [4,4,2,1,1,1],
  [2,2,2,2,2,2,1],
  [3,2,2,2,2,1,1],
  [3,3,2,2,1,1,1],
  [3,3,3,1,1,1,1],
  [4,2,2,2,1,1,1],
  [4,3,2,1,1,1,1],
  [4,4,1,1,1,1,1],
  [2,2,2,2,2,1,1,1],
  [3,2,2,2,1,1,1,1],
  [3,3,2,1,1,1,1,1],
  [4,2,2,1,1,1,1,1],
  [2,2,2,2,1,1,1,1,1]]

theorem routeTable28_valid : ∀ w ∈ routeTable28, Reach 18 w := by
  simp only [routeTable28,List.forall_mem_cons]
  exact ⟨route28x0,
    route28x1,
    route28x2,
    route28x3,
    route28x4,
    route28x5,
    route28x6,
    route28x7,
    route28x8,
    route28x9,
    route28x10,
    route28x11,
    route28x12,
    route28x13,
    route28x14,
    route28x15,
    route28x16,
    route28x17,
    route28x18,
    route28x19,
    route28x20,
    route28x21,
    route28x22,
    route28x23,
    route28x24,
    route28x25,
    route28x26,
    route28x27,
    route28x28,by simp⟩

#print axioms routeTable28_valid
end
end KiwiLean.S0047.FiniteCore
