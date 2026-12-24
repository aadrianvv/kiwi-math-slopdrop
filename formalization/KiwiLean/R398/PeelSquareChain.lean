import KiwiLean.R398.PeelSquareRooms
import KiwiLean.R398.PeelSquareBlocking

/-!
# A uniform chain of physical rooms connecting the two banks

All data are chosen from the pointed disk chart and the escape
aspect. The number of rooms is fixed before the domain and resolution
are specified. No crossing probabilities are involved in this lemma.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

namespace Pointed
open Crosscut

variable {V : Set Site} (D : Pointed V)

open Banks

theorem way_link {h : ℝ} (hp : 0 < h) (hs : h ≤ 1/100) {K n : ℕ}
    (np : 0 < n) (fine : 100000000000 ≤ buffer K * (n:ℝ))
    (start : 20000 * 2^(2*n) ≤ D.room h K n 0) {i : ℕ} (hi : i < 2*n)
    {x y : Site} (hx : dist (center x) (D.way h K n i) ≤ 1)
    (hy : dist (center y) (D.way h K n (i+1)) ≤ 1) :
    let a := steps (D.room h K n i)
    let b := steps (D.room h K n (i+1))
    let M := max a b
    M ≤ 4*a ∧ M ≤ 4*b ∧ latticeDist x y ≤ M ∧ boxAround x (100*M) ⊆ D.belt h := by
  obtain ⟨lo,up⟩ := D.room_step hp hs np fine hi
  obtain ⟨le,ge,fit,close⟩ := link_fit (D.room_large hp hs np fine start hi.le)
    (D.room_large hp hs np fine start hi) lo up
  refine ⟨le,ge,?_,D.way_box hp hs K np hi.le hx fit⟩
  apply to_box (x := y) (y := x)
  refine le_trans ?_ close
  have cmp := dist_triangle (center y) (D.way h K n (i+1)) (D.way h K n i)
  have last := dist_triangle (center y) (D.way h K n i) (center x)
  rw [dist_comm (D.way h K n i) (center x)] at last
  linarith only [cmp,last,hx,hy,D.way_step hp hs np fine hi]

theorem rooms {h : ℝ} (hp : 0 < h) (hs : h ≤ 1/100) {K n : ℕ}
    (np : 0 < n) (fine : 100000000000 ≤ buffer K * (n:ℝ))
    (start : 20000 * 2^(2*n) ≤ clearance V (D.map (anchor (D.bank h false) h K))) :
    let m := 2*n
    let pt := fun c => D.map (anchor (D.bank h c) h K)
    ∃ (x : Fin (m+1) → Site) (l : Fin (m+1) → ℕ),
      (∀ i, 0 < l i) ∧ (∀ i, boxAround (x i) (40*l i) ⊆ D.belt h) ∧
      (∀ i : Fin m, let M := max (l i.castSucc) (l i.succ)
        M ≤ 4*l i.castSucc ∧ M ≤ 4*l i.succ ∧
        latticeDist (x i.castSucc) (x i.succ) ≤ M ∧
        boxAround (x i.castSucc) (100*M) ⊆ D.belt h) ∧
      dist (center (x 0)) (pt false) ≤ 1 ∧ dist (center (x (Fin.last m))) (pt true) ≤ 1 ∧
      l 0 = ⌊clearance V (pt false)/4000⌋₊ ∧
      l (Fin.last m) = ⌊clearance V (pt true)/4000⌋₊ := by
  have base : 20000 * 2^(2*n) ≤ D.room h K n 0 := by
    rwa [room,way,D.knots_start]
  have first : D.way h K n 0 = D.map (anchor (D.bank h false) h K) := by
    rw [way,D.knots_start]
  have last : D.way h K n (2*n) = D.map (anchor (D.bank h true) h K) := by
    rw [way,D.knots_end h K np]
  choose c hc using fun i : ℕ => site_near (D.way h K n i)
  have big (i : Fin (2*n+1)) := D.room_large hp hs np fine base (Nat.le_of_lt_succ i.isLt)
  dsimp only
  refine ⟨fun i => c i.val,fun i => steps (D.room h K n i.val),fun i => steps_pos (big i),
    fun i => D.way_box hp hs K np (Nat.le_of_lt_succ i.isLt) (hc i.val) (circle_fit (big i)),
    fun i => D.way_link hp hs np fine base i.isLt (hc _) (hc _),?_,?_,?_,?_⟩
  · rw [← first];exact hc _
  · rw [← last];exact hc _
  · rw [← first];rfl
  · rw [← last];rfl

end Pointed
end
end KiwiLean.R398.Arm.Transform.Stop.Peel
