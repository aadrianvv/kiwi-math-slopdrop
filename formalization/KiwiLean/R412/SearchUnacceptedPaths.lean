import KiwiLean.R412.PrintedProgram

/-! Even false shape guesses and rejected clock reports cannot emit a path
with exponentially many vertices. The bound is before any `fixed` or
`goodFees` check. Its proof uses the actual greedy least-pair insertion. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
open Finset
namespace KiwiLean.R412.Routing
namespace Greedy
variable {X : Type} [DecidableEq X] (d : X→X→ℕ)

theorem run_length_cap (j : ℕ) (l r : List X) : (run d j l r).length≤l.length+r.length := by
  induction j generalizing l r with
  | zero => simp [run]
  | succ k ih =>
    cases l with
    | nil => cases r <;> simp [run]
    | cons x l =>
      cases r with
      | nil => simp [run]
      | cons y r =>
        let a := x::l; let b := y::r; let p := least d (x,y) (a.product b)
        have g : p∈(x,y)::a.product b := (least_spec ..).1
        have mem : p.2∈b := by
          rcases List.mem_cons.mp g with e|e
          · rw [e]; exact List.mem_cons_self ..
          exact (List.mem_product.mp e).2
        have placed := (place_perm p.1 p.2 a).length_eq
        have cut := List.length_erase_of_mem mem
        change (run d k (place p.1 p.2 a) (b.erase p.2)).length≤a.length+b.length
        refine (ih _ _).trans ?_
        rw [placed,List.length_cons,cut]
        have pos : 0<b.length := Nat.succ_pos _
        omega

theorem order_length_cap (xs : List X) : (order d xs).length≤xs.length := by
  cases xs with
  | nil => rfl
  | cons x r => exact (run_length_cap d r.length [x] r).trans (by simp; omega)

end Greedy
namespace Lane
variable {X : Type} [DecidableEq X] (L : Lane X) (d : X→X→ℕ)

theorem lane_count_cap : L.count≤L.rows.length :=
  (Finset.card_image_le).trans (List.toFinset_card_le L.rows)

theorem lane_group_cap (j : ℕ) : (L.group j).length≤L.rows.length :=
  (List.length_filter_le ..).trans (List.Sublist.length_le (List.dedup_sublist _))

theorem greedy_length_cap : (L.greedy d).length≤L.rows.length^2 := by
  have B (z : List ℕ) : ((z.map (fun j => Greedy.order d (L.group j))).flatten).length≤z.length*L.rows.length := by
    induction z with
    | nil => simp
    | cons j r ih =>
      change ((Greedy.order d (L.group j))++_).length≤(r.length+1)*L.rows.length
      rw [List.length_append,Nat.succ_mul]
      have h := (Greedy.order_length_cap d _).trans (lane_group_cap L j)
      omega
  exact (B (List.range L.count)).trans (by
    rw [List.length_range,pow_two]; exact Nat.mul_le_mul_right _ (lane_count_cap L))

end Lane
end KiwiLean.R412.Routing
namespace KiwiLean.R412.Perturbation.Exact.Blueprint
open Adaptive Bump Bump.Exact Routing
variable {X I E A F Y Λ L : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
  [DecidableEq F] {M N m l k : ℕ} {n : E→ℕ}
  (J : Blueprint X E A F Y) (Z : Menu X I E Λ) (B : Tables X I L E N m n)

omit [DecidableEq F] in
theorem printed_order_cap (a : Accepted X E M m l k) (e : E) :
    (J.orders Z B a e).length≤B.vertices.length^2 := by
  unfold orders
  refine (Lane.greedy_length_cap ..).trans (Nat.pow_le_pow_left ?_ 2)
  exact List.length_filter_le ..

theorem printed_path_cap (a : Accepted X E M m l k) (f : F) :
    ((J.result Z B a).path f).length≤B.vertices.length^2+2 := by
  unfold result Frame.render; dsimp only
  split
  · next e _ =>
    rw [List.length_append,List.length_map]
    have h := J.printed_order_cap Z B a e
    cases J.closed e <;> simp <;> omega
  · simp

#print axioms printed_order_cap
#print axioms printed_path_cap
end KiwiLean.R412.Perturbation.Exact.Blueprint
