import KiwiLean.R412.ConeSweep
import KiwiLean.R412.AverageUnweighted

/-!
# R412: the exact low-stretch solver and its recursive work

The computation uses only the adjacency table, edge names, a list
covering the vertices, the root and a depth. The bound on its
recursive record is linear in vertices times the permitted depth.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
open Finset SimpleGraph
open scoped Classical
namespace KiwiLean.R412.Stretch.Cone.Run

variable {X J : Type*} [dx : DecidableEq X] [Fintype X] [Fintype J] {G : SimpleGraph X}
  {g : Adj X} {v : List X} {o : X} {S A : Finset X} {R t k h d : ℕ}
  (E : Edges G J)

omit [Fintype X] in
lemma base_spec (H : Represents g G) (hv : ∀ i, i ∈ v)
    (hk : 0 < k) (hh : h ≤ k) (L : Layer G S o R) (hr : R < block k) :
    Done E k h S o R (bfs g v o L.rank S.card S) := by
  obtain ⟨hQ,hq,hc⟩ := bfs_spec H hv L le_rfl
  let Q := (bfs g v o L.rank S.card S).graph
  have ht (x : X) (hx : x ∈ S) : k * Q.dist x o ≤ (k+h)*R :=
    Nat.mul_le_mul (Nat.le_add_right ..) ((hq x hx).trans (L.cap x hx))
  refine ⟨hQ,ht,(stretch_le E (diameter hk hh hQ.reach ht)).trans ?_,
    hc.trans (Nat.mul_le_mul_right _ (by omega))⟩
  apply Nat.mul_le_mul_right
  apply le_trans _ (fee_le_charge k h)
  rw [show fee k = 8*block k by unfold fee block; ring]
  omega

omit [Fintype X] in
lemma finish_spec {a : Result X} (T : Scale k R d) (hk : h+1 ≤ k)
    (ht : 4*t ≤ 3*R) (ha : A ⊆ S) (ho : o ∈ A)
    (hb : d * boundary E S A ≤ volume E A)
    (H : Partial E k h A (S \ A) o t R a) : Done E k (h+1) S o R (.mark a) := by
  cases Subsingleton.elim (fun a b : X => Classical.propDecidable (a = b)) dx
  obtain ⟨hQ,hq,hu,hA,hU,hc⟩ := H
  rw [union_sdiff_of_subset ha] at hQ
  have hr (x : X) (hx : x ∈ S) : k * a.graph.dist x o ≤ (k+(h+1))*R := by
    by_cases hw : x ∈ A
    · exact (hq x hw).trans (Nat.mul_le_mul (by omega) (by omega))
    exact hu x (mem_sdiff.mpr ⟨hx,hw⟩)
  refine ⟨hQ,hr,charge_split E T hk hQ.reach hr ha hb hA hU,?_⟩
  have he : S.card = A.card + (S \ A).card := by
    rw [add_comm,card_sdiff_of_subset ha,Nat.sub_add_cancel (card_le_card ha)]
  have hn := card_pos.mpr (show A.Nonempty from ⟨_,ho⟩)
  rw [Result.steps]
  calc
    _ ≤ (2*h+2)*A.card + (2*h+3)*(S \ A).card + 1 := Nat.succ_le_succ hc
    _ ≤ (2*h+2)*A.card + (2*h+3)*(S \ A).card + A.card :=
      Nat.add_le_add_left hn _
    _ = (2*h+3)*S.card := by
      conv_rhs => rw [he]
      ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

theorem plan_spec (H : Represents g G) (hv : ∀ i, i ∈ v)
    (hk : 0 < k) (hj : 2*Fintype.card J+1 < 2^k)
    (hh : h ≤ k) (L : Layer G S o R) (hr : 3^h*R ≤ 4^h) :
    Done E k h S o R (plan g v E.src E.dst k h S o R L.rank) := by
  cases Subsingleton.elim (fun a b : X => Classical.propDecidable (a = b)) dx
  induction h generalizing S o R with
  | zero =>
    simp only [pow_zero,one_mul] at hr
    exact base_spec E H hv hk hh L (by
      have : 0 < k*k := Nat.mul_pos hk hk
      unfold block
      rw [mul_assoc]
      omega)
  | succ h ih =>
    simp only [plan]
    split
    · next hs => exact base_spec E H hv hk hh L hs
    next hs =>
      have T := scale hk (le_of_not_gt hs)
      let d := R/block k
      let i := sparse E.src E.dst S k d fun i => L.core (R/2+2*i)
      let t := R/2+2*i
      have hh' : i < k*d ∧ d * boundary E S (L.core t) ≤ volume E (L.core t) :=
        sparse_ok E (L.sparse_core E hj T.steps)
      have ht := T.core_small hh'.1
      have hR : R/2 ≤ t := Nat.le_add_right ..
      exact finish_spec E T hh ht (L.core_sub t) (L.inner t).root hh'.2
        (sweep_spec E H hv (plan g v E.src E.dst k h) T hh hj
          (fun C hc => ih (by omega) C (child_depth hr hc))
          L hR ht (L.outer t) le_rfl)

#print axioms finish_spec
#print axioms plan_spec
end KiwiLean.R412.Stretch.Cone.Run
