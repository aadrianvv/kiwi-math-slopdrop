import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith

/-! Compact nonexpansion excludes a degree > 1 surjective self-map.
The stronger uniform equicontinuity statement does not require the cone
metric to be differentiable, geodesic, or invariant under a group. -/
namespace KiwiLean.R405
open Set Filter Function
open scoped Topology
variable {X : Type*} [MetricSpace X] [CompactSpace X]

theorem injective_of_surjective_uniform_iterates {f : X→X} (hs : Surjective f)
    (hu : ∀ ε:ℝ,0<ε→∃δ:ℝ,0<δ ∧ ∀ n:ℕ,∀ a b:X,dist a b<δ→dist ((f^[n]) a) ((f^[n]) b)<ε) :
    Injective f := by
  intro x y he
  by_contra hne
  let ε := dist x y / 3
  have ep : 0<ε := div_pos (dist_pos.mpr hne) (by norm_num)
  obtain ⟨δ,dp,hd⟩ := hu ε ep
  have hsur (n:ℕ) : Surjective (f^[n]) := hs.iterate n
  choose a ha using (fun n:ℕ => hsur n x)
  choose b hb using (fun n:ℕ => hsur n y)
  let c : ℕ→X×X := fun n=>(a n,b n)
  obtain ⟨z,φ,strict,lim⟩ := CompactSpace.tendsto_subseq c
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp lim (δ/2) (half_pos dp)
  let m := φ N
  let n := φ (N+1)
  have mn : m<n := strict (Nat.lt_succ_self N)
  have pq : dist (a n) (a m)<δ ∧ dist (b n) (b m)<δ := by
    have H := dist_triangle (c n) z (c m)
    have h1 : dist (c n) z<δ/2 := hN (N+1) (Nat.le_succ N)
    have h2 : dist (c m) z<δ/2 := hN N le_rfl
    rw [dist_comm z] at H
    have H' : dist (c n) (c m)<δ := by linarith
    change max (dist (a n) (a m)) (dist (b n) (b m))<δ at H'
    exact ⟨(le_max_left _ _).trans_lt H',(le_max_right _ _).trans_lt H'⟩
  have dpos : 0<n-m := Nat.sub_pos_of_lt mn
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt dpos)
  have n_eq : n=(k+1)+m := by omega
  have same : (f^[n]) (a m) = (f^[n]) (b m) := by
    have sa : (f^[n]) (a m) = (f^[k+1]) x := by rw [n_eq,iterate_add_apply,ha m]
    have sb : (f^[n]) (b m) = (f^[k+1]) y := by rw [n_eq,iterate_add_apply,hb m]
    simp only [sa,sb,iterate_succ_apply,he]
  have A := hd n (a n) (a m) pq.1
  have B := hd n (b n) (b m) pq.2
  rw [ha n] at A
  rw [hb n,←same] at B
  have H := dist_triangle x ((f^[n]) (a m)) y
  rw [dist_comm ((f^[n]) (a m)) y] at H
  dsimp [ε] at A B
  linarith [dist_pos.mpr hne]

theorem injective_of_surjective_nonexpanding {f : X→X} (hs : Surjective f)
    (h : ∀ x y,dist (f x) (f y)≤dist x y) : Injective f := by
  apply injective_of_surjective_uniform_iterates hs
  intro ε ep
  refine ⟨ε,ep,fun n a b hlt=>?_⟩
  have le (k:ℕ) : dist ((f^[k]) a) ((f^[k]) b)≤dist a b := by
    induction k with
    | zero=>rfl
    | succ k ih=>
      rw [iterate_succ_apply',iterate_succ_apply']
      exact (h _ _).trans ih
  exact (le n).trans_lt hlt

#print axioms injective_of_surjective_uniform_iterates
#print axioms injective_of_surjective_nonexpanding
end KiwiLean.R405
