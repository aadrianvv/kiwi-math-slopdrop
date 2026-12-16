import KiwiLean.R412.TestedPair
import KiwiLean.R412.SuppressedBump

/-!
# R412: the deterministic domination inequality (8)

An arbitrary enumerated route with an auxiliary endpoint or a
remote leg is enough; it need not realize the coherent minimum.
The same upper bound on the leg-score jumps controls the quotient,
every profile and the entire history of localized bump updates.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Adaptive.Sheet.Aligned
open Threshold Bump Bump.Parameters

variable {X I B L E : Type*} [Fintype L] [DecidableEq L] [Fintype X] [DecidableEq X]
  {N M m : ℕ} {aux : X → Prop} {b T r : ℝ} {S : Sheet X I B L E N}
  {J : S.Columns ↪ Fin m} {y : Point m} {C : Clock X I M N m}
  (O : S.Aligned J aux b y C) {V : StarPlan S.atlas E} {W : History X M}
  {D : PseudoMetricSpace X} {x z : X} {p : Route L}

def legDiff (T : ℝ) (P : Parts X E) (i : Fin P.n) :=
  |O.score (P.edge i) T (P.src i)-O.score (P.edge i) T (P.dst i)|

theorem dominate (h : S.parts = V.parts) (H : S.Discipline aux b) (F : S.Flats)
    (ht : 1 ≤ T) (hm : ∀ e, 2*(N+1:ℝ)*(S.ruler e).norm ≤ T)
    (hw : C.Complete W) (h0 : ∀ u v, pdist (W.previous 0) u v = 0)
    (hj : V.Joint O.vector b (C.delta W N) D)
    (hp : p ∈ S.atlas.choices x z) (hg : S.tested aux x z p)
    (hr : 0 ≤ r) (hd : ∀ i, O.legDiff T (S.parts x z p) i ≤ r) :
    pdist D x z ≤ r := by
  let P := S.parts x z p
  have hn : (P.n:ℝ) ≤ b := H.count _ _ _ hp
  have he := tested.legs h H hp hg
  have hh (a) (i : Fin P.n) : pdist (O.vector a (P.edge i)) (P.src i) (P.dst i) ≤ r :=
    (O.leg_score F ht (hm _) (he i) a).trans (hd i)
  have hc (a) : P.cost (O.vector a)/b ≤ r := by
    apply (div_le_iff₀' O.pos).mpr
    calc
      _ ≤ ∑ _i : Fin P.n, r := sum_le_sum fun i _ => hh a i
      _ = (P.n:ℝ)*r := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hn hr
  have hq (j : ℕ) (hle : j ≤ N) : pdist (C.profile j) x z ≤ r := by
    let a : Fin (N+1) := ⟨j,Nat.lt_succ_of_le hle⟩
    exact ((O.pricing a).2 x z p hp).trans (hc (some a))
  have hs (j : ℕ) (hle : j ≤ N) :
      (x ∈ C.blocked j ∧ z ∈ C.blocked j) ∨ C.s j*theta M C.b ≤ r := by
    let a : Fin (N+1) := ⟨j,Nat.lt_succ_of_le hle⟩
    rcases le_or_gt (O.rawCost a x z p) (lam M b) with hcheap|hexp
    · exact .inl (O.both_cheap a h hp hg hcheap)
    obtain ⟨i,hi⟩ := Parts.large_entry (m := fun e => (O.chain a e).metric)
      O.lam_pos O.pos hn hexp.le
    right
    apply (O.input.height_le hle).trans
    rw [O.scales,O.b_eq]
    exact (O.leg_fine (he i) a hi).trans (hh (some a) i)
  refine hj.upper x z p (mem_filter.mp hp).2 r
    (Clock.tested_clock O.input hw (h0 x z) hr hq hs) ?_
  rw [← h]
  exact hc

theorem eight (h : S.parts = V.parts) (H : S.Discipline aux b) (F : S.Flats)
    (ht : 1 ≤ T) (hm : ∀ e, 2*(N+1:ℝ)*(S.ruler e).norm ≤ T)
    (hw : C.Complete W) (h0 : ∀ u v, pdist (W.previous 0) u v = 0)
    (hj : V.Joint O.vector b (C.delta W N) D)
    (hp : p ∈ S.atlas.choices x z) (hg : S.tested aux x z p) :
    pdist D x z ≤ peak univ (O.legDiff T (S.parts x z p)) := by
  refine O.dominate h H F ht hm hw h0 hj hp hg ?_ (fun _ => le_peak _ (mem_univ _))
  unfold peak
  split
  · next hn =>
    obtain ⟨i,hi⟩ := hn
    exact (abs_nonneg _).trans (le_sup' (O.legDiff T (S.parts x z p)) hi)
  · exact le_rfl

end KiwiLean.R412.Adaptive.Sheet.Aligned
