import KiwiLean.R412.GlobalSmallBall

/-!
# R412: the number of cells visible in a final ball

All sparsity counts use a color and a cell *name*, even when the
same cell contains several vertices of the ball. A single level
costs at most M². This count also applies to the ancestor keys that
will pay for all of their descendants jointly.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Bump
open Parameters Shifts

variable {X I Y : Type*} {M N m : ℕ}

theorem group_sum {U : Finset I} {T : Finset Y} {f : I → ℝ} {a : I → Y}
    {B : ℝ} (hb : 0 ≤ B) {k : ℕ} (ht : T.card ≤ k) (hm : ∀ i ∈ U, a i ∈ T)
    (hg : ∀ t ∈ T, ∀ V : Finset I, V ⊆ U → (∀ i ∈ V, a i = t) → ∑ i ∈ V, f i ≤ B) :
    ∑ i ∈ U, f i ≤ k * B := by
  rw [← sum_fiberwise_of_maps_to hm f]
  have hh := sum_le_card_nsmul T (fun t => ∑ i ∈ U with a i = t, f i) B
    (fun t h => hg t h _ (filter_subset _ _) fun _ hi => (mem_filter.mp hi).2)
  rw [nsmul_eq_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast ht) hb)

def active (c : Fin M → X → X) (S : Finset X) : Finset (Cell X M) :=
  univ.biUnion fun i => (S.image (c i)).image (Prod.mk i)

variable {c : Fin M → X → X} {S : Finset X} {x : X}

theorem mem_active (hx : x ∈ S) (i : Fin M) : (i,c i x) ∈ active c S :=
  mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨_,mem_image_of_mem _ hx,rfl⟩⟩

theorem active_card (h : ∀ i, (S.image (c i)).card ≤ M) :
    (active c S).card ≤ M*M := by
  apply card_biUnion_le.trans
  simpa only [card_univ,Fintype.card_fin,smul_eq_mul] using
    sum_le_card_nsmul univ (fun i => ((S.image (c i)).image (Prod.mk i)).card) M
      (fun i _ => card_image_le.trans (h i))

theorem active_constant (hM : 0 < M) (h : ∀ i x y, c i x = c i y) :
    (active c S).card ≤ M*M := by
  apply active_card
  intro i
  apply le_trans _ hM
  apply card_le_one.mpr
  intro u hu v hv
  obtain ⟨a,_,rfl⟩ := mem_image.mp hu
  obtain ⟨b,_,rfl⟩ := mem_image.mp hv
  exact h i a b

variable [Fintype X]

theorem active_small {D : PseudoMetricSpace X} {u : ℝ} (h : Partitions D u M c)
    (hx : ∀ y ∈ S, pdist D x y ≤ u/(8*M)) : (active c S).card ≤ M*M := by
  apply active_card
  intro i
  exact (card_le_card (image_mono (f := c i)
    (show S ⊆ univ.filter (fun y => pdist D x y ≤ u/(8*M)) from
      fun _ hy => mem_filter.mpr ⟨mem_univ _,hx _ hy⟩))).trans (h.2.2 i x)

namespace Clock

variable [DecidableEq X] {C : Clock X I M N m} {W : History X M} {j : ℕ} {t : ℝ}

theorem Complete.dominated (HW : C.Complete W) (hj : j ≤ N) (a b : X) :
    pdist (C.delta W j) a b ≤ pdist (C.delta W N) a b := by
  induction hj using Nat.decreasingInduction with
  | self => exact le_rfl
  | of_succ j hj ih =>
    apply le_trans _ ih
    rw [← HW.next j hj]
    exact ((C.level W (j+1)).controls (W.colors (j+1)) C.labels W.tower.fallback
      (theta M C.b) (100*(C.K*radix M)/theta M C.b) (C.s (j+1)) a b).1

theorem Complete.active_ancestors (HW : C.Complete W) (hj : j < N)
    (hb : ∀ y ∈ S, pdist (C.delta W N) x y ≤ 3*t) (hp : 3*t ≤ C.u j/(8*M)) :
    (active (W.tower.color (j+1)) S).card ≤ M*M :=
  active_small (HW.carriers.2 j hj).1 (x := x)
    (fun y hy => (HW.dominated hj.le x y).trans ((hb y hy).trans hp))

theorem Complete.active_outer (HW : C.Complete W) (hj : j ≤ N)
    (hb : ∀ y ∈ S, pdist (C.delta W N) x y ≤ 3*t) (hq : 3*t ≤ C.v j/(8*M)) :
    (active (W.colors j).outer S).card ≤ M*M := by
  apply active_small (HW.valid _ hj).1 (x := x)
  intro y hy
  exact ((C.level W j).controls (W.colors j) C.labels W.tower.fallback
    (theta M C.b) (100*(C.K*radix M)/theta M C.b) (C.s j) x y).2.1.trans
      ((HW.dominated hj x y).trans ((hb y hy).trans hq))

theorem Input.active_carriers (H : C.Input) (HW : C.Complete W) (hj : j ≤ N)
    (hb : ∀ y ∈ S, pdist (C.delta W N) x y ≤ 3*t) (hq : 3*t ≤ C.v j/(8*M)) :
    (active (W.tower.color j) S).card ≤ M*M := by
  cases j with
  | zero => exact active_constant H.hm HW.carriers.1
  | succ j =>
    apply HW.active_ancestors hj hb
    have hc := H.scales hj
    have he := pad_ten H.hm H.hb H.hb' hc.level_pos.le
    rw [← H.radix_eq j hj] at he
    have hp := zero_lt_one.trans_le H.hb
    have hm := H.hm
    have hv : C.v (j+1) ≤ C.s (j+1) := by
      unfold v width Threshold.clockV lam alpha
      have hh : (1:ℝ) ≤ M := H.hb.trans H.hb'
      have h1 := one_le_pow₀ (n := 2) H.hb
      have h2 := one_le_pow₀ (n := 3) H.hb
      have h3 := one_le_mul_of_one_le_of_one_le hh h2
      have hs := hc.level_pos
      field_simp
      nlinarith
    have hq' := hq.trans (div_le_self hc.width_pos.le
      (show 1 ≤ 8*(M:ℝ) by linarith [H.hb.trans H.hb']))
    exact le_trans (show 3*t ≤ 10*C.s (j+1) by linarith [hc.level_pos]) he

end Clock

end KiwiLean.R412.Bump
