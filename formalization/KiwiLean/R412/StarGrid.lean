import KiwiLean.R412.GridSpacing
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# R412 §7: tuple anti-concentration for one star assignment

One fixed assignment consists of a maximizing pair and a separating edge.
The necessary affine equality, not the clipped projection test, is used at
every vertex. The first point selects a bin; in the product proof this
is the bin of its *affine prediction*, also on draws where that pair does
not win. Hence changing a later private coefficient leaves earlier tests
unchanged even if winners change.
-/

set_option autoImplicit false
open Finset Function
open scoped Classical
noncomputable section

namespace KiwiLean.R412.SplitTree
open PrivateGrid

variable {V E J Ω ι : Type*} [Fintype E] {m : ℕ}
variable (T : SplitTree V E) (o : V) (leaf : J → V) (e : E) (a b : J)

/-- The chosen maximizing pair and edge realize a point in the bin. -/
def assigned (z : E → ℝ) (bin : Set ℝ) : Prop :=
  ∃ (s : ℝ) (p : V → ℝ), Balanced T.metric leaf (T.radii o leaf z) a b s p ∧
    p (T.u e) + p (T.v e) = T.cost e ∧ p (T.u e) ∈ bin

theorem assigned_prediction {z : E → ℝ} {bin : Set ℝ}
    (hsep : T.side e (leaf a) ≠ T.side e (leaf b)) (h : T.assigned o leaf e a b z bin) :
    T.prediction leaf e a b (T.radii o leaf z) ∈ bin := by
  obtain ⟨_,_,hp,he,hb⟩ := h
  rwa [T.prediction_eq hp hsep he]

variable [DecidableEq Ω]

/-- At a given point a private coefficient can affect only its own
edge. Its signed multiplier carries the padding lower bound. -/
def privateDraw (z : (Ω → Fin m) → E → ℝ) (slot : Ω) (K d : ℝ) : Prop :=
  ∃ U t : ℝ, d ≤ 2*U ∧ U ≤ 8*K*|t| ∧
    ∀ σ i j, (∀ f, f ≠ e → z (update σ slot j) f = z (update σ slot i) f) ∧
      (m:ℝ) * (z (update σ slot j) e - z (update σ slot i) e) = t*((j.val:ℝ)-i.val)

variable [Fintype Ω] [LinearOrder ι]
variable (S : Finset ι) (first : (Ω → Fin m) → E → ℝ) (z : ι → (Ω → Fin m) → E → ℝ)
  (bin : ℝ → Set ℝ)

/-- The first point and each subsequent point have the fixed assignment
and lie in the same bin. Ties need not be resolved in any prescribed way. -/
def inCommonBin (σ : Ω → Fin m) : Prop :=
  ∃ x : ℝ, T.assigned o leaf e a b (first σ) {x} ∧
    ∀ i ∈ S, T.assigned o leaf e a b (z i σ) (bin x)

theorem assignment_bin_count (hm : 0 < m) {K R : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hsep : T.side e (leaf a) ≠ T.side e (leaf b))
    (hbin : ∀ x, ∀ u ∈ bin x, ∀ v ∈ bin x, |u-v| ≤ R)
    (d : ι → ℝ) (slot : ι → Ω) (hgrid : ∀ i ∈ S, d i ≤ 24*K*m*R)
    (hfirst : ∀ i ∈ S, 40*K*R < d i → ∀ σ j, first (update σ (slot i) j) = first σ)
    (hprior : ∀ i ∈ S, ∀ k ∈ S, 40*K*R < d k → i < k →
      ∀ σ j, z i (update σ (slot k) j) = z i σ)
    (hdraw : (∃ σ, T.inCommonBin o leaf e a b S first z bin σ) →
      ∀ i ∈ S, 40*K*R < d i → privateDraw e (z i) (slot i) K (d i)) :
    mass (T.inCommonBin o leaf e a b S first z bin) ≤
      (Fintype.card (Ω → Fin m) : ℝ) * ∏ i ∈ S, factor K R (d i) := by
  by_cases hn : ∃ σ, T.inCommonBin o leaf e a b S first z bin σ
  case neg =>
    push Not at hn
    simp only [mass,hn,filter_false,card_empty,Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun _ _ => factor_nonneg hK hR)
  let A := S.filter fun i => 40*K*R < d i
  let pred (w : E → ℝ) := T.prediction leaf e a b (T.radii o leaf w)
  let test (i : ι) (σ : Ω → Fin m) := pred (z i σ) ∈ bin (pred (first σ))
  have hs : ∏ i ∈ A, factor K R (d i) = ∏ i ∈ S, factor K R (d i) := by
    exact prod_filter_of_ne fun i _ hh => lt_of_not_ge fun hi => hh (factor_eq_one hi)
  rw [← hs]
  apply product_bound hm A slot test (fun i => factor K R (d i))
    (fun _ _ => factor_nonneg hK hR)
  · intro i hi k hk hik σ j
    obtain ⟨hk',hk''⟩ := mem_filter.mp hk
    unfold test
    rw [hfirst k hk' hk'' σ j,hprior i (mem_filter.mp hi).1 k hk' hk'' hik σ j]
  · intro i hi σ
    obtain ⟨hi',hi''⟩ := mem_filter.mp hi
    let f (j : Fin m) := pred (z i (update σ (slot i) j))
    refine bin_factor hK hR (hgrid i hi') f _ ?_ ?_
    · intro u v hu hv
      unfold test at hu hv
      rw [hfirst i hi' hi'' σ u] at hu
      rw [hfirst i hi' hi'' σ v] at hv
      exact hbin _ _ hv _ hu
    · intro _
      obtain ⟨U,t,hU,ht,hh⟩ := hdraw hn i hi' hi''
      apply step_of_multiplier (le_trans (by positivity) hi''.le) hU ht f
      intro u v
      unfold f pred
      rw [T.prediction_change o hsep (hh σ u v).1]
      exact (hh σ u v).2
  · intro σ hσ i hi
    obtain ⟨x,hx,ht⟩ := hσ
    have hh : pred (first σ) = x := T.assigned_prediction o leaf e a b hsep hx
    unfold test
    rw [hh]
    exact T.assigned_prediction o leaf e a b hsep (ht i (mem_filter.mp hi).1)

end KiwiLean.R412.SplitTree
