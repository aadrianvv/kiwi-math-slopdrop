import KiwiLean.R412.TupleMoment

/-!
# R412 §7: simultaneous control of all weighted bins

One test per (scale, star, assignment) suffices; there is no union bound
over bin positions. Whenever 4^(n+1) K dominates twice the total weight
of all the tests, at least half the uniform draws succeed. Thus n need
only grow logarithmically in the normalized total weight.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Tuples
open PrivateGrid

variable {X Ω A : Type*} [Fintype X] [Fintype A]
  (w : A → X → ℝ) (R : A → Ω → X → X → Prop)

def overload (B : ℝ) (σ : Ω) : Prop := ∃ i x, B ≤ bucket (w i) (R i) σ x

variable [Fintype Ω] {n : ℕ} {K B : ℝ} (F : A → Finset X → X → ℝ)

theorem weighted_markov (hB : 0 ≤ B) (hw : ∀ i x, 0 ≤ w i x)
    (hr : ∀ i, Clustered (R i)) (n : ℕ) :
    mass (overload w R B) * B^(n+1) ≤ ∑ i, ∑ σ, moment (w i) (R i) n σ := by
  unfold mass
  rw [← sum_boole,sum_mul,sum_comm (s := (univ : Finset A))]
  refine sum_le_sum ?_
  intro σ _
  have hn (i : A) : 0 ≤ moment (w i) (R i) n σ :=
    sum_nonneg fun x _ => mul_nonneg (hw i x)
      (pow_nonneg (bucket_nonneg _ _ (hw i) _ _) _)
  split
  · next h =>
    obtain ⟨i,x,hx⟩ := h
    rw [one_mul]
    exact (pow_le_pow_left₀ hB hx _).trans ((bucket_power _ _ (hw i) (hr i) n σ x).trans
      (single_le_sum (fun j _ => hn j) (mem_univ i)))
  · rw [zero_mul]
    exact sum_nonneg fun i _ => hn i

theorem union_bound (hB : 0 ≤ B) (hK : 0 ≤ K) (hw : ∀ i x, 0 ≤ w i x)
    (hr : ∀ i, Clustered (R i)) (hF : ∀ i S x, 0 ≤ F i S x)
    (hg : ∀ i, Growth (w i) (F i) n K) (ht : ∀ i, TupleBound (R i) (F i) n) :
    mass (overload w R B) * B^(n+1) ≤
      (Fintype.card Ω : ℝ) * (∑ i, ∑ x, w i x) * K^n := by
  refine (weighted_markov w R hB hw hr n).trans ?_
  rw [mul_sum,sum_mul]
  exact sum_le_sum fun i _ => moment_average _ _ _ hK (hw i) (hF i) (hg i) (ht i)

theorem half_success (hK : 0 < K) (hw : ∀ i x, 0 ≤ w i x)
    (hr : ∀ i, Clustered (R i)) (hF : ∀ i S x, 0 ≤ F i S x)
    (hg : ∀ i, Growth (w i) (F i) n K) (ht : ∀ i, TupleBound (R i) (F i) n)
    (hsize : 2 * (∑ i, ∑ x, w i x) ≤ 4^(n+1)*K) :
    2 * mass (overload w R (4*K)) ≤ Fintype.card Ω := by
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (4*K)^(n+1) by positivity)
  have hh := union_bound w R F (B := 4*K) (by positivity) hK.le hw hr hF hg ht
  calc
    _ ≤ 2*((Fintype.card Ω : ℝ) * (∑ i, ∑ x, w i x) * K^n) := by linarith
    _ = ((Fintype.card Ω : ℝ) * K^n) * (2 * (∑ i, ∑ x, w i x)) := by ring
    _ ≤ ((Fintype.card Ω : ℝ) * K^n) * (4^(n+1)*K) :=
      mul_le_mul_of_nonneg_left hsize (by positivity)
    _ = _ := by rw [mul_pow,pow_succ K]; ring

theorem exists_good_draw [Nonempty Ω] (hK : 0 < K) (hw : ∀ i x, 0 ≤ w i x)
    (hr : ∀ i, Clustered (R i)) (hF : ∀ i S x, 0 ≤ F i S x)
    (hg : ∀ i, Growth (w i) (F i) n K) (ht : ∀ i, TupleBound (R i) (F i) n)
    (hsize : 2 * (∑ i, ∑ x, w i x) ≤ 4^(n+1)*K) :
    ∃ σ, ∀ i x, bucket (w i) (R i) σ x < 4*K := by
  have hh := half_success w R F hK hw hr hF hg ht hsize
  by_contra! h
  have he (σ : Ω) : overload w R (4*K) σ := h σ
  simp only [mass,he,filter_true,card_univ] at hh
  have hp : (0:ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  linarith

end KiwiLean.R412.Tuples
