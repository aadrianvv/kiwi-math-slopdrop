import KiwiLean.P6b.EntropySecant
import Mathlib

/-! Strict product losses for two kinds of simultaneous probes. A bad
vertex has a strictly deficient one-coordinate ratio. For a graph on
2k good vertices with k internal edges the polynomial edge penalty
alone suffices, after choosing the tolerance small enough. -/
namespace KiwiLean.P6b.Spread
open Finset Filter
open scoped Topology Classical
noncomputable section

variable {a b δ ρ : ℝ} {I : Type} [Fintype I] [DecidableEq I]

private theorem product_loss {U : Type} [Fintype U] {r : ℝ} {k : ℕ}
    (c z : U → ℝ) (hc : ∀ u, 0 ≤ c u)
    (hu : ∀ u, c u ≤ r * deletionMultiplier a b (z u))
    (hr : r^Fintype.card U < ρ*((k:ℝ)+1)) :
    (∏ u, c u)/((k:ℝ)+1) < ρ * ∏ u, deletionMultiplier a b (z u) := by
  rw [div_lt_iff₀ (by positivity)]
  have hp := prod_le_prod₀ (s := univ) (fun u _ ↦ hc u) (fun u _ ↦ hu u)
  rw [prod_mul_distrib,prod_const,card_univ] at hp
  have hd : 0 < ∏ u, deletionMultiplier a b (z u) :=
    prod_pos fun _ _ ↦ Real.exp_pos _
  exact hp.trans_lt ((mul_lt_mul_of_pos_right hr hd).trans_eq (by ring))

/-- The gap is uniform because the zero-neighbor set J takes only
finitely many values. Only singleton J needs an explicit extra loss. -/
theorem bad_multiplier (hb : 0 < b) (hab : b < a) (i₀ : I) (hδ : 0 < δ) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ (J : Finset I) (z : ℝ),
      (∑ i ∈ J, if i = i₀ then b else a) ≤ z →
      (∀ i, J = {i} → (if i = i₀ then b else a)+δ ≤ z) →
      (∑ i ∈ J, if i = i₀ then b else a) ≤ r * deletionMultiplier a b z := by
  let v (i : I) := if i=i₀ then b else a
  let s (J : Finset I) := ∑ i ∈ J, v i
  let m (J : Finset I) := s J + if ∃ i, J = {i} then δ else 0
  let f (J : Finset I) := s J / deletionMultiplier a b (m J)
  have h₀ (J : Finset I) : 0 ≤ s J := by
    refine sum_nonneg fun i _ ↦ ?_
    unfold v
    split <;> linarith
  have h₁ (J : Finset I) : f J < 1 := by
    have hh : s J ≤ m J := le_add_of_nonneg_right (by split <;> linarith)
    apply (div_lt_one (Real.exp_pos _)).mpr
    by_contra! h
    obtain ⟨i,hi,he⟩ := deletion_rigidity hb hab i₀ J h hh
    have hsingle : ∃ i, J = {i} := ⟨i,hi⟩
    have hd : m J = v i + δ := by
      unfold m
      rw [ite_eq_left hsingle,hi]
      simp only [s,sum_singleton]
    have he' : m J = v i := he
    linarith only [hd,he',hδ]
  obtain ⟨J₀,_,hmax⟩ := exists_max_image univ f univ_nonempty
  have hf : 0 ≤ f J₀ := div_nonneg (h₀ _) (Real.exp_pos _).le
  refine ⟨f J₀,hf,h₁ _,?_⟩
  intro J z hs hj
  have hm : m J ≤ z := by
    unfold m
    split
    next h =>
      obtain ⟨i,he⟩ := h
      rw [he]
      simpa only [s,sum_singleton,v] using hj i he
    next => simpa only [add_zero] using hs
  have hh : s J ≤ f J₀ * deletionMultiplier a b (m J) :=
    (div_le_iff₀ (Real.exp_pos _)).mp (hmax J (mem_univ _))
  exact hh.trans (mul_le_mul_of_nonneg_left ((deletionMultiplier_strictMono hb hab).monotone hm) hf)

theorem bad_loss_scale (hb : 0 < b) (hab : b < a) (i₀ : I) (hδ : 0 < δ) (hρ : 0 < ρ) :
    ∃ k : ℕ, ∀ (J : Fin k → Finset I) (z : Fin k → ℝ),
      (∀ u, (∑ i ∈ J u, if i = i₀ then b else a) ≤ z u) →
      (∀ u i, J u = {i} → (if i = i₀ then b else a)+δ ≤ z u) →
      (∏ u, ∑ i ∈ J u, if i = i₀ then b else a) <
        ρ * ∏ u, deletionMultiplier a b (z u) := by
  obtain ⟨r,hr₀,hr₁,hr⟩ := bad_multiplier hb hab i₀ hδ
  obtain ⟨k,hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁).eventually_lt_const hρ).exists
  refine ⟨k,?_⟩
  intro J z hs hz
  have h₀ (u : Fin k) : 0 ≤ ∑ i ∈ J u, if i = i₀ then b else a := by
    refine sum_nonneg fun i _ ↦ ?_
    split <;> linarith
  have hh : r ^ Fintype.card (Fin k) < ρ*(((0:ℕ):ℝ)+1) := by simpa using hk
  simpa only [Nat.cast_zero,zero_add,div_one] using
    product_loss (k := 0) (fun u ↦ ∑ i ∈ J u, if i = i₀ then b else a) z h₀
      (fun u ↦ hr _ _ (hs u) (hz u)) hh

theorem edge_loss_scale (hb : 0 < b) (hab : b < a) (hρ : 0 < ρ) :
    ∃ (k : ℕ) (d : ℝ), 0 < d ∧ ∀ δ : ℝ, δ ≤ d →
      ∀ (c z : Fin (2*k) → ℝ), (∀ u, c u = a ∨ c u = b) →
        (∀ u, c u-δ ≤ z u) → (∏ u, c u)/((k:ℝ)+1) <
          ρ * ∏ u, deletionMultiplier a b (z u) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2/ρ)
  have hk' : 2 < ρ*((k:ℝ)+1) := by linarith only [(div_lt_iff₀ hρ).mp hk,hρ]
  have hseq := (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
    (slope a b)).rexp).pow (2*k)
  rw [mul_zero,Real.exp_zero,one_pow] at hseq
  obtain ⟨j,hj⟩ := (hseq.eventually_lt_const (show (1:ℝ) < 2 by norm_num)).exists
  let d := 1/((j:ℝ)+1)
  have hpow : Real.exp (slope a b*d)^(2*k) < 2 := hj
  refine ⟨k,d,by unfold d; positivity,?_⟩
  intro δ hδ c z hc hz
  have h₀ (u) : 0 ≤ c u := by rcases hc u with h|h <;> linarith
  have h₁ (u) : c u ≤ Real.exp (slope a b*d) * deletionMultiplier a b (z u) := by
    have he : deletionMultiplier a b (c u) = c u := by
      rcases hc u with h|h
      · rw [h,deletionMultiplier_top (hb.trans hab)]
      · rw [h,deletionMultiplier_bottom hb hab]
    have h := (deletionMultiplier_strictMono hb hab).monotone
      (show c u ≤ z u+d by linarith only [hz u,hδ])
    rw [he] at h
    refine h.trans_eq ?_
    unfold deletionMultiplier
    rw [← Real.exp_add]
    congr 1
    ring
  exact product_loss c z h₀ h₁ (by rw [Fintype.card_fin]; exact hpow.trans hk')

#print axioms bad_loss_scale
#print axioms edge_loss_scale
end
end KiwiLean.P6b.Spread
