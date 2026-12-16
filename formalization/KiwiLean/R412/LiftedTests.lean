import KiwiLean.R412.ClockScales

/-!
# R412: the large-direction argument on a chosen lift

The directional sum, not an individual small lift of the base
distance, enters both tests. Every active comparison is against
the actual directional pseudometric constructed from the two
selected nets. The large-scale input is precisely a bound on the
number of terms and the base LP lower comparison on this path.
-/

set_option autoImplicit false
open Finset
noncomputable section

namespace KiwiLean.R412.Threshold

structure LiftEdge (X I : Type*) (D K : ℝ) where
  n : ℕ
  chain : Chain X n D
  family : Family I X
  signs : chain.Signs
  load : chain.Payable family K
  src : X
  dst : X

namespace LiftEdge

variable {X I E : Type*} {D K s lam α b : ℝ}

def sigma (e : LiftEdge X I D K) := pdist e.chain.metric e.src e.dst

def remote (e : LiftEdge X I D K) := e.chain.ended e.src ∨ e.chain.ended e.dst ∨
  10000*D ≤ |e.chain.ρ e.src - e.chain.ρ e.dst|

def step (hs : 0 ≤ s) (hl : 0 < lam) (hb : 0 < b) (e : LiftEdge X I D K) :=
  pdist (e.chain.eta e.family hs hl hb K) e.src e.dst

theorem large_term {c : ℝ} (hc : 0 < c) (hb : 0 < b) (T : Finset E)
    (ht : (T.card : ℝ) ≤ b) (f : E → ℝ) (h : c ≤ ∑ e ∈ T, f e) :
    ∃ e ∈ T, c/b ≤ f e := by
  by_contra! hsmall
  rcases T.eq_empty_or_nonempty with h0|hn
  · rw [h0,sum_empty] at h
    exact hc.not_ge h
  · have hh := sum_lt_sum_of_nonempty hn hsmall
    rw [sum_const,nsmul_eq_mul] at hh
    exact (h.trans_lt hh).not_ge ((mul_le_mul_of_nonneg_right ht (div_nonneg hc.le hb.le)).trans
      (mul_div_cancel₀ _ hb.ne').le)

variable {T : Finset E} {F : E → LiftEdge X I D K}

theorem fine_path (hs : 0 ≤ s) (hl : 0 < lam) (hb : 0 < b) (hk : 0 < K)
    (ht : (T.card : ℝ) ≤ b) (hr : ∀ i ∈ T, (F i).remote)
    (h : lam ≤ ∑ i ∈ T, (F i).sigma) :
    8 * clockV s lam b ≤ (∑ i ∈ T, step hs hl hb (F i))/b := by
  obtain ⟨i,hi,hu⟩ := large_term hl hb T ht _ h
  have hh := (F i).chain.eta_fine (F i).signs hs hl hb hk (F i).load (hr i hi) hu
  apply (le_div_iff₀ hb).mpr
  rw [show 8 * clockV s lam b * b = 8*b*clockV s lam b by ring]
  exact hh.trans (single_le_sum (f := fun j => step hs hl hb (F j))
    (fun _ _ => pdist_nn ..) hi)

theorem coarse_path (hs : 0 ≤ s) (hl : 0 < lam) (ha : 0 < α) (hb : 1 ≤ b) (hk : 0 < K)
    (ht : (T.card : ℝ) ≤ b) (hz : ∀ i ∈ T, (F i).chain.suppressed lam (F i).src)
    (hscale : lam = α/(100000*b)) (h : α/2 ≤ ∑ i ∈ T, (F i).sigma) :
    4 * clockV s lam b ≤ (∑ i ∈ T, step hs hl (zero_lt_one.trans_le hb) (F i))/b := by
  have hb' := zero_lt_one.trans_le hb
  obtain ⟨i,hi,hu⟩ := large_term (show 0 < α/2 by positivity) hb' T ht _ h
  rw [div_div] at hu
  have hh := (F i).chain.eta_coarse (F i).signs hs hl hb hk (F i).load (hz i hi) hscale hu
  apply (le_div_iff₀ hb').mpr
  rw [show 4 * clockV s lam b * b = 4*b*clockV s lam b by ring]
  exact hh.trans (single_le_sum (f := fun j => step hs hl hb' (F j))
    (fun _ _ => pdist_nn ..) hi)

end LiftEdge

end KiwiLean.R412.Threshold
