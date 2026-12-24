import KiwiLean.R411.FrozenInterval

/-! # A reduction of the endpoint collar to the frozen class

Only comparison for functions polynomial on [0,b] remains. The two
amplitude losses cost at most twice the Taylor error times Dₖ. This
recovers the second test in (4), without a first-knot hypothesis.
-/
noncomputable section
namespace KiwiLean.R411.Collar
open Set Spline

def FrozenDominance (n k : ℕ) (L b d : ℝ) :=
  ∀ F : ℝ → ℝ, Frozen n L b F →
    ∃ G : ℝ → ℝ, Frozen n L b G ∧ |iteratedDeriv k F d| ≤ |iteratedDeriv k G 0|

def Gain (n k : ℕ) (b d : ℝ) :=
  2 * b^k * ((n-k).factorial:ℝ) * D n k / n.factorial < 1 - (1-d/b)^(n-k)

variable {n k : ℕ} {b d L : ℝ} {F : ℝ → ℝ}

theorem left_bound (hk : k < n) (hL : 2 ≤ L) (hf : IntervalAdmissible n 0 L F) :
    |iteratedDeriv k F 0| ≤ D n k := by
  have hn : 0 < n := by omega
  have hh := nodal_comparison hk _ (hf.local (le_refl 0) (by linarith)) 1
    ⟨by norm_num,le_rfl⟩ (Or.inl rfl)
  rwa [localWindow_deriv,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,add_sub_cancel_right,
    D_eval hn hk.le,abs_of_pos (by unfold D; positivity : 0 < D n k)] at hh

theorem Gain.loss_lt (h : Gain n k b d) (hk : k < n) (hb : 0 < b) :
    2 * loss n (sigma n) b * D n k + loss (n-k) (sigma n) (b-d) <
      loss (n-k) (sigma n) b := by
  have hs : 0 < sigma n := by unfold sigma; positivity
  have he := mul_lt_mul_of_pos_left h (show 0 < loss (n-k) (sigma n) b by unfold loss; positivity)
  have he' : b-d = b*(1-d/b) := by field_simp
  rw [he',loss,loss,loss,mul_pow,show b^n = b^(n-k)*b^k by rw [←pow_add,Nat.sub_add_cancel hk.le]]
  unfold loss at he
  field_simp at he ⊢
  linarith only [he]

theorem compare (hk : k < n) (hL : 2 ≤ L) (hb : b ∈ Ioc 0 L) (hd : d ∈ Icc 0 b)
    (test : Gain n k b d) (frozen : FrozenDominance n k L b d) (hf : IntervalAdmissible n 0 L F) :
    ∃ G : ℝ → ℝ, IntervalAdmissible n 0 L G ∧ |iteratedDeriv k F d| < |iteratedDeriv k G 0| := by
  have hb' : b ∈ Icc 0 L := Ioc_subset_Icc_self hb
  obtain ⟨P,hp,hu⟩ := freeze hk hf hb' hd
  obtain ⟨Q,hq,hw⟩ := frozen P hp
  obtain ⟨G,hg,he⟩ := thaw hk hq hb'
  refine ⟨G,hg,?_⟩
  have ht := test.loss_lt hk hb.1
  have hε := loss_nonneg n hb.1.le
  have h₁ := mul_le_mul_of_nonneg_left (left_bound hk hL hq.1) hε
  have h₂ := mul_le_mul_of_nonneg_left (left_bound hk hL hg) hε
  have h₃ := mul_le_mul_of_nonneg_left hw (show 0 ≤ 1 + loss n (sigma n) b by positivity)
  linarith only [hu,he,ht,h₁,h₂,h₃]

theorem small_of_frozen (hk : k < n) (hL : 2 ≤ L)
    (h : ∀ d : ℝ, 0 < d → d ≤ L/2 → NearLarge.scale n k*d < cutoffTime n k →
      ∃ b ∈ Ioc 0 L, d ≤ b ∧ Gain n k b d ∧ FrozenDominance n k L b d) :
    SmallNeighborhood n k L := by
  intro F d hf hd hd' hc _ _
  obtain ⟨b,hb,hdb,test,frozen⟩ := h d hd hd' hc
  obtain ⟨G,hg,he⟩ := compare hk hL hb ⟨hd.le,hdb⟩ test frozen hf
  exact ⟨G,hg,he.le⟩

#print axioms compare
#print axioms small_of_frozen
end KiwiLean.R411.Collar
