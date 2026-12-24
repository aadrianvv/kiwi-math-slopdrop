import KiwiLean.P5e.AnchorInsert
import KiwiLean.P5e.BonusGroups

/-! The 32 inserted blocks are sampled relative to their own starting
point. Their entire path, not just the selected chain, stays in the cap. -/
namespace KiwiLean.P5e.Bonus
open MeasureTheory Restart Set
open scoped NNReal ENNReal
noncomputable section

def capped (M : ℝ) : Set Stopped :=
  {p | ∀ t ≤ p.1, ∀ c, |p.2 t c| ≤ M}

def Insertion (τ : Path → ℝ≥0∞) (k : ℕ) (H M : ℝ) : Set Path :=
  {x | 4*H ≤ (score x 0 (clock τ x (32*k)) : ℝ) ∧
    ∀ t ≤ clock τ x (32*k), ∀ c, |x t c| ≤ 32*M}

theorem capped_meas (M : ℝ) : MeasurableSet (capped M) := by
  have he : capped M = ⋂ (t : ℝ≥0) (c : Fin 2),
      {p : Stopped | |p.2 (min t p.1) c| ≤ M} := by
    ext p
    simp only [capped,mem_ofPred_eq,mem_iInter]
    exact ⟨fun h t c ↦ h _ (min_le_right t _) c,fun h t ht c ↦
      by simpa only [min_eq_left ht] using h t c⟩
  rw [he]
  apply IsClosed.measurableSet
  exact isClosed_iInter fun t ↦ isClosed_iInter fun c ↦
    isClosed_le (show Continuous (fun p : Stopped ↦ |p.2 (min t p.1) c|) by fun_prop)
      continuous_const

variable {τ : Path → ℝ≥0∞} {x : Path} {k : ℕ} {H M : ℝ} {μ : Measure Path}

theorem insertion_meas (P : Pieces μ (parts τ)) (k : ℕ) (H M : ℝ) :
    MeasurableSet (Insertion τ k H M) := by
  have hm : Measurable (fun x ↦ clock τ x (32*k)) :=
    Finset.measurable_fun_sum (Finset.range (32*k)) (fun i _ ↦ (P.meas i).fst)
  have he := (measurable_of_countable (fun n : ℕ ↦ (n:ℝ))).comp
    (measurable_score measurable_id measurable_const hm (s := fun _ ↦ 0))
  exact (measurableSet_le measurable_const he).inter
    ((capped_meas (32*M)).preimage (hm.prodMk measurable_id))

theorem Records.cap {p : Stopped} {s t : ℝ≥0} (h : Records p x s t)
    (hc : p ∈ capped M) {u : ℝ≥0} (hs : s ≤ u) (ht : u ≤ t) (c : Fin 2) :
    |x u c| ≤ M + |x s c| := by
  have hi : u-s ≤ p.1 := tsub_le_iff_right.mpr (by rw [add_comm,h.1]; exact ht)
  have he := h.coord _ hi c
  rw [add_tsub_cancel_of_le hs] at he
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add (hc _ hi c) le_rfl)

def blockCap (k : ℕ) (M : ℝ) := merge k ⁻¹' capped M

theorem blockCap_meas (k : ℕ) (M : ℝ) : MeasurableSet (blockCap k M) :=
  (capped_meas M).preimage (merge_meas k)

theorem stack (h : GoodSteps τ x) (hx : x 0 = 0) (hM : 0 ≤ M) (n : ℕ)
    (hs : ∀ i < n, H/8 ≤ reward (parts τ) (anchoredPay k) (i*k) x ∧
      gather (parts τ) (i*k) k x ∈ blockCap k M) :
    (n:ℝ)*(H/8) ≤ (score x 0 (clock τ x (n*k)) : ℝ) ∧
    ∀ t ≤ clock τ x (n*k), ∀ c, |x t c| ≤ (n:ℝ)*M := by
  induction n with
  | zero =>
    simp [hx]
  | succ n ih =>
    obtain ⟨hp,hq⟩ := ih (fun i hi ↦ hs i (by omega))
    obtain ⟨hr,hb⟩ := hs n (by omega)
    rw [reward_score τ hx] at hr
    rw [Nat.cast_succ,Nat.succ_mul]
    constructor
    · have ha₀ := h.path 0 (n*k)
      rw [clock_zero,zero_add] at ha₀
      have ha := ha₀.concat_score (h.path (n*k) k)
      rw [add_mul,one_mul]
      refine (add_le_add hp hr).trans ?_
      rw [← Nat.cast_add]
      exact Nat.cast_le.mpr ha
    intro t ht c
    rw [add_mul,one_mul]
    rcases le_total t (clock τ x (n*k)) with hle|hle
    · exact (hq t hle c).trans (le_add_of_nonneg_right hM)
    have hrec := records_merge τ hx (n*k) k
    rw [add_comm]
    exact (hrec.cap hb hle ht c).trans (add_le_add le_rfl (hq _ le_rfl c))

private theorem probReal_le_of_ae [IsProbabilityMeasure μ] {S T : Set Path}
    (h : ∀ᵐ x ∂μ, x ∈ S → x ∈ T) : μ.real S ≤ μ.real T :=
  ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae h)

theorem insertion_lower (P : Pieces μ (parts τ))
    (h : ∀ᵐ x ∂μ, x 0 = 0 ∧ GoodSteps τ x)
    (hH : 0 < H) (hM : 0 ≤ M)
    (hp : 1/4 ≤ normalized μ (parts τ) (anchoredPay k) H)
    (hc : μ.real {x : Path | ∃ t ≤ clock τ x k, ∃ c, M < |x t c|} ≤ 1/16) :
    (1/16:ℝ)^32 ≤ μ.real (Insertion τ k H M) := by
  have : IsProbabilityMeasure μ := P.indep.isProbabilityMeasure
  have hcap : μ.real (gather (parts τ) 0 k ⁻¹' blockCap k M)ᶜ ≤ 1/16 := by
    refine le_trans (probReal_le_of_ae ?_) hc
    filter_upwards [h] with x hx
    intro hbad
    by_contra hgood
    change ¬ ∃ t ≤ clock τ x k, ∃ c, M < |x t c| at hgood
    push Not at hgood
    apply hbad
    have hg := records_merge τ hx.1 0 k
    rw [clock_zero,zero_add] at hg
    have ht := hg.1
    rw [zero_add] at ht
    intro u hu c
    rw [hg.2 u hu,zero_add,hx.1,sub_zero]
    exact hgood u (hu.trans_eq ht) c
  refine (P.insert_thirty_two (anchoredPay_meas k) anchoredPay_nonneg hH hp
    (blockCap_meas k M) hcap).trans (probReal_le_of_ae ?_)
  filter_upwards [h] with x hx
  intro hs
  obtain ⟨hr,ht⟩ := stack (k := k) (H := H) hx.2 hx.1 hM 32 hs
  rw [show ((32:ℕ):ℝ) = 32 by norm_num] at hr ht
  exact ⟨by linarith only [hr],ht⟩

#print axioms stack
#print axioms insertion_lower
end
end KiwiLean.P5e.Bonus