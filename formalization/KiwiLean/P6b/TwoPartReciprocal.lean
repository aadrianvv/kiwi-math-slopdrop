import KiwiLean.P6b.TwoPartPlacements
import KiwiLean.P6b.TwoPartPooling
import KiwiLean.P6b.ShuffleUniform

/-! Uniform reciprocal-count correction. The total deficit may diverge;
only finitely many conditional prefix probabilities are ever needed. -/
namespace KiwiLean.P6b.TwoPart
open KiwiLean.P6a Finset Filter Topology
open scoped Classical
noncomputable section

def ShuffleLower (n j K D H : ℕ) (b ε : ℝ) : Prop :=
  ∀ r ≤ H, ∀ B ⊆ range n, B.card = r → ∀ c : Bool,
    (1-ε)*b^r ≤ ((((range n).powersetCard j).filter
      (fun S ↦ forced c B S ∧ S ∉ failures n j K D)).card:ℝ) / n.choose j

theorem shuffle_lower_eventual {N J K D : ℕ → ℕ} {a b d ε : ℝ}
    (hb : 0 < b) (hb₁ : b ≤ a) (hb₂ : b ≤ 1-a)
    (hN : Tendsto N atTop atTop)
    (hJ : Tendsto (fun n ↦ (J n:ℝ)/N n) atTop (𝓝 a))
    (hK : Tendsto (fun n ↦ (K n:ℝ)/N n) atTop (𝓝 (1/2)))
    (hD : Tendsto (fun n ↦ (D n:ℝ)/N n) atTop (𝓝 d))
    (hJf : ∀ᶠ n in atTop, 2 ≤ J n ∧ J n ≤ N n)
    (hKf : ∀ᶠ n in atTop, K n ≤ N n)
    (hd₁ : d < a/2) (hd₂ : d < (1-a)/2)
    (H : ℕ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ShuffleLower (N n) (J n) (K n) (D n) H b ε := by
  have ha := hb.trans_le hb₁
  have ha' : a < 1 := by linarith
  have hh (r : Fin (H+1)) := forced_good_uniform ha ha' hN hJ hK hD hJf hKf hd₁ hd₂
    r.val (show 0 < ε*b^r.val by positivity)
  filter_upwards [eventually_all.mpr hh] with n hn
  intro r hr B hB hBr c
  obtain ⟨hl,hu⟩ := hn ⟨r,Nat.lt_succ_of_le hr⟩ B hB hBr
  cases c
  · refine ((show (1-ε)*b^r ≤ (1-a)^r-ε*b^r by
      linarith only [pow_le_pow_left₀ hb.le hb₂ r]).trans hu).trans ?_
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro S hS
    obtain ⟨hm,hf,hg⟩ := mem_filter.mp hS
    exact mem_filter.mpr ⟨hm,hf,hg⟩
  · refine ((show (1-ε)*b^r ≤ a^r-ε*b^r by
      linarith only [pow_le_pow_left₀ hb.le hb₁ r]).trans hl).trans ?_
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro S hS
    obtain ⟨hm,hf,hg⟩ := mem_filter.mp hS
    exact mem_filter.mpr ⟨hm,hf,hg⟩

variable {V : Type} [PartialOrder V] [Fintype V] [DecidableEq V]
    {m j q D K H h : ℕ} {b ε : ℝ}

theorem placement_lower (e : Core m j ⊕ Fin q ≃ V) (hc : SparseChains e D)
    (hi : StrictMono (returned e)) (hs : Separated e)
    (hH : H < m+j) (hK : K ≤ m+j) (hh : h ≤ ∑ z, lengthAt e z)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hε : ε ≤ 1)
    (hsh : ShuffleLower (m+j) j K D H b ε) :
    (1-ε)*series b (min h H) ≤ (extensions V:ℝ) / (m+j).choose j := by
  let L := fun z ↦ min H (lengthAt e z)
  let C := ((m+j).choose j:ℝ)
  let A := fun u ↦ ((available e K D u).card:ℝ)/C
  have hbase : 1-ε ≤ A none := by
    have hh' := hsh 0 (Nat.zero_le H) ∅ (empty_subset _) card_empty true
    simpa [A,C,available,compatible,forced] using hh'
  have hex (z : Fin q × Bool) (s : ℕ) (hs : s ∈ range (L z)) :
      (1-ε)*b^(s+1) ≤ A (some ⟨z,s⟩) := by
    have h₀ : s+1 ≤ H := (mem_range.mp hs).trans_le (min_le_left _ _)
    obtain ⟨h₁,h₂⟩ := block_bounds e z.1 (h₀.trans hH.le)
    exact hsh _ h₀ _ h₁ h₂ z.2
  have hmove : 1-ε + ∑ z, (1-ε)*extra b (L z) ≤ ∑ u ∈ moves e H, A u := by
    rw [moves, sum_insertNone, sum_sigma]
    refine add_le_add hbase (sum_le_sum fun z _ ↦ ?_)
    rw [extra,mul_sum]
    exact sum_le_sum (hex z)
  have hc' : (∑ u ∈ moves e H, ((available e K D u).card:ℝ)) ≤ (extensions V:ℝ) := by
    exact_mod_cast placement_count e hc hi hs hH hK
  calc
    _ ≤ (1-ε)*(1+∑ z, extra b (L z)) :=
      mul_le_mul_of_nonneg_left (pooled_extra _ _ hb hb' hh) (sub_nonneg.mpr hε)
    _ ≤ ∑ u ∈ moves e H, A u := by rw [mul_add,mul_one,mul_sum]; exact hmove
    _ ≤ _ := by
      unfold A C
      rw [← sum_div]
      exact div_le_div_of_nonneg_right hc' (by positivity)

theorem reciprocal_core_bound {M J K D : ℕ → ℕ} {a b d τ : ℝ}
    (hb : 0 < b) (hb₁ : b ≤ a) (hb₂ : b ≤ 1-a)
    (hN : Tendsto (fun n ↦ M n+J n) atTop atTop)
    (hJ : Tendsto (fun n ↦ (J n:ℝ)/(M n+J n:ℕ)) atTop (𝓝 a))
    (hK : Tendsto (fun n ↦ (K n:ℝ)/(M n+J n:ℕ)) atTop (𝓝 (1/2)))
    (hD : Tendsto (fun n ↦ (D n:ℝ)/(M n+J n:ℕ)) atTop (𝓝 d))
    (hJf : ∀ᶠ n in atTop, 2 ≤ J n)
    (hKf : ∀ᶠ n in atTop, K n ≤ M n+J n)
    (hd₁ : d < a/2) (hd₂ : d < (1-a)/2)
    (hτ : 0 < τ) (hτ' : τ < 1) :
    ∀ᶠ n in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] [PartialOrder V]
      {q h : ℕ} (e : Core (M n) (J n) ⊕ Fin q ≃ V),
      SparseChains e (D n) → StrictMono (returned e) → Separated e →
      h ≤ ∑ z, lengthAt e z →
      (1-τ)*series b h ≤ (extensions V:ℝ) / (M n+J n).choose (J n) := by
  have hb' : b < 1 := by linarith
  have hτ₂ : τ/2 < 1 := by linarith
  obtain ⟨H,hH⟩ := series_truncate hb.le hb' (half_pos hτ) hτ₂
  have hh := shuffle_lower_eventual hb hb₁ hb₂ hN hJ hK hD
    (hJf.mono fun n hn ↦ ⟨hn,Nat.le_add_left _ _⟩) hKf hd₁ hd₂ H (half_pos hτ)
  filter_upwards [hh,hN.eventually (eventually_gt_atTop H),hKf] with n hsh hn hkn
  intro V _ _ _ q h e hc hi hs he
  refine le_trans ?_ (placement_lower e hc hi hs hn hkn he hb.le hb'.le hτ₂.le hsh)
  have hnon : 0 ≤ series b h := sum_nonneg fun _ _ ↦ pow_nonneg hb.le _
  have hx : 1-τ ≤ (1-τ/2)*(1-τ/2) := by nlinarith [sq_nonneg τ]
  refine (mul_le_mul_of_nonneg_right hx hnon).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hH h) (by linarith)

#print axioms placement_lower
#print axioms reciprocal_core_bound
end
end KiwiLean.P6b.TwoPart
