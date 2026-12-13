import KiwiLean.P6b.SpreadTaylor
import KiwiLean.P6b.SpreadParts

/-! Initial split, available normalized slack, and the two class shifts. -/
namespace KiwiLean.P6b.Spread
open Filter
open scoped Topology
noncomputable section

variable {N q r j ℓ : ℕ → ℕ} {a b x : ℕ → ℝ} {a₀ b₀ d u : ℝ} {s : ℕ}

theorem split_limits {t : ℕ} (ht : 0 < t)
    (hN : Tendsto N atTop atTop)
    (he : ∀ᶠ i in atTop, t*q i+r i+j i = N i)
    (hr : ∀ i, r i < t)
    (hm : ∀ᶠ i in atTop, (t:ℝ)*a i+b i = 1)
    (hd : Tendsto (fun i ↦ (j i:ℝ)-(N i:ℝ)*b i) atTop (𝓝 d)) :
    Tendsto (fun i ↦ ((q i:ℝ)-(N i:ℝ)*a i)/Real.sqrt (N i)) atTop (𝓝 0) ∧
    Tendsto (fun i ↦ (r i:ℝ)/Real.sqrt (N i)) atTop (𝓝 0) := by
  have hn : Tendsto (fun i ↦ (N i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hn' := Real.tendsto_sqrt_atTop.comp hn
  have hr' : Tendsto (fun i ↦ (r i:ℝ)/Real.sqrt (N i)) atTop (𝓝 0) := by
    refine squeeze_zero (fun i ↦ by positivity) (fun i ↦ ?_) (hn'.const_div_atTop (t:ℝ))
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hr i).le) (Real.sqrt_nonneg _)
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have hh := ((hr'.add (hd.div_atTop hn')).neg).div_const (t:ℝ)
  rw [add_zero,neg_zero,zero_div] at hh
  refine ⟨hh.congr' ?_,hr'⟩
  filter_upwards [he,hm] with i h₁ h₂
  have h := split_identity h₁ h₂
  simp only [Function.comp_apply,← add_div,← neg_div]
  have hh' : -((r i:ℝ) + ((j i:ℝ)-(N i:ℝ)*b i)) / (t:ℝ) =
      (q i:ℝ)-(N i:ℝ)*a i := by
    rw [div_eq_iff ht'.ne']
    linarith only [h]
  rw [div_right_comm,hh']

theorem cash_limit (s : ℕ)
    (hN : Tendsto N atTop atTop) (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀))
    (hd : Tendsto (fun i ↦ (j i:ℝ)-(N i:ℝ)*b i) atTop (𝓝 d))
    (hq : Tendsto (fun i ↦ ((q i:ℝ)-(N i:ℝ)*a i)/Real.sqrt (N i)) atTop (𝓝 0))
    (hr : Tendsto (fun i ↦ (r i:ℝ)/Real.sqrt (N i)) atTop (𝓝 0)) :
    Tendsto (fun i ↦ cash s (N i) (a i) (b i) ((q i:ℝ)-(N i:ℝ)*a i) (r i)
      ((j i:ℝ)-(N i:ℝ)*b i)) atTop (𝓝 ((a₀-b₀)*d)) := by
  have hn : Tendsto (fun i ↦ (N i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have h₁ := hd.div_atTop (Real.tendsto_sqrt_atTop.comp hn)
  have h₂ := (((hq.pow 2).const_mul ((s:ℝ)+1)).add ((hq.add hr).pow 2)).add (h₁.pow 2)
  simpa [cash,add_div] using ((ha.sub hb).mul hd).sub (h₂.div_const 2)

theorem fits_eventually
    (hN : Tendsto N atTop atTop) (ha : Tendsto a atTop (𝓝 a₀)) (ha' : 0 < a₀)
    (hq : Tendsto (fun i ↦ ((q i:ℝ)-(N i:ℝ)*a i)/Real.sqrt (N i)) atTop (𝓝 0))
    (hℓ : Tendsto (fun i ↦ (ℓ i:ℝ)/Real.sqrt (N i)) atTop (𝓝 u)) :
    ∀ᶠ i in atTop, ℓ i ≤ q i + r i := by
  have hn : Tendsto (fun i ↦ (N i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have h₁ := mass_limit (X := fun i ↦ (q i:ℝ)) hn ha hq
  have h₂ : Tendsto (fun i ↦ (ℓ i:ℝ)/N i) atTop (𝓝 0) := by
    refine mass_limit (X := fun i ↦ (ℓ i:ℝ)) (u := u) hn tendsto_const_nhds ?_
    simpa using hℓ
  filter_upwards [h₁.eventually_const_lt (half_lt_self ha'),h₂.eventually_lt_const (half_pos ha'),
    hN.eventually (eventually_gt_atTop 0)] with i hi hj hk
  have hl := (div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hk)).mp (hj.trans hi)
  exact (Nat.cast_lt.mp hl).le.trans (Nat.le_add_right _ _)

theorem shifts (s : ℕ) (hN : Tendsto N atTop atTop)
    (hd : Tendsto (fun i ↦ (j i:ℝ)-(N i:ℝ)*b i) atTop (𝓝 d))
    (hq : Tendsto (fun i ↦ ((q i:ℝ)-(N i:ℝ)*a i)/Real.sqrt (N i)) atTop (𝓝 0))
    (hr : Tendsto (fun i ↦ (r i:ℝ)/Real.sqrt (N i)) atTop (𝓝 0))
    (hℓ : Tendsto (fun i ↦ (ℓ i:ℝ)/Real.sqrt (N i)) atTop (𝓝 u))
    (hf : ∀ᶠ i in atTop, ℓ i ≤ q i + r i) (k : Fin (s+2+1)) :
    Tendsto (fun i ↦ ((parts s (q i) (r i) (j i) (ℓ i) k:ℝ) -
      (N i:ℝ)*(if k=Fin.last (s+2) then b i else a i))/Real.sqrt (N i))
      atTop (𝓝 (blocks s 0 u (-u) 0 k)) := by
  have hn : Tendsto (fun i ↦ (N i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  refine Fin.lastCases ?_ (fun k ↦ ?_) k
  · simpa [parts,blocks] using hd.div_atTop (Real.tendsto_sqrt_atTop.comp hn)
  refine Fin.lastCases ?_ (fun k ↦ ?_) k
  · have hh := (hq.add hr).sub hℓ
    rw [add_zero,zero_sub] at hh
    simp only [blocks,Fin.snoc_castSucc,Fin.snoc_last]
    refine hh.congr' ?_
    filter_upwards [hf] with i hi
    simp [parts,blocks,Nat.cast_sub hi]
    ring
  refine Fin.lastCases ?_ (fun _ ↦ ?_) k
  · have hh := hq.add hℓ
    rw [zero_add] at hh
    simp only [blocks,Fin.snoc_castSucc,Fin.snoc_last]
    refine hh.congr' ?_
    filter_upwards with i
    simp [parts,blocks]
    ring
  · simpa [parts,blocks] using hq

#print axioms shifts
end
end KiwiLean.P6b.Spread
