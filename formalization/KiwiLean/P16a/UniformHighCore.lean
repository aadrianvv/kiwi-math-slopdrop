module

public import KiwiLean.P16a.SupportPairs
public import KiwiLean.P16a.ThinBounds

/-! Iteration with an explicit gain and rounded powers. -/

@[expose] public section
namespace KiwiLean.P16a
open Finset Filter Real
open scoped Nat.Prime

/-- After i selections the total size is at most iL and the surplus is at
least i times the per-step gain. This absorbs the final overshoot even when
the allowed selection size is larger than the square root of the target. -/
theorem witness_iterate_gain {L r g : ℕ} {A : Finset ℕ} (hg : 0 < g) (hL : L^2 ≤ r*g)
    (hstep : ∀ B ⊆ A, A.card ≤ B.card + r →
      ∃ X ⊆ B, X.card ≤ L ∧ (X.biUnion Nat.primeFactors).card + g ≤ X.card) :
    Witness A r := by
  have build (j : ℕ) (hj : j ≤ r+1) :
      ∃ Y ⊆ A, j ≤ Y.card ∧ Y.card ≤ r+L ∧
        ∃ i : ℕ, Y.card ≤ i*L ∧ (Y.biUnion Nat.primeFactors).card + i*g ≤ Y.card := by
    induction j with
    | zero => exact ⟨∅,empty_subset _,by simp,by simp,0,by simp,by simp⟩
    | succ j ih =>
      obtain ⟨Y,hY,hjY,hu,i,hc,hs⟩ := ih (by omega)
      by_cases h : j < Y.card
      · exact ⟨Y,hY,h,hu,i,hc,hs⟩
      have hB := card_sdiff_add_card_eq_card hY
      obtain ⟨X,hX,hx,hxs⟩ := hstep (A \ Y) sdiff_subset (by omega)
      have hd : Disjoint Y X := disjoint_sdiff.mono_right hX
      have he := card_union_of_disjoint hd
      refine ⟨Y ∪ X,union_subset hY (hX.trans sdiff_subset),by omega,by omega,i+1,?_,?_⟩
      · rw [Nat.succ_mul, he]
        exact Nat.add_le_add hc hx
      · rw [union_biUnion, Nat.succ_mul]
        have := card_union_le (Y.biUnion Nat.primeFactors) (X.biUnion Nat.primeFactors)
        omega
  obtain ⟨Y,hY,hj,hu,i,hc,hs⟩ := build (r+1) le_rfl
  have hi : L < i*g := by
    by_contra! h
    have hh : Y.card * g ≤ r*g := calc
      _ ≤ i*L*g := Nat.mul_le_mul_right _ hc
      _ = i*g*L := mul_right_comm _ _ _
      _ ≤ L^2 := by rw [sq]; exact Nat.mul_le_mul_right _ h
      _ ≤ _ := hL
    have := Nat.le_of_mul_le_mul_right hh hg
    omega
  obtain ⟨Z,hZ,hz⟩ := exists_subset_card_eq hj
  exact witness_iff.mpr ⟨Z,hZ.trans hY,hz,
    (card_le_card (biUnion_subset.mpr fun x hx p hp ↦
      mem_biUnion.mpr ⟨x,hZ hx,hp⟩)).trans (by omega)⟩

namespace Uniform

variable {n t : ℕ} {θ δ b c : ℝ}

/-- δ is small, and a shift by δ in an exponent absorbs a fixed factor. -/
theorem high_scale :
    ∀ᶠ n : ℕ in atTop, let δ := log (log n) / log n
      1 < (n:ℝ) ∧ 0 < δ ∧ δ ≤ 1/1000 ∧ 3 ≤ (n:ℝ)^δ := by
  filter_upwards [Thin.eventually_large 0 (by norm_num : (0:ℝ) < 1 / 1000),
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 3] with n hn hlog
  change 3 ≤ log n at hlog
  have hl : 0 < log n := by linarith
  refine ⟨by linarith only [hn.base], div_pos (log_pos (by linarith)) hl, ?_, ?_⟩
  · rw [div_le_iff₀ hl, ← log_rpow hn.pos]
    apply log_le_log hl
    have := hn.log
    norm_num at this
    linarith
  rw [rpow_def_of_pos hn.pos, mul_div_cancel₀ _ hl.ne', exp_log hl]
  exact hlog

private theorem floor_shift {a : ℝ} (hn : 1 ≤ (n:ℝ)) (hδ : 3 ≤ (n:ℝ)^δ)
    (ha : δ ≤ a) : (n:ℝ)^(a-δ) ≤ (⌊(n:ℝ)^a⌋₊:ℝ) := by
  have hn' : 0 < (n:ℝ) := by linarith
  have h₁ := one_le_rpow hn (sub_nonneg.mpr ha)
  have h₂ := mul_le_mul_of_nonneg_left hδ (rpow_pos_of_pos hn' (a-δ)).le
  rw [← rpow_add hn', sub_add_cancel] at h₂
  linarith only [h₁,h₂,Nat.lt_floor_add_one ((n:ℝ)^a)]

theorem floor_product (hn : 1 ≤ (n:ℝ)) (hδ : 3 ≤ (n:ℝ)^δ)
    (hb : δ ≤ b) (hc : b + 14*δ ≤ c) (hδ' : 0 < δ) :
    ⌊(n:ℝ)^(b + 6*δ)⌋₊^2 ≤ ⌊(n:ℝ)^c⌋₊ * ⌊(n:ℝ)^b⌋₊ := by
  have hn' : 0 < (n:ℝ) := by linarith
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul, Nat.cast_pow, sq]
  refine le_trans (mul_self_le_mul_self (by positivity) (Nat.floor_le (by positivity))) ?_
  refine le_trans ?_ (mul_le_mul (floor_shift hn hδ (by linarith : δ ≤ c))
    (floor_shift hn hδ hb) (by positivity) (by positivity))
  rw [← rpow_add hn', ← rpow_add hn']
  exact rpow_le_rpow_of_exponent_le hn (by linarith)

/-- Uniform direct thinning specialized to the type of pair labels. -/
def DirectPairs (n : ℕ) (δ : ℝ) : Prop :=
  ∀ (θ b : ℝ), 1/3 ≤ θ → θ ≤ 1 → D θ + 100*δ ≤ b → b ≤ θ-10*δ →
    ∀ (E : Finset (Finset ℕ)) (P : Finset ℕ → Finset ℕ),
      (n:ℝ)^θ ≤ E.card →
      (∀ i ∈ E, ∀ z ∈ P i, 1 ≤ z ∧ (z:ℝ) ≤ (n:ℝ)^(θ-10*δ)) →
      (∀ i ∈ E, ∏ z ∈ P i, z ≤ n) →
      ∃ A ⊆ E, (A.biUnion P).card + ⌊(n:ℝ)^b⌋₊ ≤ A.card ∧
        (A.card:ℝ) ≤ (n:ℝ)^(b+5*δ)

/-- One application of thinning to the pair labels. The removal of huge
prime factors is reversed without losing surplus. -/
theorem DirectPairs.step (hd : DirectPairs n δ) (hn : 1 ≤ (n:ℝ)) (hδ : 3 ≤ (n:ℝ)^δ)
    (hδ' : 0 < δ) (hθ : 1/2 ≤ θ-10*δ) (hθ' : θ ≤ 1)
    (hb : D θ + 100*δ ≤ b) (hb' : b ≤ θ-10*δ) {A : Finset ℕ}
    (hA : A ⊆ Icc 1 n)
    (hcount : ((A.biUnion Nat.primeFactors \ Nat.primesLE n.sqrt).card:ℝ) +
      2*(n:ℝ)^θ ≤ A.card) :
    ∃ X ⊆ A, X.card ≤ ⌊(n:ℝ)^(b+6*δ)⌋₊ ∧
      (X.biUnion Nat.primeFactors).card + ⌊(n:ℝ)^b⌋₊ ≤ X.card := by
  obtain ⟨E,hE⟩ := exists_pairs hA
  have he : (n:ℝ)^θ ≤ E.card := by
    have hh := Nat.cast_le (α := ℝ) |>.mpr hE.count
    push_cast at hh
    linarith only [hh,hcount]
  have hc : ∀ i ∈ E, ∀ z ∈ pairSupport n i, 1 ≤ z ∧ (z:ℝ) ≤ (n:ℝ)^(θ-10*δ) := by
    intro i _ z hz
    have hmem := pairSupport_subset n i hz
    refine ⟨(Nat.prime_of_mem_primesLE hmem).pos,?_⟩
    have hle := Nat.cast_le (α := ℝ) |>.mpr (Nat.le_of_mem_primesLE hmem)
    rw [← Real.nat_floor_real_sqrt_eq_nat_sqrt] at hle
    apply le_trans (hle.trans (Nat.floor_le (Real.sqrt_nonneg _)))
    rw [sqrt_eq_rpow]
    exact rpow_le_rpow_of_exponent_le hn hθ
  obtain ⟨T,hT,hg,hs⟩ := hd θ b (by linarith) hθ' hb hb' E (pairSupport n) he hc hE.prod
  obtain ⟨X,hX,hx,hsmall⟩ := hE.lift hT
  refine ⟨X,hX,hx.trans (Nat.le_floor ?_),by omega⟩
  rw [Nat.cast_mul, Nat.cast_ofNat, show b+6*δ = δ+(b+5*δ) by ring,
    rpow_add (by linarith : 0 < (n:ℝ))]
  exact mul_le_mul (by linarith only [hδ]) hs (by positivity) (by positivity)

/-- The target exponent c leaves room both for the cost of the lifted
labels and for every previous removal from the original family. -/
theorem DirectPairs.forces (hd : DirectPairs n δ) (hn : 1 ≤ (n:ℝ)) (hδ : 3 ≤ (n:ℝ)^δ)
    (hδ' : 0 < δ) (hθ : 1/2 ≤ θ-10*δ) (hθ' : θ ≤ 1)
    (hb : D θ + 100*δ ≤ b) (hb' : b ≤ θ-10*δ)
    (hc : b + 14*δ ≤ c) (hc' : c ≤ θ) (ht : (n:ℝ)^(θ+δ) ≤ t) :
    Forces (π n+t) n ⌊(n:ℝ)^c⌋₊ := by
  have hn' : 0 < (n:ℝ) := by linarith
  have hb₀ : δ ≤ b := by linarith only [hb,hδ',D_nonneg θ]
  have hg : 0 < ⌊(n:ℝ)^b⌋₊ := Nat.floor_pos.mpr (one_le_rpow hn (hδ'.le.trans hb₀))
  intro A hA ha
  apply witness_iterate_gain hg (floor_product hn hδ hb₀ hc hδ')
  intro B hB hcard
  have hBn := hB.trans hA
  apply hd.step hn hδ hδ' hθ hθ' hb hb' hBn
  have hsub : B.biUnion Nat.primeFactors \ Nat.primesLE n.sqrt ⊆ Nat.primesLE n :=
    sdiff_subset.trans (biUnion_subset.mpr fun _ hx ↦ primeFactors_subset hBn hx)
  have hh := (card_le_card hsub).trans_eq (Nat.primesLE_card_eq_primeCounting n)
  have hres : (B.biUnion Nat.primeFactors \ Nat.primesLE n.sqrt).card + t ≤
      B.card + ⌊(n:ℝ)^c⌋₊ := by omega
  have hres' := (Nat.cast_le (α := ℝ)).mpr hres
  push_cast at hres'
  have hu := (Nat.floor_le (rpow_pos_of_pos hn' c).le).trans (rpow_le_rpow_of_exponent_le hn hc')
  rw [rpow_add hn'] at ht
  have hlo := (mul_le_mul_of_nonneg_left hδ (rpow_pos_of_pos hn' θ).le).trans ht
  linarith only [hres',hu,hlo]

/-- A one-δ decrease of the density gives enough labels after each step.
The Lipschitz bound controls the change of the optimal exponent. -/
theorem DirectPairs.forces_high (hd : DirectPairs n δ) (hn : 1 ≤ (n:ℝ))
    (hδ : 3 ≤ (n:ℝ)^δ) (hδ' : 0 < δ) (hδ₁ : δ ≤ 1/1000)
    (hθ : 1/2 + 30*δ ≤ θ) (hθ' : θ ≤ 1) (ht : (n:ℝ)^θ ≤ t) :
    Forces (π n+t) n ⌊(n:ℝ)^(D θ + 200*δ)⌋₊ := by
  have hh : 1/2 ≤ θ-δ := by linarith
  have hu := antitone_D hh
  rw [D_eq_three (θ := 1/2) (by norm_num)] at hu
  have hl := lipschitz_D.dist_le_mul (θ-δ) θ
  rw [Real.dist_eq,Real.dist_eq,sub_right_comm θ δ θ,sub_self,zero_sub,abs_neg,
    abs_of_pos hδ'] at hl
  norm_num at hl
  have hD := (le_abs_self _).trans hl
  have ha := antitone_D (sub_le_self θ hδ'.le)
  refine hd.forces (θ := θ-δ) hn hδ hδ' (by linarith) (by linarith)
    (le_refl (D (θ-δ) + 100*δ)) ?_ ?_ ?_ ?_
  · linarith
  · linarith
  · linarith
  · rwa [sub_add_cancel]

theorem DirectPairs.high_upper (hd : DirectPairs n δ) (hn : 1 < (n:ℝ))
    (hδ : 3 ≤ (n:ℝ)^δ) (hδ' : 0 < δ) (hδ₁ : δ ≤ 1/1000)
    (ht : 1 ≤ t) (hk : π n+t < n) (hθ : 1/2 + 30*δ ≤ log t / log n) :
    log (f (π n+t) n) / log n ≤ D (log t / log n) + 200*δ := by
  have hn' : 0 < (n:ℝ) := by linarith
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have hlog := log_pos hn
  have hθ' : log t / log n ≤ 1 :=
    (div_le_one hlog).mpr (log_le_log ht' (Nat.cast_le.mpr (by omega)))
  have he : (n:ℝ)^(log t / log n) = t := by
    rw [rpow_def_of_pos hn', mul_div_cancel₀ _ hlog.ne', exp_log ht']
  have hf := f_le (hd.forces_high hn.le hδ hδ' hδ₁ hθ hθ' he.le)
  have hlo : (0:ℝ) < f (π n+t) n := Nat.cast_pos.mpr (f_pos (by omega) hk)
  rw [div_le_iff₀ hlog, ← log_rpow hn']
  exact log_le_log hlo ((Nat.cast_le.mpr hf).trans (Nat.floor_le (by positivity)))

end Uniform
end KiwiLean.P16a
