import KiwiLean.R229.Sign
import Mathlib.Tactic

namespace KiwiLean.R229

variable {r : ℕ}

def maxCoord : {r : ℕ} → (Fin r → ℕ) → ℤ
  | 0, _ => 0
  | _ + 1, V => max (V 0) (maxCoord (Fin.tail V))

def halfCeil (n : ℤ) : ℤ := (n + 1) / 2

def supportStart (V : Fin r → ℕ) : ℤ := max (halfCeil (nint V)) (maxCoord V)

def threshold (A B : Fin r → ℕ) : ℤ := min (supportStart A) (supportStart B)

noncomputable def Sseq (A B : Fin r → ℕ) (k : ℤ) : ℤ := p A k + p B k

theorem maxCoord_nonneg (V : Fin r → ℕ) : 0 ≤ maxCoord V := by
  induction r with
  | zero => simp [maxCoord]
  | succ r ih =>
      rw [maxCoord]
      exact le_trans (ih (Fin.tail V)) (le_max_right _ _)

theorem coord_le_maxCoord (V : Fin r → ℕ) (i : Fin r) : ((V i : ℕ) : ℤ) ≤ maxCoord V := by
  induction r with
  | zero => exact i.elim0
  | succ r ih =>
      rw [maxCoord]
      refine Fin.cases ?_ (fun j => ?_) i
      · exact le_max_left _ _
      · exact le_trans (ih (Fin.tail V) j) (le_max_right _ _)

theorem maxCoord_le_iff (V : Fin r → ℕ) (k : ℤ) (hk : 0 ≤ k) :
    maxCoord V ≤ k ↔ ∀ i, ((V i : ℕ) : ℤ) ≤ k := by
  induction r with
  | zero => simp [maxCoord, hk]
  | succ r ih =>
      rw [maxCoord]
      constructor
      · intro h i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact le_trans (le_max_left _ _) h
        · exact (ih (Fin.tail V)).mp (le_trans (le_max_right _ _) h) j
      · intro h
        apply max_le
        · exact h 0
        · apply (ih (Fin.tail V)).mpr
          intro j
          exact h j.succ

theorem halfCeil_nonneg {n : ℤ} (hn : 0 ≤ n) : 0 ≤ halfCeil n := by
  unfold halfCeil
  omega

theorem halfCeil_le_iff {n : ℤ} (_hn : 0 ≤ n) (k : ℤ) :
    halfCeil n ≤ k ↔ n ≤ 2 * k := by
  unfold halfCeil
  omega

theorem halfCeil_nint_le_supportStart (V : Fin r → ℕ) :
    halfCeil (nint V) ≤ supportStart V := by
  exact le_max_left _ _

theorem supportStart_nonneg (V : Fin r → ℕ) : 0 ≤ supportStart V := by
  apply le_max_of_le_left
  exact halfCeil_nonneg (nint_nonneg V)

theorem supportStart_le_iff (V : Fin r → ℕ) (k : ℤ) :
    supportStart V ≤ k ↔ nint V ≤ 2 * k ∧ ∀ i, ((V i : ℕ) : ℤ) ≤ k := by
  have hn := nint_nonneg V
  constructor
  · intro h
    have hk : 0 ≤ k := le_trans (supportStart_nonneg V) h
    have hh : halfCeil (nint V) ≤ k := le_trans (le_max_left _ _) h
    have hc : maxCoord V ≤ k := le_trans (le_max_right _ _) h
    exact ⟨(halfCeil_le_iff hn k).mp hh, (maxCoord_le_iff V k hk).mp hc⟩
  · rintro ⟨hn2, hc⟩
    have hk : 0 ≤ k := by omega
    apply max_le
    · exact (halfCeil_le_iff hn k).mpr hn2
    · exact (maxCoord_le_iff V k hk).mpr hc

theorem D_pos_start (V : Fin r → ℕ) (k : ℤ) :
    0 < D V k ↔ supportStart V ≤ k ∧ k ≤ nint V := by
  rw [D_pos_iff]
  constructor
  · rintro ⟨h2, hn, hc⟩
    exact ⟨(supportStart_le_iff V k).mpr ⟨by omega, hc⟩, hn⟩
  · rintro ⟨hs, hn⟩
    have h := (supportStart_le_iff V k).mp hs
    exact ⟨by omega, hn, h.2⟩

theorem dropSum_nonneg (A B : Fin r → ℕ) (k : ℤ) : 0 ≤ dropSum A B k := by
  rw [dropSum]
  have hA := D_nonneg r A k
  have hB := D_nonneg r B k
  linarith

theorem dropSum_pos_iff {A B : Fin r → ℕ} (hAB : nint A = nint B) (k : ℤ) :
    0 < dropSum A B k ↔ threshold A B ≤ k ∧ k ≤ nint A := by
  have hBA : nint B = nint A := hAB.symm
  rw [dropSum, D_add_pos, D_pos_start, D_pos_start, hBA]
  constructor
  · rintro (⟨ha, hk⟩ | ⟨hb, hk⟩)
    · exact ⟨le_trans (min_le_left _ _) ha, hk⟩
    · exact ⟨le_trans (min_le_right _ _) hb, hk⟩
  · rintro ⟨hm, hk⟩
    rw [threshold] at hm
    rcases le_total (supportStart A) (supportStart B) with h | h
    · rw [min_eq_left h] at hm
      exact Or.inl ⟨hm, hk⟩
    · rw [min_eq_right h] at hm
      exact Or.inr ⟨hm, hk⟩

theorem dropSum_eq_zero_of_lt_threshold {A B : Fin r → ℕ} (hAB : nint A = nint B)
    {k : ℤ} (hk : k < threshold A B) : dropSum A B k = 0 := by
  have hn : ¬0 < dropSum A B k := by
    rw [dropSum_pos_iff hAB]
    omega
  exact le_antisymm (not_lt.mp hn) (dropSum_nonneg A B k)

theorem halfCeil_le_threshold (A B : Fin r → ℕ) (hAB : nint A = nint B) :
    halfCeil (nint A) ≤ threshold A B := by
  apply le_min
  · exact halfCeil_nint_le_supportStart A
  · rw [hAB]
    exact halfCeil_nint_le_supportStart B

theorem lower_of_lt_sub_halfCeil {e k : ℤ} (_he : 0 ≤ e)
    (h : k < e - halfCeil e) : 2 * k + 2 ≤ e := by
  unfold halfCeil at h
  omega

theorem upper_of_halfCeil_le {e k : ℤ} (he : 0 ≤ e) (h : halfCeil e ≤ k) : 2 * k ≥ e := by
  exact (halfCeil_le_iff he k).mp h

theorem Sseq_strict_lower_of_lt_threshold {A B : Fin r → ℕ} (hAB : nint A = nint B)
    {k : ℤ} (hk0 : 0 ≤ k) (hk : k < nint A - threshold A B) :
    Sseq A B k < Sseq A B (k + 1) := by
  have hh := halfCeil_le_threshold A B hAB
  have hlower : 2 * k + 2 ≤ nint A :=
    lower_of_lt_sub_halfCeil (nint_nonneg A) (lt_of_lt_of_le hk (sub_le_sub_left hh _))
  have hreflect : threshold A B ≤ nint A - k - 1 := by omega
  have hreflectE : nint A - k - 1 ≤ nint A := by omega
  have hD : 0 < dropSum A B (nint A - k - 1) :=
    (dropSum_pos_iff hAB _).mpr ⟨hreflect, hreflectE⟩
  simp only [Sseq]
  rw [← sub_pos, S_step_lower hAB hlower]
  simpa [dropSum] using hD

theorem Sseq_strict_upper_of_threshold_le {A B : Fin r → ℕ} (hAB : nint A = nint B)
    {k : ℤ} (hk : threshold A B ≤ k) (hkE : k ≤ nint A) :
    Sseq A B (k + 1) < Sseq A B k := by
  have hh := halfCeil_le_threshold A B hAB
  have hupper : 2 * k ≥ nint A := upper_of_halfCeil_le (nint_nonneg A) (le_trans hh hk)
  have hD : 0 < dropSum A B k := (dropSum_pos_iff hAB _).mpr ⟨hk, hkE⟩
  simp only [Sseq]
  rw [← sub_pos, S_step_upper hAB hupper]
  simpa [dropSum] using hD

theorem Sseq_flat_of_middle {A B : Fin r → ℕ} (hAB : nint A = nint B)
    {k : ℤ} (hkT : nint A - threshold A B ≤ k) (hk : k < threshold A B) :
    Sseq A B k = Sseq A B (k + 1) := by
  by_cases hlower : 2 * k + 2 ≤ nint A
  · have hz : dropSum A B (nint A - k - 1) = 0 :=
      dropSum_eq_zero_of_lt_threshold hAB (by omega)
    have hstep := S_step_lower hAB hlower
    simp only [Sseq]
    rw [dropSum] at hz
    linarith
  · by_cases hupper : 2 * k ≥ nint A
    · have hz : dropSum A B k = 0 := dropSum_eq_zero_of_lt_threshold hAB hk
      have hstep := S_step_upper hAB hupper
      simp only [Sseq]
      rw [dropSum] at hz
      linarith
    · have heq : 2 * k + 1 = nint A := by omega
      have hBA : nint B = nint A := hAB.symm
      have hsA := p_symm A (k + 1)
      have hsB := p_symm B (k + 1)
      have hidxA : nint A - (k + 1) = k := by omega
      have hidxB : nint B - (k + 1) = k := by omega
      rw [hidxA] at hsA
      rw [hidxB] at hsB
      simp only [Sseq]
      linarith

theorem hseq_strict_lower_of_lt_threshold {A B : Fin r → ℕ} (hAB : nint A = nint B)
    {k : ℤ} (hk0 : 0 ≤ k) (hk : k < nint A - threshold A B) :
    hseq A B k < hseq A B (k + 1) := by
  apply hseq_strict_lower hAB (k := k) ?_ ?_
  · have hh := halfCeil_le_threshold A B hAB
    exact lower_of_lt_sub_halfCeil (nint_nonneg A)
      (lt_of_lt_of_le hk (sub_le_sub_left hh _))
  · exact Sseq_strict_lower_of_lt_threshold hAB hk0 hk

theorem D_eq_zero_of_deg_lt {V : Fin r → ℕ} {k : ℤ} (h : nint V < k) : D V k = 0 := by
  have hn := nint_nonneg V
  rw [D_eq_rdrop (by omega)]
  unfold rdrop
  rw [p_zero_of_deg_lt h, p_zero_of_deg_lt (by omega)]
  simp

theorem D_eq_zero_of_lt_supportStart {V : Fin r → ℕ} {k : ℤ}
    (hk : k < supportStart V) : D V k = 0 := by
  have hn : ¬0 < D V k := by
    rw [D_pos_start]
    omega
  exact le_antisymm (not_lt.mp hn) (D_nonneg r V k)

theorem p_step_eq_of_middle {V : Fin r → ℕ} {k : ℤ}
    (hkT : nint V - supportStart V ≤ k) (hk : k < supportStart V) :
    p V k = p V (k + 1) := by
  by_cases hlower : 2 * k + 2 ≤ nint V
  · have hz : D V (nint V - k - 1) = 0 :=
      D_eq_zero_of_lt_supportStart (by omega)
    have hg := p_gain_lower (V := V) hlower
    linarith
  · by_cases hupper : 2 * k ≥ nint V
    · have hz : D V k = 0 := D_eq_zero_of_lt_supportStart hk
      have hg := p_gain_upper (V := V) hupper
      linarith
    · have heq : 2 * k + 1 = nint V := by omega
      have hs := p_symm V (k + 1)
      have hidx : nint V - (k + 1) = k := by omega
      rw [hidx] at hs
      exact hs.symm

theorem box_subset {V W : Fin r → ℕ} (h : ∀ i, V i ≤ W i) : box V ⊆ box W := by
  intro v hv
  rw [mem_box] at hv ⊢
  exact fun i => le_trans (hv i) (h i)

theorem p_mono {V W : Fin r → ℕ} (h : ∀ i, V i ≤ W i) (k : ℤ) : p V k ≤ p W k := by
  have hs : (box V).filter (fun v => (∑ i, (v i : ℤ)) = k) ⊆
      (box W).filter (fun v => (∑ i, (v i : ℤ)) = k) := by
    intro v hv
    rw [Finset.mem_filter] at hv ⊢
    exact ⟨box_subset h hv.1, hv.2⟩
  have hc := Finset.card_le_card hs
  rw [p, p]
  exact_mod_cast hc

theorem upperResidual_nonneg_of_nonneg_of_threshold {A B : Fin r → ℕ}
    (hAB : nint A = nint B) {k ℓ : ℤ} (hk : k ≤ ℓ)
    (hkB : threshold A B ≤ k) (hℓE : ℓ ≤ nint A)
    (hres : 0 ≤ upperResidual A B k) : 0 ≤ upperResidual A B ℓ := by
  apply upperResidual_nonneg_of_nonneg hk _ hres
  exact (dropSum_pos_iff hAB k).mpr ⟨hkB, le_trans hk hℓE⟩

theorem upperResidual_pos_of_pos_of_threshold {A B : Fin r → ℕ}
    (hAB : nint A = nint B) {k ℓ : ℤ} (hk : k ≤ ℓ)
    (hkB : threshold A B ≤ k) (hℓE : ℓ ≤ nint A)
    (hres : 0 < upperResidual A B k) : 0 < upperResidual A B ℓ := by
  apply upperResidual_pos_of_pos hk _ _ hres
  · exact (dropSum_pos_iff hAB k).mpr ⟨hkB, le_trans hk hℓE⟩
  · exact (dropSum_pos_iff hAB ℓ).mpr ⟨le_trans hkB hk, hℓE⟩

theorem hseq_upper_nonpos_of_residual_nonneg {A B : Fin r → ℕ}
    (hAB : nint A = nint B) {k : ℤ} (hk : 2 * k ≥ nint A)
    (hres : 0 ≤ upperResidual A B k) : hseq A B (k + 1) ≤ hseq A B k := by
  have hstep := hseq_upper_step hAB hk
  rw [← hstep] at hres
  linarith

theorem hseq_strict_upper_of_residual_pos {A B : Fin r → ℕ}
    (hAB : nint A = nint B) {k : ℤ} (hk : 2 * k ≥ nint A)
    (hres : 0 < upperResidual A B k) : hseq A B (k + 1) < hseq A B k := by
  have hstep := hseq_upper_step hAB hk
  rw [← hstep] at hres
  linarith

theorem nonincreasing_tail_of_upper {A B : Fin r → ℕ} (hAB : nint A = nint B)
    {k ℓ : ℤ} (hkB : threshold A B ≤ k) (hkℓ : k ≤ ℓ) (hℓE : ℓ ≤ nint A)
    (hstep : hseq A B (k + 1) ≤ hseq A B k) : hseq A B (ℓ + 1) ≤ hseq A B ℓ := by
  have hh := halfCeil_le_threshold A B hAB
  have huK : 2 * k ≥ nint A := upper_of_halfCeil_le (nint_nonneg A) (le_trans hh hkB)
  have hresK : 0 ≤ upperResidual A B k := by
    have hs := hseq_upper_step hAB huK
    rw [← hs]
    omega
  have hresℓ := upperResidual_nonneg_of_nonneg_of_threshold hAB hkℓ hkB hℓE hresK
  have huℓ : 2 * ℓ ≥ nint A :=
    upper_of_halfCeil_le (nint_nonneg A) (le_trans hh (le_trans hkB hkℓ))
  exact hseq_upper_nonpos_of_residual_nonneg hAB huℓ hresℓ

theorem strict_tail_of_upper {A B : Fin r → ℕ} (hAB : nint A = nint B)
    {k ℓ : ℤ} (hkB : threshold A B ≤ k) (hkℓ : k ≤ ℓ) (hℓE : ℓ ≤ nint A)
    (hstep : hseq A B (k + 1) < hseq A B k) : hseq A B (ℓ + 1) < hseq A B ℓ := by
  have hh := halfCeil_le_threshold A B hAB
  have huK : 2 * k ≥ nint A := upper_of_halfCeil_le (nint_nonneg A) (le_trans hh hkB)
  have hresK : 0 < upperResidual A B k := by
    have hs := hseq_upper_step hAB huK
    rw [← hs]
    omega
  have hresℓ := upperResidual_pos_of_pos_of_threshold hAB hkℓ hkB hℓE hresK
  have huℓ : 2 * ℓ ≥ nint A :=
    upper_of_halfCeil_le (nint_nonneg A) (le_trans hh (le_trans hkB hkℓ))
  exact hseq_strict_upper_of_residual_pos hAB huℓ hresℓ

#print axioms KiwiLean.R229.D_pos_start
#print axioms KiwiLean.R229.dropSum_pos_iff
#print axioms KiwiLean.R229.Sseq_strict_lower_of_lt_threshold
#print axioms KiwiLean.R229.Sseq_strict_upper_of_threshold_le
#print axioms KiwiLean.R229.Sseq_flat_of_middle
#print axioms KiwiLean.R229.hseq_strict_lower_of_lt_threshold
#print axioms KiwiLean.R229.D_eq_zero_of_deg_lt
#print axioms KiwiLean.R229.D_eq_zero_of_lt_supportStart
#print axioms KiwiLean.R229.p_step_eq_of_middle
#print axioms KiwiLean.R229.p_mono
#print axioms KiwiLean.R229.upperResidual_nonneg_of_nonneg_of_threshold
#print axioms KiwiLean.R229.upperResidual_pos_of_pos_of_threshold
#print axioms KiwiLean.R229.hseq_upper_nonpos_of_residual_nonneg
#print axioms KiwiLean.R229.hseq_strict_upper_of_residual_pos

end KiwiLean.R229
