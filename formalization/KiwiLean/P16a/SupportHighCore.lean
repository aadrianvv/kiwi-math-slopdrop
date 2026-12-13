module

public import KiwiLean.P16a.SupportIterateGrowth
public import KiwiLean.P16a.SupportPairs
public import KiwiLean.P16a.Exponent

/-! Applying direct thinning to pairs and singletons in the high-excess range. -/

@[expose] public section
namespace KiwiLean.P16a
open Finset Filter
open scoped Nat.Prime

/-- Only the instance of direct thinning on labels with a singleton or
a pair of integers is needed. Their supports have cutoff √n. -/
def PairThinning : Prop :=
  ∀ {θ b e : ℝ}, 1/2 < θ → θ ≤ 1 → D θ < b → b ≤ 1/2 → b < e →
    ∀ᶠ n : ℕ in atTop, ∀ (A : Finset ℕ) (E : Finset (Finset ℕ)),
      PairFamily A n E → (n:ℝ)^θ ≤ E.card →
      ∃ T ⊆ E, (T.biUnion (pairSupport n)).card + ⌊(n:ℝ)^b⌋₊ ≤ T.card ∧
        (T.card:ℝ) ≤ (n:ℝ)^e

variable {θ b δ : ℝ} {t : ℕ → ℕ}

/-- Decrease the density exponent slightly, keeping a strict margin
above D. In particular this works when θ equals one. -/
private lemma decrease_density (ha : 1/2 < θ) (hb : D θ < b) :
    ∃ θ' : ℝ, 1/2 < θ' ∧ θ' < θ ∧ D θ' < b := by
  obtain ⟨θ', hlo, hhi⟩ := exists_between (max_lt ha (show θ - (b-D θ) < θ by linarith))
  obtain ⟨hhalf, hbound⟩ := max_lt_iff.mp hlo
  have hh := lipschitz_D.dist_le_mul θ' θ
  rw [Real.dist_eq,Real.dist_eq,abs_of_neg (sub_neg.mpr hhi)] at hh
  norm_num at hh
  exact ⟨θ',hhalf,hhi,by linarith only [hbound, (le_abs_self _).trans hh]⟩

/-- In a family with t excess over the number of used huge primes, the
pair construction and thinning retain polynomial surplus. -/
theorem PairThinning.small (thin : PairThinning) (ht : Growth t θ)
    (ha : 1/2 < θ) (hz : θ ≤ 1) (hb : D θ < b) (hb' : b ≤ 1/2) :
    ∃ δ : ℝ, 0 < δ ∧ δ < b ∧ ∀ᶠ n : ℕ in atTop, ∀ A ⊆ Icc 1 n,
      (A.biUnion Nat.primeFactors \ Nat.primesLE n.sqrt).card + t n ≤ A.card →
      ∃ X ⊆ A, (X.biUnion Nat.primeFactors).card + ⌊(n:ℝ)^δ⌋₊ ≤ X.card ∧
        X.card ≤ ⌊(n:ℝ)^b⌋₊ := by
  obtain ⟨θ',h₁,h₂,h₃⟩ := decrease_density ha hb
  obtain ⟨δ,hδ,hδ'⟩ := exists_between h₃
  obtain ⟨e,he,he'⟩ := exists_between hδ'
  have hδ₀ := (D_nonneg θ').trans_lt hδ
  have htwo := Growth.const (by decide : 0 < 2)
  have hlo := (htwo.mul (Growth.floor (show 0 < θ' by linarith))).lt ht (by rwa [zero_add])
  have hhi := (htwo.mul (Growth.floor (hδ₀.trans he))).lt
    (Growth.floor (hδ₀.trans hδ')) (by rwa [zero_add])
  refine ⟨δ,hδ₀,hδ',?_⟩
  filter_upwards [hlo,hhi,thin h₁ (h₂.le.trans hz) hδ (hδ'.le.trans hb') he]
    with n hlo hhi H A hA hcount
  obtain ⟨E,hE⟩ := exists_pairs hA
  have hE' : (n:ℝ)^θ' ≤ E.card := by
    have hc := hE.count
    have hh : ⌊(n:ℝ)^θ'⌋₊ + 1 ≤ E.card := by omega
    exact (Nat.lt_floor_add_one _).le.trans (by exact_mod_cast hh)
  obtain ⟨T,hT,hgain,hsize⟩ := H A E hE hE'
  obtain ⟨X,hX,hx,hsmall⟩ := hE.lift hT
  exact ⟨X,hX,by omega,hx.trans ((Nat.mul_le_mul_left _ (Nat.le_floor hsize)).trans hhi.le)⟩

private lemma primeCounting_lt {y : ℕ} (hy : 0 < y) : π y < y := by
  have h : Nat.primesLE y ⊆ Icc 2 y :=
    fun _ hp ↦ mem_Icc.mpr ⟨Nat.two_le_of_mem_primesLE hp,Nat.le_of_mem_primesLE hp⟩
  have := card_le_card h
  rw [Nat.primesLE_card_eq_primeCounting, Nat.card_Icc] at this
  omega

/-- A common exact size follows from any polynomial surplus at a smaller
scale. The auxiliary density can be chosen close to one independently of
the original density. -/
theorem PairThinning.forces_of_small (thin : PairThinning)
    (hδ : 0 < δ) (hδ' : δ < 1/2) (hb : 0 < b) (hb' : b < 1)
    (hsmall : ∀ᶠ n : ℕ in atTop, ∀ A ⊆ Icc 1 n, A.card = π n + t n →
      ∃ X ⊆ A, (X.biUnion Nat.primeFactors).card + π ⌊(n:ℝ)^δ⌋₊ < X.card ∧
        X.card ≤ ⌊(n:ℝ)^b⌋₊) :
    ∀ᶠ n : ℕ in atTop, Forces (π n + t n) n ⌊(n:ℝ)^b⌋₊ := by
  have hb₃ : 0 < b/3 := by positivity
  obtain ⟨θ',hθ,hθ',hD⟩ := decrease_density (by norm_num : (1:ℝ)/2 < 1)
    (show D 1 < b/3 by rw [D_eq_zero le_rfl]; exact hb₃)
  have haux := Growth.floor (show 0 < θ' by linarith)
  obtain ⟨ε,hε,_,hstep⟩ := thin.small haux hθ hθ'.le hD (by linarith)
  refine eventually_forces_dichotomy (Growth.floor hδ) (Growth.floor hb₃) (Growth.floor hb)
    haux hδ hδ' (by linarith) hb' hθ' (Eventually.of_forall fun _ ↦ Nat.le_add_right _ _) ?_ ?_
  · exact hsmall
  · filter_upwards [hstep,(Growth.floor hε).pos] with n H hn A hA hc
    obtain ⟨X,hX,hc',hx⟩ := H A hA hc
    exact ⟨X,hX,hx,by omega⟩

theorem PairThinning.upper (thin : PairThinning)
    (ht : Growth t θ) (ha : 1/2 < θ) (hz : θ ≤ 1) (hb : D θ < b) :
    ∀ᶠ n in atTop, f (π n + t n) n ≤ ⌊(n:ℝ)^b⌋₊ := by
  have hhalf : D θ < 1/2 := by
    have hh := antitone_D ha.le
    rw [D_eq_three (θ := 1/2) (by norm_num)] at hh
    linarith
  obtain ⟨c,hc,hc'⟩ := exists_between (lt_min hb hhalf)
  obtain ⟨hcb,hc₁⟩ := lt_min_iff.mp hc'
  obtain ⟨δ,hδ,hδ',hs⟩ := thin.small ht ha hz hc hc₁.le
  have hsmall : ∀ᶠ n : ℕ in atTop, ∀ A ⊆ Icc 1 n, A.card = π n + t n →
      ∃ X ⊆ A, (X.biUnion Nat.primeFactors).card + π ⌊(n:ℝ)^δ⌋₊ < X.card ∧
        X.card ≤ ⌊(n:ℝ)^c⌋₊ := by
    filter_upwards [hs,(Growth.floor hδ).pos] with n H hn A hA ha'
    have hh : (A.biUnion Nat.primeFactors \ Nat.primesLE n.sqrt).card + t n ≤ A.card := by
      have hsub : A.biUnion Nat.primeFactors \ Nat.primesLE n.sqrt ⊆ Nat.primesLE n :=
        sdiff_subset.trans (biUnion_subset.mpr fun _ hx ↦ primeFactors_subset hA hx)
      have := (card_le_card hsub).trans_eq (Nat.primesLE_card_eq_primeCounting n)
      omega
    obtain ⟨X,hX,hc',hx⟩ := H A hA hh
    exact ⟨X,hX,(Nat.add_lt_add_left (primeCounting_lt hn) _).trans_le hc',hx⟩
  have hf := thin.forces_of_small hδ (hδ'.trans hc₁) (hδ.trans hδ') (by linarith) hsmall
  filter_upwards [hf,eventually_ge_atTop 1] with n h hn
  exact (f_le h).trans (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le
    (Nat.one_le_cast.mpr hn) hcb.le))

/-- For pair labels all remaining primes fit under the square root,
so the direct argument applies with η = θ - 1/2. -/
theorem PairThinning.of_direct
    (h : ∀ {θ η b e : ℝ}, θ ≤ 1 → 0 < η → D θ < b → b ≤ θ-η → b < e →
      ∀ᶠ n : ℕ in atTop, ∀ (E : Finset (Finset ℕ)) (P : Finset ℕ → Finset ℕ),
      (n:ℝ)^θ ≤ E.card →
      (∀ i ∈ E, ∀ z ∈ P i, 1 ≤ z ∧ (z:ℝ) ≤ (n:ℝ)^(θ-η)) →
      (∀ i ∈ E, ∏ z ∈ P i, z ≤ n) →
      ∃ A ⊆ E, (A.biUnion P).card + ⌊(n:ℝ)^b⌋₊ ≤ A.card ∧ (A.card:ℝ) ≤ (n:ℝ)^e) :
    PairThinning := by
  intro θ b e hθ₀ hθ hb hb' he
  have ht := h hθ (sub_pos.mpr hθ₀) hb (by rwa [sub_sub_cancel]) he
  filter_upwards [ht] with n H A E hp hs
  refine H E (pairSupport n) hs ?_ hp.prod
  intro i _ z hz
  have hmem := pairSupport_subset n i hz
  refine ⟨(Nat.prime_of_mem_primesLE hmem).pos,?_⟩
  rw [sub_sub_cancel, ← Real.sqrt_eq_rpow]
  have hle := Nat.cast_le (α := ℝ) |>.mpr (Nat.le_of_mem_primesLE hmem)
  rw [← Real.nat_floor_real_sqrt_eq_nat_sqrt] at hle
  exact hle.trans (Nat.floor_le (Real.sqrt_nonneg _))

end KiwiLean.P16a
