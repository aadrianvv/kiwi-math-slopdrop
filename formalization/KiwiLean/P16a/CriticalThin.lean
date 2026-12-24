module

public import KiwiLean.P16a.CriticalThinSelect

/-! Bounded-length thinning at and below the square-root logarithmic transition. -/

@[expose] public section
namespace KiwiLean.P16a
open Finset Filter Real CriticalThin

namespace CriticalThin
variable {ι : Type} [DecidableEq ι] {n ℓ : ℕ} {L J U b : ℝ} {E : Finset ι}
    {P T : ι → Finset ℕ} {x y : ι → ℕ}

lemma thin (h : Scale L J U b ℓ) (hn : 1 ≤ n) (hl : log n = L)
    (hrec : ∑ p ∈ Nat.primesLE n, (p:ℝ)⁻¹ ≤ 10*J)
    (he : exp (L-U)/8 ≤ E.card) (he' : E.card ≤ n)
    (ht : ∀ i ∈ E, Pieces L (P i) (x i) (y i) (T i))
    (hp : ∀ i ∈ E, P i ⊆ Nat.primesLE n.sqrt)
    (hs : ∀ i ∈ E, ((P i).card:ℝ) ≤ 8*(U+J)) :
    ∃ B ⊆ E, (B.biUnion P).card + gain U J b ≤ B.card ∧ B.card ≤ 100*(ℓ+1)*gain U J b := by
  obtain ⟨A,X,Y,hA,ha,hy,hyx,hxl,hx,hy',hf,hf'⟩ := select h he ht
  let F := budget L J U b ℓ X Y
  let v := ⌊exp X⌋₊
  let w := ⌊exp Y⌋₊
  let M := gain U J b
  let k := colors F J
  have ht' (i) (hi : i ∈ A) : T i ⊆ Nat.primesLE n := by
    intro z hz
    obtain ⟨hu,hz'⟩ := Nat.mem_primesLE.mp (hp i (hA hi) ((ht i (hA hi)).sub hz))
    exact Nat.mem_primesLE.mpr ⟨hu.trans (Nat.sqrt_le_self _),hz'⟩
  have hs' (i) (hi : i ∈ A) : ((T i).card:ℝ) ≤ 8*(U+J) :=
    (Nat.cast_le.mpr (card_le_card (ht i (hA hi)).sub)).trans (hs i (hA hi))
  obtain ⟨c,S,hS,hcov⟩ := h.cover hn hl ((card_le_card hA).trans he') hrec ht' hs' hf'
  have hv : 0 < v := Nat.floor_pos.mpr (one_le_exp_iff.mpr (hy.trans hyx))
  have hk : 0 < k := Nat.ceil_pos.mpr (exp_pos _)
  have hc : (A.image c).card ≤ k := by simpa [k,F] using card_le_univ (A.image c)
  have hv' : (v:ℝ) ≤ exp X := Nat.floor_le (exp_pos _).le
  have hw' : (w:ℝ) ≤ exp Y := Nat.floor_le (exp_pos _).le
  have hcol : exp (Y+Y/ℓ+b+5*J) ≤ colorBound A.card v k :=
    h.color hy hyx hv' ha (h.colors_le hf) hv hk
  obtain ⟨hρ,hpow,hw⟩ := h.expand hy hw'
  have hsub (i) (hi : i ∈ A) : P i ⊆ {x i,y i} ∪ ∅ ∪ S (c i) := by
    rw [union_empty]
    exact (ht i (hA hi)).cover.trans (union_subset_union Subset.rfl (hcov i hi))
  obtain ⟨B,hB,hgain,hsize⟩ := thin_supports_fast A x y c P ∅ S hv hk hx hy' hc
    (h.cardinal hxl hv' ha) hsub (fun j _ => hS j) hρ hpow (hw.trans hcol)
    ((h.surplus hy).trans hcol)
  refine ⟨B,hB.trans hA,hgain,?_⟩
  rw [card_empty,add_zero] at hsize
  push_cast at hsize
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  linarith only [hsize,mul_nonneg (Nat.cast_nonneg (α := ℝ) ℓ)
    (Nat.cast_nonneg (α := ℝ) (gain U J b)),Nat.cast_nonneg (α := ℝ) (gain U J b)]

end CriticalThin

/-- Uniform in the deficit and cutoff once the bicycle length is fixed. -/
theorem critical_thin {ι : Type} [DecidableEq ι] {ℓ : ℕ} (hℓ : 100 ≤ ℓ) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 1 ≤ t → t ≤ n →
      let L := Real.log n
      let J := Real.log L
      let U := Real.log ((n:ℝ)/t)
      ∀ b : ℝ, 1 ≤ b → b ≤ L/(100*(ℓ:ℝ))^2 →
      (1+100/(ℓ:ℝ))*(U+100*J) ≤ 2*Real.sqrt (L*b) →
      ∀ (E : Finset ι) (P : ι → Finset ℕ), (t:ℝ)/8 ≤ E.card → E.card ≤ n →
      (∀ i ∈ E, P i ⊆ Nat.primesLE n.sqrt) →
      (∀ i ∈ E, ∏ z ∈ P i, z ≤ n) →
      (∀ i ∈ E, ((P i).card:ℝ) ≤ 8*(U+J)) →
      let M := ⌈100*(U+J+Real.exp b*J)⌉₊
      ∃ T ⊆ E, (T.biUnion P).card + M ≤ T.card ∧ T.card ≤ 100*(ℓ+1)*M := by
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_prime_inverse_sum,hl.eventually_ge_atTop 1024,
    (tendsto_log_atTop.comp hl).eventually_ge_atTop 2] with n hrec hl' hj
  intro t ht htn L J U b hb hs hm E P he he' hp hprod hsize M
  have hn := ht.trans htn
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hu : 0 ≤ U := log_nonneg ((one_le_div ht').mpr (Nat.cast_le.mpr htn))
  have h : Scale L J U b ℓ := ⟨hl',rfl,hj,hu,by exact_mod_cast hℓ,hb,hs,hm⟩
  have hu' : exp (L-U) = t := by
    unfold U L
    rw [log_div hn'.ne' ht'.ne',sub_sub_cancel,exp_log ht']
  choose! x y T hT using fun i hi => pieces hn (hp i hi) (hprod i hi)
  exact CriticalThin.thin h hn rfl hrec (hu' ▸ he) he' hT hp hsize

end KiwiLean.P16a
