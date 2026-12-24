module

public import KiwiLean.P16a.Family
public import KiwiLean.P16a.Split
public import KiwiLean.P16a.Loops
public import KiwiLean.P16a.SupportHigh

/-! The intermediate range. The same thinning argument covers loops and
ordinary edges. Only one common small-prime reservoir is charged. -/
@[expose] public section
namespace KiwiLean.P16a
open Finset Filter Real
open scoped Nat.Prime

private lemma count_le (y : ℕ) : π y ≤ y := by
  have hsub : Nat.primesLE y ⊆ Icc 2 y :=
    fun _ hp ↦ mem_Icc.mpr ⟨Nat.two_le_of_mem_primesLE hp,Nat.le_of_mem_primesLE hp⟩
  have := card_le_card hsub
  rw [Nat.primesLE_card_eq_primeCounting, Nat.card_Icc] at this
  omega

private lemma reservoir {u d δ : ℝ} (hu : 0 < u) (hu' : u < 1 / 2)
    (hd : 1 < d + 2*u) (hδ : 0 < δ) (hδ' : δ < d) :
    ∀ᶠ n : ℕ in atTop, n / ⌊(n:ℝ)^u⌋₊ ^ 2 + π ⌊(n:ℝ)^δ⌋₊ < ⌊(n:ℝ)^d⌋₊ := by
  obtain ⟨v,hv,hv'⟩ := exists_between (show 1-2*u < d by linarith)
  have hu₀ := Growth.floor hu
  have hv₀ := Growth.floor (show 0 < v by linarith)
  have h₁ := Growth.id.lt (hv₀.mul (hu₀.pow 2)) (by norm_num; linarith)
  have h₂ := (hv₀.add (Growth.floor hδ)).lt (Growth.floor (hδ.trans hδ'))
    (max_lt hv' hδ')
  filter_upwards [h₁,h₂,hu₀.pos] with n hn hn' hpos
  exact lt_of_le_of_lt (Nat.add_le_add ((Nat.div_lt_iff_lt_mul (pow_pos hpos 2)).mpr hn).le
    (count_le _)) hn'

theorem middle_excess_upper {θ b : ℝ} {t : ℕ → ℕ} (ht : Growth t θ)
    (ha : 1/3 < θ) (hz : θ ≤ 1/2) (hb : B θ < b) (hb' : b < 1) :
    ∀ᶠ n in atTop, f (π n + t n) n ≤ ⌊(n:ℝ)^b⌋₊ := by
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (show 0 < min ((θ-1/3)/100) ((b-B θ)/100) from
    lt_min (by linarith) (by linarith))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hδ'
  have hchain := chain_le_B ha.le
  unfold chain at hchain
  have hdir := D_le_B ha.le
  rw [D_eq_three (by linarith)] at hdir
  let x := θ-2*δ
  let z := θ-δ
  let u := x-δ
  let d := terminal x + 2*δ
  let w := 1/2-θ+2*δ
  let c := 2/3-x+δ
  have hx : 1/3 < x := by unfold x; linarith
  have hx' : x ≤ 1/2 := by unfold x; linarith
  have hu : 1/3 < u := by unfold u x; linarith
  have hu' : u < 1/2 := by unfold u; linarith
  have hz' : x < z := by unfold z x; linarith
  have hz₀ : z ≤ 1/2 := by unfold z; linarith
  have hd : 1 < d + 2*u := by unfold d terminal u x; linarith
  have hdu : d ≤ x-δ := by unfold d terminal x; linarith
  have hwd : d + δ + w ≤ b := by unfold d terminal x w; linarith
  have hc : D x < c := by rw [D_eq_three (by linarith)]; unfold c; linarith
  have hcu : c ≤ x-δ := by unfold c x; linarith
  have hcb : c < b := by unfold c x; linarith
  have hg := Growth.floor (show 0 < z by linarith)
  have hU := Growth.floor (show 0 < u by linarith)
  have hE := (Growth.floor (show 0 < x by linarith)).lt hg hz'
  have hs := ((Growth.const (by decide : 0 < 3)).mul hg).lt ht (by unfold z; linarith)
  have hres := reservoir (show 0 < u by linarith) hu' hd hδ
    (show δ < d by unfold d terminal; linarith)
  have hres' := (Growth.floor hδ).lt (Growth.floor (show 0 < c by unfold c; linarith))
    (by unfold c; linarith)
  have hthin := thin_bicycles hx' hδ (le_refl d) hdu (show d < d+δ by linarith)
  have hshort := short_collection hg hz₀ (show 1/2 < z+w by unfold z w; linarith)
  apply eventually_upper_from_small hδ (by linarith) ((B_nonneg θ).trans_lt hb) hb'
  filter_upwards [hg.pos,hE,hs,hU.lt Growth.natSqrt hu',
    Growth.id.lt (hU.pow 3) (by norm_num; linarith),hres,hres',hshort,hthin,
    direct (ι := ℕ) (show x ≤ 1 by linarith) hδ hc hcu hcb,eventually_ge_atTop 2]
    with n hpos he hs' hu₁ hu₂ hr hr' hcoll hterm hsmall hn A hA ha'
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have he' : (n:ℝ)^x ≤ (⌊(n:ℝ)^z⌋₊ : ℝ) :=
    (Nat.lt_floor_add_one _).le.trans (by exact_mod_cast he)
  rcases middle_split hA ha' hs'.le hu₁.le hu₂.le hpos with
    ⟨E,hE,hsize,hsub⟩ | ⟨F,hF,a,a',G,hv,hex⟩
  · have hp : ∀ i ∈ E, ∀ p ∈ i.primeFactors, 1 ≤ p ∧ (p:ℝ) ≤ (n:ℝ)^(x-δ) := by
      intro i hi p hp
      have hh := hsub i hi hp
      exact ⟨(Nat.prime_of_mem_primesLE hh).pos,
        (Nat.cast_le.mpr (Nat.le_of_mem_primesLE hh)).trans (Nat.floor_le (by positivity))⟩
    obtain ⟨X,hX,hgain,hcard⟩ := hsmall E Nat.primeFactors (he'.trans (Nat.cast_le.mpr hsize))
      hp fun i hi ↦ by
        obtain ⟨hi₀,hi₁⟩ := mem_Icc.mp (hA (hE hi))
        exact (Nat.le_of_dvd hi₀ i.prod_primeFactors_dvd).trans hi₁
    exact ⟨X,hX.trans hE,lt_of_lt_of_le (Nat.add_lt_add_left ((count_le _).trans_lt hr') _) hgain,
      Nat.le_floor hcard⟩
  · obtain ⟨C,hC,H⟩ := hcoll F a a' hv hex
    obtain ⟨X,hX,hgain,hcard⟩ := hterm rfl G H (by rw [hC]; exact he')
    refine ⟨X,hX.trans hF,by unfold u at hr; omega,Nat.le_floor (hcard.trans ?_)⟩
    rw [← rpow_add (by linarith : 0 < (n:ℝ))]
    exact rpow_le_rpow_of_exponent_le hn' hwd

end KiwiLean.P16a
