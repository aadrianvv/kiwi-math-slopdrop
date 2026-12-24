import KiwiLean.R404.MomentRare

/-! # Replacing long four-arm probes by wildcard annuli at fixed marked points -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot
open scoped ENNReal NNReal Topology Classical


def annular {k : ℕ} (e γ ρ δ : ℝ) (S : Finset Index) (B : Finset Site)
    (y : Tuple k) (t : ℝ) (i : ℕ) : ℝ :=
  let A := Finset.univ.image (points γ i y)
  let R := meshRadius i
  let G := exits (ρ*R) A
  (siteLaw half).real (guard S B γ t i ∩ longEvent ⌊δ*R⌋₊ (microRadius e R) A ∩ G) /
    (siteLaw half).real G

theorem conditional_le {k : ℕ} (e γ ρ δ : ℝ) (S : Finset Index) (B : Finset Site)
    (y : Tuple k) (t : ℝ) (i : ℕ) :
    conditional e γ ρ S B y t i ≤ annular e γ ρ δ S B y t i :=
  div_le_div_of_nonneg_right (measureReal_mono (inter_subset_inter
    (inter_subset_inter Subset.rfl (long_includes ..)) Subset.rfl)) measureReal_nonneg

theorem long_approx {A : Finset Site} {R : ℝ} (rp : 0 ≤ R) {L : ℕ}
    (size : 2*(R+2) ≤ L) (sep : Spaced A (2*L+1))
    {r b s t : ℕ} (r1 : 1 ≤ r) (rb : r+1 < b) (bs : b+1 < s) (st : s < t)
    (near : 2*(s:ℝ) < R) (sl : s ≤ L) {δ : ℝ} (dp : 0 ≤ δ)
    (left : (siteLaw half).real (unsafeBand r b) ≤ δ * Clock.weight (Clock.diskExit R))
    (right : (siteLaw half).real (unsafeBand b s) ≤ δ * Clock.weight (Clock.diskExit R))
    (E : Set Config) :
    (siteLaw half).real (E ∩ longEvent r t A ∩ exits R A) / (siteLaw half).real (exits R A) ≤
      (siteLaw half).real (E ∩ hit A t ∩ exits R A) / (siteLaw half).real (exits R A) +
        2 * A.card * δ := by
  let μ := siteLaw half
  let G := exits R A
  have a := band_conditional rp size sep (by omega) (by omega) left
  have c := band_conditional rp size sep (by omega) sl right
  have bd := (measureReal_mono (μ:=μ) (long_cut (A:=A) r1 rb bs st near E)).trans
    ((measureReal_union_le ..).trans (add_le_add le_rfl
      ((measureReal_union_le ..).trans (add_le_add a c))))
  apply (div_le_div_of_nonneg_right bd measureReal_nonneg).trans
  rw [add_div,add_div]
  have aux : A.card * δ * μ.real G / μ.real G ≤ A.card * δ := by
    rcases (show 0 ≤ μ.real G from measureReal_nonneg).eq_or_lt with h|h
    · rw [← h,div_zero]
      exact mul_nonneg (Nat.cast_nonneg _) dp
    rw [mul_div_cancel_right₀ _ h.ne']
  change _ + (↑A.card * δ * μ.real G / μ.real G + ↑A.card * δ * μ.real G / μ.real G) ≤ _
  linarith only [aux]

#print axioms long_approx
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
