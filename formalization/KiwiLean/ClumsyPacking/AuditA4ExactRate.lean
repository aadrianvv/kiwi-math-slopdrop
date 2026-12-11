import KiwiLean.ClumsyPacking.AuditA4PlaneComparison
import Mathlib.Topology.Algebra.Order.Archimedean

namespace KiwiLean.AuditA4
open Filter

def armA (k : ℕ) := (k-1)/2
def armB (k : ℕ) := k/2
def paletteQ (k : ℕ) := 2*(armA k+1)*armB k+2*armA k+1

theorem arm_sum {k : ℕ} (hk : 0<k) : armA k+armB k+1=k := by
  unfold armA armB
  omega

theorem paletteQ_pos (k : ℕ) : 0<paletteQ k := by unfold paletteQ; omega

theorem paletteQ_form {k : ℕ} (hk : 0<k) :
    paletteQ k=k^2-armA k^2-armB k^2 := by
  have H := arm_sum hk
  have E : paletteQ k+(armA k)^2+(armB k)^2=k^2 := by
    calc
      _ = (armA k+armB k+1)^2 := by unfold paletteQ; ring
      _ = _ := by rw [H]
  omega

theorem capacity_eq_Q_div_k {k : ℕ} (hk : 0<k) :
    capacityRate k=(paletteQ k:ℝ)/(k:ℝ) := by
  have hK : (k:ℝ)≠0 := by positivity
  have HA : (armA k:ℝ)+(armB k:ℝ)+1=(k:ℝ) := by exact_mod_cast arm_sum hk
  have HC : (paletteQ k:ℝ)=2*((armA k:ℝ)+1)*(armB k:ℝ)+2*(armA k:ℝ)+1 := by
    unfold paletteQ
    push_cast
    ring
  unfold capacityRate
  split_ifs with h
  · have hAB : armB k=armA k+1 := by obtain ⟨j,hj⟩ := h; unfold armA armB; omega
    have HR : (armB k:ℝ)=(armA k:ℝ)+1 := by exact_mod_cast hAB
    unfold evenRate
    rw [HC]
    field_simp
    rw [←HA,HR]
    ring
  · have hAB : armB k=armA k := by
      unfold armB armA
      by_contra hn
      apply h
      exact ⟨k/2, by omega⟩
    have HR : (armB k:ℝ)=(armA k:ℝ) := by exact_mod_cast hAB
    unfold oddRate
    rw [HC]
    field_simp
    rw [←HA,HR]
    ring

variable {ι : Type*} [Fintype ι] [Nonempty ι] {k : ℕ}

theorem planar_density_lower (C : ι → Shape k) (P : Set (ι×Point))
    (hk : 0<k) (hp : infinitePacking C P) (hm : infiniteMaximal C P) :
    ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop,
      (k:ℝ)/paletteQ k-ε ≤ ((occupiedSquare C P n).card:ℝ)/(n:ℝ)^2 := by
  intro ε hε
  obtain ⟨m,hmLarge⟩ := exists_nat_gt ((16*(k:ℝ))/ε)
  filter_upwards [eventually_ge_atTop (m+8*k+5)] with n hn
  have hNP : 0<n := by omega
  have HN : 8*(k:ℤ)+4<(n:ℤ) := by omega
  let : NeZero n := ⟨by omega⟩
  have h := finite_square_comparison (N:=n) C P hp hm hk HN
  have hR : 0<(paletteQ k:ℝ)/(k:ℝ) := div_pos (by exact_mod_cast paletteQ_pos k) (by exact_mod_cast hk)
  rw [capacity_eq_Q_div_k hk] at h
  have hi := (div_le_iff₀ hR).mpr (by simpa only [one_mul] using h)
  rw [one_div_div] at hi
  have hnR : (0:ℝ)<n := by exact_mod_cast hNP
  have hmn : (m:ℝ)≤n := by exact_mod_cast (show m≤n by omega)
  have he : 16*(k:ℝ)/(n:ℝ)≤ε := (div_le_iff₀ hnR).mpr (by
    have H := (div_lt_iff₀ hε).mp hmLarge
    nlinarith [mul_le_mul_of_nonneg_right hmn hε.le])
  rw [add_div,show 16*(k:ℝ)*(n:ℝ)/(n:ℝ)^2=16*(k:ℝ)/(n:ℝ) by field_simp] at hi
  linarith

#print axioms planar_density_lower
end KiwiLean.AuditA4
