import KiwiLean.Nill.Wave1_1ScaledFaceCount
import KiwiLean.Nill.Wave1_1NumeratorMass

open Set Filter MeasureTheory Polynomial
open scoped Pointwise Topology Polynomial PowerSeries
namespace KiwiLean.Wave1_1

theorem scaled_binomial_ratio (d m : ℕ) (hm : 0 < m) :
    Tendsto (fun n : ℕ => ((d+n*m).choose d : ℝ)/(n:ℝ)^d) atTop
      (𝓝 ((m:ℝ)^d/(d.factorial:ℝ))) := by
  have hmul : Tendsto (fun n : ℕ => n*m) atTop atTop := by
    apply tendsto_atTop.mpr
    intro r
    filter_upwards [eventually_ge_atTop r] with n hn
    exact hn.trans (Nat.le_mul_of_pos_right n hm)
  have H := ((binomial_shift_ratio d 0).comp hmul).const_mul ((m:ℝ)^d)
  simp only [Function.comp_def,Nat.sub_zero,mul_one_div] at H
  apply H.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  rw [Nat.cast_mul,mul_pow]
  have hmn : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hnn : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  field_simp

theorem scaled_face_ordinary_mass {d m : ℕ} (hm : 0 < m)
    (S : Finset (Option (Fin d))) :
    (ordinaryNumerator (Pi.basisFun ℝ (Fin d))
      (simplexFace (scaledSimplexBasis (show (m:ℝ) ≠ 0 by exact_mod_cast hm.ne')) S)).eval 1 =
      if S.Nonempty then (m:ℝ)^(S.card-1) else 1 := by
  classical
  let mR : ℝ := m
  have hmR : mR ≠ 0 := by dsimp [mR]; exact_mod_cast hm.ne'
  let B : AffineBasis (Option (Fin d)) ℝ (Fin d → ℝ) := scaledSimplexBasis hmR
  let A := Pi.basisFun ℝ (Fin d)
  change (ordinaryNumerator A (simplexFace B S)).eval 1 = _
  by_cases hS : S.Nonempty
  · rw [ite_eq_left hS]
    let T := simplexFace B S
    have hn : T.Nonempty := ((hS.to_set.image B).mono (subset_convexHull ℝ _))
    have hA : range B ⊆ Submodule.span ℤ (range A) := by
      rintro _ ⟨i,rfl⟩
      apply (standard_lattice_mem_iff _).mpr
      intro j
      change ∃ k : ℤ, scaledSimplexVertex mR i j = k
      by_cases h : i = some j
      · exact ⟨m,by simp [scaledSimplexVertex,h,mR]⟩
      · exact ⟨0,by simp [scaledSimplexVertex,h]⟩
    have hr : exposedFaceRank T = S.card := simplexFace_rank B S
    have hd : 0 < S.card := Finset.card_pos.mpr hS
    let r := S.card-1
    have hr' : S.card = r+1 := by dsimp [r]; omega
    let L (n : ℕ) := (ambientCount A T n:ℝ)
    have hL (n : ℕ) : L n = ((r+n*m).choose r:ℝ) := by
      change (Nat.card {x : Submodule.span ℤ (range A) // (x : Fin d → ℝ) ∈ (n:ℝ) • T}:ℝ) = _
      rw [standard_relative_count_eq_integerPiCount,show integerPiCount d T n = Nat.multichoose S.card (n*m) from
        scaled_face_count hm S hS n,Nat.multichoose_eq,hr']
      congr 1
      rw [show r+1+n*m-1 = r+n*m by omega]
      exact Nat.choose_symm_add.symm
    have hh := ordinaryNumerator_exact_of_face A (finite_range B) hA (simplexFace_exposed B S) hn
    have hSeries : ((ordinaryNumerator A T : ℝ[X]) : ℝ⟦X⟧) =
        PowerSeries.mk L * (1-PowerSeries.X)^(r+1) := by
      rw [hr,hr'] at hh
      exact hh
    have H := numerator_mass_from_count_limit r L ((m:ℝ)^r/(r.factorial:ℝ))
      (ordinaryNumerator A T) hSeries (by simpa only [hL] using scaled_binomial_ratio r m hm)
    have hne : (r.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
    rw [H,mul_div_cancel₀ _ hne]
  · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    simp [he,simplexFace,ordinaryNumerator]

#print axioms scaled_face_ordinary_mass
end KiwiLean.Wave1_1
