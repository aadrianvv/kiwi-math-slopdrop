import KiwiLean.R404.FillRestore

/-! # Almost every tuple avoids cell boundaries and pairwise tangencies -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Fill
open Set Filter MeasureTheory Clock GPSLocal GPSLocal.Splice GPSMarks Bridge
open scoped Classical
variable {k : ℕ} {e γ ρ : ℝ} {y : Tuple k}
open Snapshot
open scoped Topology

theorem avoid (L : Tuple k →ₗ[ℝ] ℝ) (t : ℝ) (miss : ∃ z, L z ≠ t) :
    ∀ᵐ y : Tuple k, L y ≠ t := by
  let V : AffineSubspace ℝ (Tuple k) := {
    carrier := {x | L x = t}
    smul_vsub_vadd_mem' := by
      intro c p q z hp hq hz
      simp only [mem_ofPred_eq] at hp hq hz ⊢
      simp [vsub_eq_sub,vadd_eq_add,hp,hq,hz] }
  have ne : V ≠ ⊤ := by
    obtain ⟨z,hz⟩ := miss
    intro eq
    exact hz (show z∈V by rw [eq];trivial)
  exact ae_iff.mpr (measure_mono_null (fun _ hx => not_not.mp hx)
    (Measure.addHaar_affineSubspace MeasureTheory.volume V ne))

def interior (y : Tuple k) :=
  ∀ i, (↑⌊(y i).1⌋:ℝ) < (y i).1 ∧ (↑⌊(y i).2⌋:ℝ) < (y i).2

theorem interior_ae (k : ℕ) : ∀ᵐ y : Tuple k, interior y := by
  apply ae_all_iff.mpr
  intro i
  let x : Tuple k →ₗ[ℝ] ℝ := (LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.proj i)
  let z : Tuple k →ₗ[ℝ] ℝ := (LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.proj i)
  have miss (n : ℤ) : ∀ᵐ y : Tuple k, (y i).1 ≠ n ∧ (y i).2 ≠ n := by
    have d : (n:ℝ)+1 ≠ n := by linarith
    exact (avoid x n ⟨fun _ => (n+1,0),d⟩).and (avoid z n ⟨fun _ => (0,n+1),d⟩)
  filter_upwards [ae_all_iff.mpr miss] with y h
  exact ⟨lt_of_le_of_ne (Int.floor_le _) (h _).1.symm,lt_of_le_of_ne (Int.floor_le _) (h _).2.symm⟩

theorem clean_ae (k : ℕ) (γ : ℝ) (ep : 0 < e) : ∀ᵐ y : Tuple k, clean γ e y := by
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro j
  have off (L : Tuple k →ₗ[ℝ] ℝ) : ∀ᵐ y : Tuple k, γ * |L y| ≠ e := by
    filter_upwards [avoid (γ • L) e ⟨0,by simp [ep.ne]⟩,
      avoid ((-γ) • L) e ⟨0,by simp [ep.ne]⟩] with y h g
    rcases le_total 0 (L y) with l | l
    · rw [abs_of_nonneg l];exact h
    rw [abs_of_nonpos l,mul_neg,← neg_mul];exact g
  let x : Tuple k →ₗ[ℝ] ℝ :=
    (LinearMap.fst ℝ ℝ ℝ).comp ((LinearMap.proj i : Tuple k →ₗ[ℝ] (ℝ × ℝ)) - LinearMap.proj j)
  let z : Tuple k →ₗ[ℝ] ℝ :=
    (LinearMap.snd ℝ ℝ ℝ).comp ((LinearMap.proj i : Tuple k →ₗ[ℝ] (ℝ × ℝ)) - LinearMap.proj j)
  filter_upwards [off x,off z] with y h g
  simp only [Prod.dist_eq,Real.dist_eq]
  rcases max_choice |(y i).1-(y j).1| |(y i).2-(y j).2| with l|l
  · rw [l];exact h
  rw [l];exact g

#print axioms clean_ae
#print axioms interior_ae
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Fill
