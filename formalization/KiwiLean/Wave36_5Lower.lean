import KiwiLean.Wave36_5Kendall
import KiwiLean.Wave36_5Hilbert

/-! Wave 36.5: the sharp distortion lower bound for all Hilbert maps. -/
namespace KiwiLean.Wave36_5Lower

open KiwiLean.Wave36_5Induction KiwiLean.Wave36_5Hilbert KiwiLean.Wave36_5Kendall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every edge-normalized embedding of the permutohedron graph into a real
inner product space has distortion at least the claimed sharp constant. -/
theorem sharp_distortion_lower (n : ℕ) (hn : 0 < n) (f : P n → E)
    (edge : ∀ p : P n, ∀ j : Fin n, ‖f (p*adjSwap j)-f p‖ ≤ 1)
    (D : ℝ)
    (lower : ∀ p q : P n, (((swapGraph n).dist p q : ℕ):ℝ) ≤ D*‖f q-f p‖) :
    3*((n:ℝ)+1)*(n:ℝ)/(2*((n:ℝ)+2)) ≤ D^2 := by
  obtain ⟨p,hp⟩ := antipodal_pair_bound n hn f edge
  have H := reversal_dist_lower n p
  have hh : ((n:ℝ)+1)*(n:ℝ) ≤ 2*((swapGraph n).dist p (p*Fin.revPerm):ℝ) := by
    exact_mod_cast H
  have H' := lower p (p*Fin.revPerm)
  let a := ((n:ℝ)+1)*(n:ℝ)/2
  let W := ((n:ℝ)+1)*(n:ℝ)*((n:ℝ)+2)/6
  have ha : 0 ≤ a := by
    unfold a
    positivity
  have hw : 0 < W := by
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    unfold W
    positivity
  have hw' : ‖f (p*Fin.revPerm)-f p‖^2 ≤ W := hp
  have H'' : a ≤ D*‖f (p*Fin.revPerm)-f p‖ := by
    unfold a
    linarith
  have hy : a^2 ≤ D^2*W := by
    calc
      _ ≤ (D*‖f (p*Fin.revPerm)-f p‖)^2 := pow_le_pow_left₀ ha H'' 2
      _ = D^2*‖f (p*Fin.revPerm)-f p‖^2 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hw' (sq_nonneg _)
  have he : (3*((n:ℝ)+1)*(n:ℝ)/(2*((n:ℝ)+2)))*W = a^2 := by
    unfold W a
    have hpos : (n:ℝ)+2 ≠ 0 := by positivity
    field_simp
    ring
  apply le_of_mul_le_mul_right _ hw
  rwa [he]

#print axioms sharp_distortion_lower
end KiwiLean.Wave36_5Lower
