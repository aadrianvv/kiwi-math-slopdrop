import KiwiLean.R400.BEPerimeterSides
import KiwiLean.R400.BEFlatOrientation

namespace KiwiLean.R400.BEActualRealOrder
open Complex Set Function
open BECompactQuadrilateral BEPerimeterCoordinate BEPerimeterSides BEFlatOrientation ReflectedSlit
open scoped ComplexConjugate
noncomputable section

/-- The order on the compactification's finite real boundary cannot be
reversed. Between the prevertices over 2 and 1 a reversed chart would
decrease on an interval of the flat edge, contradicting holomorphic
orientation in the half-plane above that edge. -/
theorem coordinate_strictMono {f : ℂ → ℂ}
    (hc : ContinuousOn f {z : ℂ | 0 ≤ z.im})
    (ha : AnalyticOnNhd ℂ f upperHalf)
    (hu : MapsTo f upperHalf quadrilateral)
    (hb : ∀ t : ℝ, f (t : ℂ) ∈ finiteBoundary)
    (hi : Injective (fun t : ℝ => f (t : ℂ)))
    {b₁ b₂ : ℝ} (h₁ : f (b₁ : ℂ) = 1) (h₂ : f (b₂ : ℂ) = 2) :
    StrictMono (fun t : ℝ => coordinate (f (t : ℂ))) := by
  let G := fun t : ℝ => coordinate (f (t : ℂ))
  have gcont : Continuous G := by
    apply continuous_coordinate.comp
    apply continuousOn_univ.mp
    exact hc.comp Complex.continuous_ofReal.continuousOn (fun t _ => by simp)
  have gInj : Injective G := fun x y h =>
    hi (injectiveOn_coordinate (hb x) (hb y) h)
  have g1 : G b₁ = 1 := by change coordinate (f (b₁ : ℂ)) = 1; rw [h₁, coord_one]
  have g2 : G b₂ = 2 := by change coordinate (f (b₂ : ℂ)) = 2; rw [h₂, coord_two]
  rcases gcont.strictMono_of_inj gInj with mono | anti
  · exact mono
  exfalso
  have order : b₂ < b₁ := by
    by_contra! h
    have H := anti.antitone h
    rw [g1, g2] at H
    norm_num at H
  have flat (t : ℝ) (ht : t ∈ Ioo b₂ b₁) :
      (f (t : ℂ)).re = G t ∧ (f (t : ℂ)).im = 0 := by
    have p := anti ht.1
    have q := anti ht.2
    rw [g2] at p
    rw [g1] at q
    exact coord_flat_side (hb t) q p
  let U : Set ℂ := {z | z.re ∈ Ioo b₂ b₁}
  have openU : IsOpen U := Complex.continuous_re.isOpen_preimage _ isOpen_Ioo
  have symU : MapsTo conj U U := by
    intro z hz
    simpa [U] using hz
  have contU : ContinuousOn f (U ∩ {z : ℂ | 0 ≤ z.im}) :=
    hc.mono inter_subset_right
  have holoU (z : ℂ) (_ : z ∈ U) (hz : 0 < z.im) : DifferentiableAt ℂ f z :=
    (ha z hz).differentiableAt
  have realU (z : ℂ) (hz : z ∈ U) (hr : z.im = 0) : (f z).im = 0 := by
    have e : (z.re : ℂ) = z := by apply Complex.ext <;> simp [hr]
    rw [← e]
    exact (flat z.re hz).2
  have upperU (z : ℂ) (_ : z ∈ U) (hz : 0 < z.im) : 0 ≤ (f z).im :=
    (hu hz).1.le
  have onU (t : ℝ) (ht : t ∈ Ioo b₂ b₁) : (t : ℂ) ∈ U := by simpa [U] using ht
  have orient := strictMonoOn_real_edge openU symU contU holoU realU upperU onU hi.injOn
  let x := (2 * b₂ + b₁) / 3
  let y := (b₂ + 2 * b₁) / 3
  have hx : x ∈ Ioo b₂ b₁ := ⟨by dsimp [x]; linarith only [order],
    by dsimp [x]; linarith only [order]⟩
  have hy : y ∈ Ioo b₂ b₁ := ⟨by dsimp [y]; linarith only [order],
    by dsimp [y]; linarith only [order]⟩
  have hxy : x < y := by dsimp [x, y]; linarith only [order]
  have left := orient hx hy hxy
  change (f (x : ℂ)).re < (f (y : ℂ)).re at left
  rw [(flat x hx).1, (flat y hy).1] at left
  exact (anti hxy).not_gt left

end
end KiwiLean.R400.BEActualRealOrder
