import KiwiLean.S0003.OffsetBallGeometry

/-! Uniform first-order radial approximation for a finite union of
equal-radius shifted balls, with no separation assumption. -/
namespace KiwiLean.S0003
open scoped RealInnerProductSpace
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem union_microscopic_radial {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (Y : ι → H) (θ : H) (hθ : ‖θ‖=1) (ζ δ B : ℝ)
    (hd : 0 ≤ δ) (hB : ∀ i ∈ S, ‖Y i‖ ≤ B)
    (hr : 1/2 ≤ 1-ζ*δ) (hsmall : δ*B ≤ 1-ζ*δ) :
    |S.sup' hS (fun i => rayExtent (1-ζ*δ) δ θ (Y i)) -
      (1-ζ*δ+δ*S.sup' hS (fun i => ⟪θ,Y i⟫))| ≤ 2*B^2*δ^2 := by
  classical
  let f : ι → ℝ := fun i => rayExtent (1-ζ*δ) δ θ (Y i)
  let a : ι → ℝ := fun i => ⟪θ,Y i⟫
  have he (i : ι) (hi : i ∈ S) : |f i-(1-ζ*δ+δ*a i)| ≤ 2*B^2*δ^2 :=
    actual_microscopic_radial θ (Y i) hθ ζ δ B hd (hB i hi) hr hsmall
  change |S.sup' hS f-(1-ζ*δ+δ*S.sup' hS a)| ≤ 2*B^2*δ^2
  obtain ⟨i,hi,hie⟩ := Finset.exists_mem_eq_sup' hS f
  obtain ⟨j,hj,hje⟩ := Finset.exists_mem_eq_sup' hS a
  apply abs_le.mpr
  constructor
  · have hjf : f j ≤ S.sup' hS f := Finset.le_sup' f hj
    have hjerr := (abs_le.mp (he j hj)).1
    rw [hje]
    linarith
  · have hia : a i ≤ S.sup' hS a := Finset.le_sup' a hi
    have hmul := mul_le_mul_of_nonneg_left hia hd
    have hierr := (abs_le.mp (he i hi)).2
    rw [hie]
    linarith

theorem union_contains_origin_projection {ι : Type*} (S : Finset ι)
    (hS : S.Nonempty) (Y : ι → H) (θ : H)
    (i : ι) (hi : i ∈ S) (hy : Y i = 0) :
    0 ≤ S.sup' hS (fun j => ⟪θ,Y j⟫) := by
  rw [Finset.le_sup'_iff]
  exact ⟨i,hi,by simp [hy]⟩

#print axioms union_microscopic_radial
#print axioms union_contains_origin_projection
end
end KiwiLean.S0003
