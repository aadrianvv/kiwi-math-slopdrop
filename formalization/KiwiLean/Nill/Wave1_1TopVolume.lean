import KiwiLean.Nill.Wave1_1TopGeometry

open Set Filter MeasureTheory
open scoped Pointwise Topology InnerProductSpace
namespace KiwiLean.Wave1_1

variable {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Fintype J] [Nonempty J]

theorem top_model_vol_eq {d : ℕ} [Nonempty (Fin d)]
    (b : OrthonormalBasis (Fin d) ℝ E) (A : Module.Basis (Fin d) ℝ E) (v : J → E)
    (hv : ∀ j, v j ∈ Submodule.span ℤ (range A))
    (hs : vectorSpan ℝ (convexHull ℝ (range v)) = ⊤)
    (M : StandardLatticeModel d (ambientCount A (convexHull ℝ (range v)))) :
    M.vol = relativeLatticeVolume A (convexHull ℝ (range v)) := by
  classical
  let P := convexHull ℝ (range v)
  let : Nonempty M.vertices := M.nonempty.to_subtype
  have he : range (Subtype.val : M.vertices → Fin d → ℝ) = M.vertices := Subtype.range_coe
  have H := integerPiCount_tendsto_volume (Subtype.val : M.vertices → Fin d → ℝ)
    (fun j => M.integral _ j.property) (he ▸ M.fullSpan)
  rw [he] at H
  simp only [M.counts] at H
  have hd : Module.finrank ℝ E = d := by rw [Module.finrank_eq_card_basis A,Fintype.card_fin]
  have H' := lattice_count_scaled_converges_to_volume b A v hv hs
  rw [hd] at H'
  exact tendsto_nhds_unique H H'

omit [MeasurableSpace E] [BorelSpace E] in
/-- The actual normalized volume is bounded below linearly in width.
Use any top facet, whose unit-dilation lattice has a uniform lower
volume bound (the same bound follows already from dilation zero). -/
theorem top_face_inverse_volume {S : Set E} (hS : S.Finite)
    [Fintype (exposedFaceSet (convexHull ℝ S))]
    {d : ℕ} (A : Module.Basis (Fin d) ℝ E)
    (hA : S ⊆ Submodule.span ℤ (range A))
    (hn : (convexHull ℝ S).Nonempty)
    (hr : exposedFaceRank (convexHull ℝ S) = d+1) (hd : 0 < d)
    (D : ℝ)
    (hTop : let P := convexHull ℝ S
      ∑ G ∈ primalFaceCovers P ⟨P,IsExposed.refl _⟩, actualFaceVolume A hS hA G ≤
        D * actualFaceVolume A hS hA ⟨P,IsExposed.refl _⟩) :
    1 ≤ actualFaceCountConstant (d+1) 0 * D *
      actualFaceVolume A hS hA ⟨convexHull ℝ S,IsExposed.refl _⟩ := by
  classical
  let P := convexHull ℝ S
  let Q : exposedFaceSet P := ⟨P,IsExposed.refl _⟩
  have hproper : (∅ : Set E) ⊂ P := by
    obtain ⟨x,hx⟩ := hn
    exact Set.ssubset_iff_exists.mpr ⟨empty_subset _,x,hx,notMem_empty x⟩
  obtain ⟨G,hG,_,hGP,hRank⟩ := exposed_interval_last_step hS isExposed_empty Q.property hproper
  let R : exposedFaceSet P := ⟨G,hG⟩
  have hRC : R ∈ primalFaceCovers P Q :=
    (primalFaceCovers_iff Q R).mpr ⟨hGP,hRank⟩
  change exposedFaceRank G + 1 = exposedFaceRank (convexHull ℝ S) at hRank
  have hgn : G.Nonempty := nonempty_of_positive_face_rank G (by omega)
  have hzero : ambientCount A G 0 = 1 := by
    unfold ambientCount
    rw [Nat.cast_zero,zero_smul_set hgn]
    let U := {x : Submodule.span ℤ (range A) // (x:E) ∈ ({0}:Set E)}
    have : Unique U := ⟨⟨⟨0,rfl⟩⟩,fun x => Subtype.ext (Subtype.ext x.property)⟩
    change Nat.card U = 1
    simp
  obtain ⟨hC,HC⟩ := ambient_face_small_count_cap hS A hA (d+1) 0 hr.le
  have H := HC R hgn 0 le_rfl
  change (ambientCount A G 0:ℝ) ≤ _ at H
  rw [hzero,Nat.cast_one] at H
  have hh := Finset.single_le_sum (f := actualFaceVolume A hS hA)
    (fun i _ => actualFaceVolume_nonneg A hS hA i) hRC
  have hV := hh.trans hTop
  rw [mul_assoc]
  exact H.trans (mul_le_mul_of_nonneg_left hV (zero_le_one.trans hC))

#print axioms top_model_vol_eq
#print axioms top_face_inverse_volume
end KiwiLean.Wave1_1
