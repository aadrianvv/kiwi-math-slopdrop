import KiwiLean.R189.IntrinsicProjection

/-!
# An aligned Euclidean frame for one R189 projection

A unit normal prepended to an orthonormal frame of the actual
perpendicular plane becomes an orthonormal frame of E. Its tail
coordinates commute exactly with the transverse projection. This is
the specific geometric input used by the later determinant comparison
in the first matched step (PROOF.md:280).
-/

noncomputable section

open Set Module
open KiwiLean.R189.MatchedProjection KiwiLean.R189.IntrinsicProjection
open scoped InnerProductSpace

namespace KiwiLean.R189.PeelFrame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def unitNormal (v : E) : E := ‖v‖⁻¹ • v

theorem norm_unitNormal {v : E} (vNonzero : v ≠ 0) : ‖unitNormal v‖ = 1 := by
  unfold unitNormal
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr vNonzero)

theorem inner_unitNormal_plane (v : E) (x : realNormalPlane v) :
    ⟪unitNormal v, (x : E)⟫_ℝ = 0 := by
  unfold unitNormal
  rw [real_inner_smul_left, mem_normalPlane.mp x.2, mul_zero]

/-- The normal and every intrinsic frame vector have zero cross pairings. -/
theorem joinedFrame_orthonormal {v : E} (vNonzero : v ≠ 0) {n : ℕ}
    (tail : OrthonormalBasis (Fin n) ℝ (realNormalPlane v)) :
    Orthonormal ℝ (Fin.cons (unitNormal v) (fun i : Fin n => (tail i : E))) := by
  rw [orthonormal_iff_ite]
  intro i j
  refine Fin.cases ?_ (fun i' => ?_) i
  · refine Fin.cases ?_ (fun j' => ?_) j
    · simp [norm_unitNormal vNonzero]
    · rw [Fin.cons_zero, Fin.cons_succ, ite_eq_right (Fin.succ_ne_zero j').symm]
      exact inner_unitNormal_plane v (tail j')
  · refine Fin.cases ?_ (fun j' => ?_) j
    · simp only [Fin.cons_zero, Fin.cons_succ, ite_eq_right (Fin.succ_ne_zero _)]
      rw [real_inner_comm]
      exact inner_unitNormal_plane v (tail i')
    · simp only [Fin.cons_succ, Fin.succ_inj]
      rw [← Submodule.coe_inner]
      exact (orthonormal_iff_ite.mp tail.orthonormal) i' j'

/-- Compatible orthonormal frames: the tail is literally the chosen
frame of the intrinsic plane, embedded in the old ambient space. -/
theorem exists_aligned_frames [FiniteDimensional ℝ E] {v : E} (vNonzero : v ≠ 0) {n : ℕ}
    (hDim : Module.finrank ℝ E = n + 1) :
    ∃ (tail : OrthonormalBasis (Fin n) ℝ (realNormalPlane v))
      (frame : OrthonormalBasis (Fin (n + 1)) ℝ E),
      frame 0 = unitNormal v ∧ ∀ i : Fin n, frame i.succ = (tail i : E) := by
  have planeDim : Module.finrank ℝ (realNormalPlane v) = n := by
    rw [realNormalPlane_finrank vNonzero, hDim]
    omega
  let tail := (stdOrthonormalBasis ℝ (realNormalPlane v)).reindex (finCongr planeDim)
  let family : Fin (n + 1) → E := Fin.cons (unitNormal v) (fun i : Fin n => (tail i : E))
  have orth : Orthonormal ℝ family := joinedFrame_orthonormal vNonzero tail
  have cardEq : Fintype.card (Fin (n + 1)) = Module.finrank ℝ E := by simp [hDim]
  let b := basisOfLinearIndependentOfCardEqFinrank' (K := ℝ) family orth.linearIndependent cardEq
  have bFamily : (b : Fin (n + 1) → E) = family :=
    coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
  let frame : OrthonormalBasis (Fin (n + 1)) ℝ E :=
    b.toOrthonormalBasis (bFamily.symm ▸ orth)
  have frameFamily : (frame : Fin (n + 1) → E) = family := by
    unfold frame
    rw [Module.Basis.coe_toOrthonormalBasis, bFamily]
  refine ⟨tail, frame, ?_, ?_⟩
  · simpa only [family, Fin.cons_zero] using congrFun frameFamily 0
  · intro i
    simpa only [family, Fin.cons_succ] using congrFun frameFamily i.succ

/-- The first column of the row belonging to v is its Euclidean length. -/
theorem aligned_head_coordinate {v : E} (vNonzero : v ≠ 0) {n : ℕ}
    (frame : OrthonormalBasis (Fin (n + 1)) ℝ E)
    (head : frame 0 = unitNormal v) :
    frame.toBasis.repr v 0 = ‖v‖ := by
  rw [frame.coe_toBasis_repr_apply, frame.repr_apply_apply, head,
    unitNormal, real_inner_smul_left, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr vNonzero), one_mul]

/-- The remaining coordinates of the normal vector vanish. -/
theorem aligned_tail_coordinate_normal {v : E} {n : ℕ}
    (tail : OrthonormalBasis (Fin n) ℝ (realNormalPlane v))
    (frame : OrthonormalBasis (Fin (n + 1)) ℝ E)
    (tailEq : ∀ i : Fin n, frame i.succ = (tail i : E)) (i : Fin n) :
    frame.toBasis.repr v i.succ = 0 := by
  rw [frame.coe_toBasis_repr_apply, frame.repr_apply_apply, tailEq i, real_inner_comm]
  exact mem_normalPlane.mp (tail i).2

/-- Exact coordinate commutation of the true transverse map and
deleting the first coordinate in the two compatible frames. -/
theorem aligned_tail_coordinate {v : E} (vNonzero : v ≠ 0) {n : ℕ}
    (tail : OrthonormalBasis (Fin n) ℝ (realNormalPlane v))
    (frame : OrthonormalBasis (Fin (n + 1)) ℝ E)
    (tailEq : ∀ i : Fin n, frame i.succ = (tail i : E)) (x : E) (i : Fin n) :
    tail.toBasis.repr (transverseToPlane v vNonzero x) i = frame.toBasis.repr x i.succ := by
  rw [tail.coe_toBasis_repr_apply, tail.repr_apply_apply, frame.coe_toBasis_repr_apply,
    frame.repr_apply_apply, tailEq i, Submodule.coe_inner]
  exact pair_transverse_right (tail i).2 x

/-- Projecting the adapted integer basis deletes exactly its normal
generator. This is an equality of integer submodules in the intrinsic
plane, not merely a statement about real span. -/
theorem intrinsicProject_eq_tail_span [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {v : L} (vNonzero : (v : E) ≠ 0) {n : ℕ} (b : Basis (Fin (n + 1)) ℤ L)
    (basisHead : b 0 = v) :
    intrinsicProject L (v : E) =
      Submodule.span ℤ (Set.range (fun i : Fin n =>
        transverseToPlane (v : E) vNonzero (b i.succ : E))) := by
  let q := transverseToPlane (v : E) vNonzero
  let qInt := q.restrictScalars ℤ
  let f : Fin (n + 1) → E := fun i => (b i : E)
  let projected := q ∘ f
  have mapped : intrinsicProject L (v : E) = L.map qInt := by
    ext y
    change (y : E) ∈ project (v : E) L ↔ y ∈ L.map qInt
    constructor
    · intro hy
      obtain ⟨z, hz, he⟩ := mem_project.mp hy
      exact Submodule.mem_map.mpr ⟨z, hz, Subtype.ext he⟩
    · rintro ⟨z, hz, rfl⟩
      exact mem_project.mpr ⟨z, hz, rfl⟩
  have originalSpan : Submodule.span ℤ (Set.range f) = L := by
    have bCoe : (b.ofZLatticeBasis ℝ L : Fin (n + 1) → E) = f :=
      funext (b.ofZLatticeBasis_apply ℝ L)
    simpa only [bCoe] using b.ofZLatticeBasis_span ℝ
  have projectedHead : projected 0 = 0 := by
    apply Subtype.ext
    change transverse (v : E) (b 0 : E) = 0
    rw [basisHead, transverse_self vNonzero]
  have mapRange : qInt '' (Set.range f) = Set.range projected := by
    ext x
    constructor
    · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨f i, ⟨i, rfl⟩, rfl⟩
  calc
    _ = L.map qInt := mapped
    _ = (Submodule.span ℤ (Set.range f)).map qInt := by rw [originalSpan]
    _ = Submodule.span ℤ (Set.range projected) := by rw [Submodule.map_span, mapRange]
    _ = _ := by
      apply le_antisymm
      · apply Submodule.span_le.mpr
        rintro _ ⟨i, rfl⟩
        refine Fin.cases ?_ (fun j => ?_) i
        · rw [projectedHead]
          exact Submodule.zero_mem _
        · exact Submodule.subset_span ⟨j, rfl⟩
      · apply Submodule.span_mono
        rintro _ ⟨j, rfl⟩
        exact ⟨j.succ, rfl⟩

end KiwiLean.R189.PeelFrame
