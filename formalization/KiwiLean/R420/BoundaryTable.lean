import KiwiLean.R420.DualFacetTable
import KiwiLean.R420.CircuitAffineFaces
import KiwiLean.R420.FacetRows
import KiwiLean.R420.Center

/-! Identify the actual affine exposed-face table with the compact
feasible-row table; on a simplicial boundary all true d-contact bases
are nondegenerate, with strictly separated remaining inequalities. -/
noncomputable section
namespace KiwiLean.R420.Wall
open P26a.FaceRing P26a.FaceRing.Canonical P26a.Koszul Module Matrix Filter Topology
set_option autoImplicit false
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {d : ℕ}

omit [DecidableEq V] in
theorem exact_tight_iff (_Δ : Complex V) (M : Fin d → V → ℝ)
    (center : Centered M) (S : Finset V) :
    DualPivot.PresentedFace (Submodule.span ℝ (Set.range (prepend 1 M))) S ↔
      ∃ x : Fin d → ℝ, (∀ v, rayRead M x v ≤ 1) ∧ (∀ v, v∈S ↔ rayRead M x v=1) := by
  classical
  rw [Section.affineRows]
  let H := Submodule.span ℝ (Set.range M)
  have c (u : H) (h : ∀ v, u.val v ≤ 0) : u=0 := by
    apply Subtype.ext
    have e := center (-u.val) (H.neg_mem u.property) (fun v => neg_nonneg.mpr (h v))
    exact neg_eq_zero.mp e
  rw [DualPivot.affine_tight_iff (t:=(1:V→ℝ)) (H:=H) (fun _=>one_pos) c]
  constructor
  · rintro ⟨u,hu,act⟩
    obtain ⟨x,xe⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp u.property
    have same : rayRead M x = u.val := (rayRead_eq_sum (Matrix.of M) x).trans xe
    refine ⟨x,fun v => ?_,fun v=>?_⟩
    · rw [same]; exact hu v
    · rw [same,← act,DualPivot.mem_active]
      rfl
  · rintro ⟨x,hx,he⟩
    have mem : rayRead M x ∈ H := by
      change rayRead (Matrix.of M) x ∈ H
      rw [rayRead_eq_sum]
      exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i)))
    let u : H := ⟨rayRead M x,mem⟩
    refine ⟨u,hx,?_⟩
    ext v
    rw [DualPivot.mem_active]
    exact (he v).symm

omit [DecidableEq V] in
theorem feasible_face (Δ : Complex V) (M : Fin d → V → ℝ)
    (center : Centered M)
    (boundary : Boundary Δ (Submodule.span ℝ (Set.range (prepend 1 M))))
    (S : Finset V) : feasibleSet M S ↔ Δ.face S := by
  classical
  constructor
  · rintro ⟨x,hx,he⟩
    let T := Finset.univ.filter (fun v => rayRead M x v = 1)
    have hT : Δ.face T := (boundary T).mpr ((exact_tight_iff Δ M center T).mpr
      ⟨x,hx,fun v => by simp [T]⟩)
    exact Δ.down (fun v hv=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,he v hv⟩) hT
  · intro hs
    obtain ⟨x,hx,h⟩ := (exact_tight_iff Δ M center S).mp ((boundary S).mp hs)
    exact ⟨x,hx,fun v hv=>(h v).mp hv⟩

omit [Fintype V] [Nonempty V] in
theorem facet_matrix_nz (Δ : Complex V) (M : Fin d → V → ℝ)
    (interp : Interpolates Δ M) (f : Fin d ↪ V)
    (face : Δ.face (Finset.univ.image f)) : (faceMatrix M f).det ≠ 0 := by
  classical
  have sur : Function.Surjective (faceMatrix M f).mulVec := by
    intro w
    obtain ⟨c,hc⟩ := interp _ face (Function.extend f w 0)
    refine ⟨c,funext fun i=>?_⟩
    have e := hc (f i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    rw [f.injective.extend_apply] at e
    change (∑ j, M j (f i) * c j)=w i
    exact e
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.mulVec_surjective_iff_isUnit.mp sur))

theorem boundary_simple_basis (Δ : Complex V) (M : Fin d → V → ℝ)
    (center : Centered M)
    (boundary : Boundary Δ (Submodule.span ℝ (Set.range (prepend 1 M))))
    (interp : Interpolates Δ M) (dim : ∀ S, Δ.face S → S.card ≤ d) :
    simpleBasisTable M := by
  classical
  intro f h
  obtain ⟨x,hx,he⟩ := h
  let F : Finset V := Finset.univ.image f
  let T : Finset V := Finset.univ.filter (fun v => rayRead M x v=1)
  have ft : F⊆T := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he i⟩
  have faceT : Δ.face T := (feasible_face Δ M center boundary T).mp
    ⟨x,hx,fun v hv=>(Finset.mem_filter.mp hv).2⟩
  have faceF : Δ.face F := Δ.down ft faceT
  have cardF : F.card=d := by simp [F,Finset.card_image_of_injective _ f.injective]
  have FTeq : F=T := Finset.eq_of_subset_of_card_le ft (by rw [cardF];exact dim T faceT)
  have nz := facet_matrix_nz Δ M interp f faceF
  refine ⟨nz,fun v h=>?_⟩
  rw [← faceRow_unique f nz x he]
  exact lt_of_le_of_ne (hx v) (fun e=>h (by
    have ht : v∈T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩
    rw [← FTeq] at ht
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp ht
    exact ⟨i,hi⟩))

#print axioms boundary_simple_basis
end KiwiLean.R420.Wall
