module

public import KiwiLean.P26a.FaceRigidity
public import KiwiLean.P26a.ModTwoHomology

public section

/-!
# Rigidity in all dimensions from the degree-five face-ring input

The two external face-ring results used in §4 are recorded together
as a hypothesis about reductions of four-dimensional homology spheres.
They are needed only at the base of the induction. No connectivity,
vertex counts, rank bounds, or conditions on the stars occur in that
hypothesis.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.FaceRing

open KiwiLean.P26a.FaceRing.Complex RigidityMatrix GradedPencil PencilBridge

universe u

variable {V : Type u} [DecidableEq V] {Δ : Complex V} {d : ℕ}

/-- An edge link has a top cycle, hence at least d-1 vertices.
Including the two endpoints gives d+1 vertices in both stars. -/
theorem Complex.HomologySphere.overlap (h : HomologySphere d Δ) (hd : 3 ≤ d) :
    Overlap Δ.Edge (d+1) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 + 1 := ⟨d - 2, by omega⟩
  intro v w edge
  let w' : Δ.Neighbors v := ⟨w, edge⟩
  have link := ((h.of_vertex v).of_vertex w').homology
  obtain ⟨s, card⟩ := link.many_vertices (by omega)
  let f (z : (Δ.link v).Neighbors w') := z.val.val
  have inj : Function.Injective f :=
    fun _ _ e => Subtype.ext (Subtype.ext e)
  have vn : v ∉ s.image f := by
    intro hv
    obtain ⟨z, _, eq⟩ := Finset.mem_image.mp hv
    exact z.val.property.1 eq.symm
  have wn : w ∉ s.image f := by
    intro hw
    obtain ⟨z, _, eq⟩ := Finset.mem_image.mp hw
    exact z.property.1 (Subtype.ext eq.symm)
  let t := insert v (insert w (s.image f))
  have cardt : t.card = k + 1 + 1 + 1 := by
    rw [show t = _ from rfl, Finset.card_insert_of_notMem (by simp [vn, edge.1]),
      Finset.card_insert_of_notMem wn, Finset.card_image_of_injective _ inj, card]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (k+1+1+1)) ≤ Fintype.card ↥t by
      rw [Fintype.card_fin, Fintype.card_coe, cardt])
  refine ⟨e.trans (Function.Embedding.subtype (· ∈ t)), ?_⟩
  intro i
  change Adjacent Δ.Edge v (e i).val ∧ Adjacent Δ.Edge w (e i).val
  have mem := (e i).property
  rcases Finset.mem_insert.mp mem with eq | mem
  · rw [eq]
    exact ⟨Or.inl rfl, Or.inr ⟨edge.1.symm, by rw [Finset.pair_comm]; exact edge.2⟩⟩
  rcases Finset.mem_insert.mp mem with eq | mem
  · rw [eq]
    exact ⟨Or.inr edge, Or.inl rfl⟩
  obtain ⟨z, _, eq⟩ := Finset.mem_image.mp mem
  rw [← eq]
  exact ⟨Or.inr z.val.property, Or.inr (Δ.star_edge v (some w') (some z.val) z.property)⟩

variable [Fintype V]

/-- A regular reduction with the duality and generic anisotropy
properties used in §4, expressed over the joint two-form field. -/
structure ReductionData (Δ : Complex V) where
  F : Type u
  L : Type u
  R : Type u
  n : Type u
  T : Type u
  [fieldF : Field F]
  [fieldL : Field L]
  [charL : CharZero L]
  [ringR : CommRing R]
  [algR : Algebra L R]
  [finiteR : FiniteDimensional L R]
  [indexR : Fintype n]
  [indexT : Fintype T]
  [ne : Nonempty n]
  [algL : Algebra F L]
  [algP : Algebra (MvPolynomial (T ⊕ T) F) L]
  [frac : IsFractionRing (MvPolynomial (T ⊕ T) F) L]
  [tower : IsScalarTower F (MvPolynomial (T ⊕ T) F) L]
  θ : Fin 5 → V → L
  reg : Δ.Regular 5 θ
  P : Pieces L R
  Q : QuotientData Δ θ P
  B : Based n T P
  G : Gorenstein B
  z : P.T
  gen : B.Generic F z

theorem ReductionData.rigid (D : ReductionData Δ) (small : Δ.Small) :
    GenericallyRigid Δ.Edge 6 := by
  classical
  obtain ⟨F, L, R, n, T, θ, reg, P, Q, B, G, z, gen⟩ := D
  exact six_rigid_of_face_ring small Q reg G gen

/-- External input from the standard face-ring theorem and the
anisotropy theorem. Only the case d=5 is used. -/
@[expose] def FaceRingInput : Prop :=
  ∀ {W : Type u} [DecidableEq W] [Fintype W] (Γ : Complex W),
    HomologySphere 5 Γ → Nonempty (ReductionData Γ)

/-- The rigidity assertion, conditional on the face-ring input in
dimension four. -/
theorem rigidity (input : FaceRingInput.{u}) (hd : 5 ≤ d)
    (h : HomologySphere d Δ) (small : Δ.Small) :
    GenericallyRigid Δ.Edge (d+1) := by
  classical
  induction d, hd using Nat.le_induction generalizing V with
  | base =>
    obtain ⟨data⟩ := input Δ h
    exact data.rigid small
  | succ k hk ih =>
    apply rigid_of_links (h.homology.connected (by omega)) (h.overlap (by omega))
    exact fun x => ih (h.of_vertex x) (small.link x)

#print axioms Complex.HomologySphere.overlap
#print axioms ReductionData.rigid
#print axioms rigidity

end KiwiLean.P26a.FaceRing
