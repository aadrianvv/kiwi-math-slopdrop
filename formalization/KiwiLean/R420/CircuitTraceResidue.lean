import KiwiLean.R420.CircuitGhostNormalization
import KiwiLean.R420.CircuitEvaluationFactor

/-! # On the whole top degree the actual circuit trace jump is point evaluation

Normalize the physical traces once at a common exterior facet. On any degree-d
polynomial, not just on a multiple of the wall support, their difference
is one scalar times evaluation at the signed circuit relation. The sign of
that scalar is determined by one genuinely gained facet. -/
noncomputable section
namespace KiwiLean.R420.Wall
open P26a.FaceRing P26a.FaceRing.Canonical MvPolynomial
set_option autoImplicit false
variable {V W U : Type*} [Fintype V] [DecidableEq V] [Fintype W] [Fintype U]
    {d : ℕ} {θ : Fin d→V→ℝ} {C : Finset V} {t u v₁ c : V→ℝ} {w : V}
local notation "H" => (Submodule.span ℝ (Set.range θ))
local notation "N" => DualPivot.Nodes H t
local notation "M" => MvPolynomial V ℝ

theorem ghost_trace_residue {f : W→V} {g : U→V}
    (i₀ : Function.Injective f) (i₁ : Function.Injective g)
    (Δ : Complex W) (Γ : Complex U) (tr : Canonical.Ring Δ (rowOn θ f)→ₗ[ℝ] ℝ)
    (τ : Canonical.Ring Γ (rowOn θ g)→ₗ[ℝ] ℝ)
    (R : DualPivot.RowFrame H d) (size : C.card=d+1) (circ : NormalizedRelation θ C w c)
    (sing x₀ : N) (ne : x₀≠sing) (tightC : DualPivot.active t sing.val=C)
    (simple : ∀x : N,x≠sing → (DualPivot.active t x.val).card=d)
    (center : ∀x : H,(∀j,x.val j≤0) → x=0)
    (left : DualPivot.ExteriorData R t sing u) (right : DualPivot.ExteriorData R t sing v₁)
    (fl : ∀S,sideFace f Δ S ↔ DualPivot.basisFace R u S)
    (fr : ∀S,sideFace g Γ S ↔ DualPivot.basisFace R v₁ S)
    (pos : 0<ambientTrace i₀ Δ tr (Anchored.product (DualPivot.active t x₀.val)))
    (pos' : 0<ambientTrace i₁ Γ τ (Anchored.product (DualPivot.active t x₀.val))) :
    ∃ α μ : ℝ, 0<α ∧ ∀ p : M,p.IsHomogeneous d →
      ambientTrace i₀ Δ tr p-α*ambientTrace i₁ Γ τ p=μ*aeval c p := by
  obtain ⟨α,positive,go⟩ := ghost_trace_on_tangent i₀ i₁ Δ Γ tr τ R sing x₀ ne
    tightC simple center left right fl fr pos pos'
  let A := ambientTrace i₀ Δ tr
  let B := ambientTrace i₁ Γ τ
  let L := A-α • B
  have tangent (b : V→ℝ) (fit : ∃h∈H,∀j∈C,h j=b j) {k : ℕ} (size' : k+1=d)
      (q : M) (hq : q.IsHomogeneous k) : L (Anchored.linear b*q)=0 :=
    sub_eq_zero.mpr (go b fit size' q hq)
  refine ⟨α,L ((X w)^d),positive,fun p hp=>?_⟩
  exact factor_at_point L c w (fun j {k} sz q hq=>
    coordinate_collapse circ (R.circuit_delete size) L tangent j sz q hq) p hp

/-- If the simplex opposite the normalized positive coordinate has positive
degree on one side and zero degree on the other, the two nonzero scalars
in the jump have the same sign after the explicit parity correction. -/
theorem residue_orientation (circ : NormalizedRelation θ C w c) (fit : DeleteFit θ C)
    (sz : C.card=d+1) (A B : M→ₗ[ℝ] ℝ) (α μ : ℝ)
    (factor : ∀p : M,p.IsHomogeneous d → A p-α*B p=μ*aeval c p)
    (gain : 0<A (Anchored.product (C.erase w)))
    (lost : B (Anchored.product (C.erase w))=0) :
    0<(-1:ℝ)^(C.filter (fun j=>c j<0)).card*μ := by
  classical
  let F := C.erase w
  have card : F.card=d := by have := Finset.card_erase_add_one circ.center;dsimp [F];omega
  have hom : (Anchored.product F).IsHomogeneous d := by
    have q := IsHomogeneous.prod F X (fun _=>1) (fun v _=>isHomogeneous_X ℝ v)
    simpa [Anchored.product,card] using q
  have jump := factor (Anchored.product F) hom
  rw [lost,mul_zero,sub_zero] at jump
  have proj : aeval c (Anchored.product F)=∏j∈F,c j := by simp [Anchored.product]
  rw [proj] at jump
  have good : 0<μ*(∏j∈F,c j) := by rw [←jump];exact gain
  have eqneg : F.filter (fun j=>c j<0)=C.filter (fun j=>c j<0) := by
    ext j
    simp only [F,Finset.mem_filter,Finset.mem_erase]
    constructor
    · exact fun h=>⟨h.1.2,h.2⟩
    rintro ⟨hj,neg⟩
    exact ⟨⟨fun e=>by rw [e,circ.one] at neg;norm_num at neg,hj⟩,neg⟩
  let e := (-1:ℝ)^(C.filter (fun j=>c j<0)).card
  have sign : 0<e*(∏j∈F,c j) := by
    change 0<(-1:ℝ)^(C.filter (fun j=>c j<0)).card*_
    rw [←eqneg,←Finset.prod_const, Finset.prod_filter,←Finset.prod_mul_distrib]
    apply Finset.prod_pos
    intro j hj
    split
    · rename_i h;rw [neg_one_mul];exact neg_pos.mpr h
    rename_i h
    rw [one_mul]
    exact (lt_or_gt_of_ne ((support_exact circ fit j).mpr (Finset.mem_of_mem_erase hj))).resolve_left h
  have pos' : 0<(e*μ)*(∏j∈F,c j)^2 := by
    rw [show (e*μ)*(∏j∈F,c j)^2=(e*(∏j∈F,c j))*(μ*(∏j∈F,c j)) by ring]
    exact mul_pos sign good
  exact pos_of_mul_pos_left pos' (sq_nonneg _)

#print axioms ghost_trace_residue
#print axioms residue_orientation
end KiwiLean.R420.Wall
