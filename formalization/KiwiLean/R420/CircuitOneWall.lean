import KiwiLean.R420.CircuitSmallerSide
import KiwiLean.R420.CircuitAmbientHilbert
import KiwiLean.R420.CircuitLocalTransport
import KiwiLean.R420.CircuitExpectedFlip
import KiwiLean.R420.CircuitIndexPrediction

/-! # The real single-wall Hodge index comparison
The hypotheses describe actual chambers by their contact and face tables,
the lower-dimensional HR hypothesis, and positive traces in the physical
face rings. No regularity or trace-residue assumption is made at the wall.
Matching the indices predicted by the Hilbert vector on ONE side is
equivalent to matching them on the other, in every lower-half degree.
Inactive variables can be different on the two sides. -/
noncomputable section
namespace KiwiLean.R420.Wall
open P26a.FaceRing P26a.FaceRing.Canonical Signature Module Filter
open scoped Topology
set_option autoImplicit false
universe w
variable {V W U : Type w} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    [Fintype U] [DecidableEq U] {d e : ℕ} {θ : Fin d→V→ℝ} {C : Finset V}
    {t b c : V→ℝ} {w₀ : V}
local notation "H" => (Submodule.span ℝ (Set.range θ))
local notation "N" => DualPivot.Nodes H t

theorem actual_one_wall (R : DualPivot.RowFrame H d) (dim : finrank ℝ H=d)
    (size : C.card=d+1) (edge : e+1=d) (big : 2≤d)
    (circ : NormalizedRelation θ C w₀ c) (sing : N) (tightC : DualPivot.active t sing.val=C)
    (simple : ∀z : N,z≠sing → (DualPivot.active t z.val).card=d)
    (positive : ∀j,0<t j) (center : ∀x : H,(∀j,x.val j≤0) → x=0) (dir : 0<value c b)
    (order : (DualPivot.minusPart C c).card ≤ (DualPivot.plusPart C c).card)
    (lower : HRIn.{w} e) :
    ∀ᶠ h : ℝ in 𝓝 0,0<h → ∀ (f : W↪V) (g : U↪V) (Δ : Complex W) (Γ : Complex U)
      (tr : Canonical.Ring Δ (rowOn θ f)→ₗ[ℝ] ℝ) (τ : Canonical.Ring Γ (rowOn θ g)→ₗ[ℝ] ℝ),
      PositiveTrace Δ (rowOn θ f) tr → PositiveTrace Γ (rowOn θ g) τ →
      Interpolates Δ (rowOn θ f) → Interpolates Γ (rowOn θ g) → Shell Δ d → Shell Γ d →
      (∀j,j∈Set.range g ↔ DualPivot.Contact H (t+h • (-b)) j) →
      (∀S,sideFace f Δ S ↔ DualPivot.basisFace R (t+h • b) S) →
      (∀S,sideFace g Γ S ↔ DualPivot.basisFace R (t+h • (-b)) S) →
      ∀i r,i+i+r=d → ∀ᶠ v : ℝ in 𝓝 0,0<v →
        (correctIndices Δ (rowOn θ f) tr ((t+v • b)∘f) i r ↔
         correctIndices Γ (rowOn θ g) τ ((t+v • (-b))∘g) i r) := by
  classical
  let D := DualPivot.minusPart C c
  let P := DualPivot.plusPart C c
  have fit := R.circuit_delete size
  have cards : D.card+P.card=d+1 := by
    obtain ⟨eq,dis⟩ := DualPivot.sign_parts circ fit
    rw [←Finset.card_union_of_disjoint dis,eq,size]
  have ord : D.card≤P.card := order
  have wall : value c t=0 := by
    rw [←equation_val]
    exact (equation_zero_iff circ fit t).mpr ⟨sing.val,fun j hj=>DualPivot.mem_active.mp (tightC ▸ hj)⟩
  filter_upwards [physical_trace_flip (W:=W) (U:=U) R size circ sing tightC simple positive center dir,
    smaller_physical_rank (W:=U) R dim size edge big circ sing tightC simple positive center dir order lower,
    smaller_misses R size circ sing tightC simple dir,
    DualPivot.actual_face_exchange R size circ sing tightC simple dir] with h trace rank miss exchange
  intro hp f g Δ Γ tr τ pt pu ip iq sh so live ft gt i r deg
  obtain ⟨α,μ,cp,orientation,factor⟩ := trace hp f g Δ Γ tr τ pt pu ft gt
  let Bs := DualPivot.rawFaces R (t+h • (-b))
  let Gs := DualPivot.rawFaces R (t+h • b)
  have st (S : Finset V) : S∈Bs ↔ sideFace g Γ S := (DualPivot.mem_rawFaces _ _ _).trans (gt _).symm
  have bt (S : Finset V) : S∈Gs ↔ sideFace f Δ S := (DualPivot.mem_rawFaces _ _ _).trans (ft _).symm
  have step (j : ℕ) (hj : j ≤ i) :
      physicalHilbert Δ (rowOn θ f) j=physicalHilbert Γ (rowOn θ g) j+if D.card≤j then 1 else 0 := by
    have q := reindexed_hilbert_jump g f Bs Gs st bt so sh iq ip pu pt
      (C:=C) (D:=D) (M:=P) (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      size ord (exchange hp).1 (exchange hp).2 j
    have jt : j<P.card := by omega
    simp only [jt,and_true] at q
    have qq : finrank ℝ (Grade (linear Δ (rowOn θ f)) j)=finrank ℝ (Grade (linear Γ (rowOn θ g)) j) + if D.card≤j then 1 else 0 := q
    unfold physicalHilbert
    split_ifs at qq ⊢ <;> omega
  have eqdim (small : i<D.card) :
      finrank ℝ (Grade (linear Δ (rowOn θ f)) i)=finrank ℝ (Grade (linear Γ (rowOn θ g)) i) := by
    have q := step i le_rfl
    simp [physicalHilbert,small.not_ge] at q
    exact q
  have jump := local_index_transport f.injective g.injective Δ Γ ip iq tr τ c α μ cp factor t b
    wall dir i r deg w₀ (by rw [circ.one];norm_num) D (fun bad=>(miss hp) ((gt _).mp bad))
    (fun j hj=>(support_exact circ fit _).mpr ((Finset.filter_subset _ _) hj))
    orientation (by omega) eqdim (rank hp g Γ τ pu iq live gt i r deg)
  filter_upwards [jump] with v cmp
  intro vp
  obtain ⟨a,z⟩ := cmp vp
  have gcorrect := predicted_iff i D.card step a z
  have fids := ghostRaw_indices f.injective Δ (t+v • b) tr i r
  have gids := ghostRaw_indices g.injective Γ (t+v • (-b)) τ i r
  rwa [fids.1,fids.2,gids.1,gids.2] at gcorrect

#print axioms actual_one_wall
end KiwiLean.R420.Wall
