import KiwiLean.R420.CircuitPhysicalWallHR
import KiwiLean.R420.CircuitWallRescale
import KiwiLean.R420.CircuitPhysicalJump
import KiwiLean.R420.CircuitStableRank

/-! # The unnormalized smaller physical chamber has maximal rank at the wall

A real wall support need not be strictly convex on the fixed chamber.
Here its exact smaller-side Lefschetz injectivity follows from lower HR
on its unchanged vertex figures and an actual proven nonface, after
undoing normalization on the physically present variables.  No wall
or larger-side Lefschetz hypothesis occurs. -/
noncomputable section
namespace KiwiLean.R420.Wall
open P26a.FaceRing P26a.FaceRing.Canonical Signature Module Filter
open scoped Topology
set_option autoImplicit false
universe w
variable {V W : Type w} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {d e : ℕ} {θ : Fin d→V→ℝ} {C : Finset V} {t b c : V→ℝ} {w₀ : V}
local notation "H" => (Submodule.span ℝ (Set.range θ))
local notation "N" => DualPivot.Nodes H t

theorem smaller_misses (R : DualPivot.RowFrame H d) (size : C.card=d+1)
    (circ : NormalizedRelation θ C w₀ c) (sing : N) (tightC : DualPivot.active t sing.val=C)
    (simple : ∀z : N,z≠sing → (DualPivot.active t z.val).card=d) (dir : 0<value c b) :
    ∀ᶠ h : ℝ in 𝓝 0,0<h → ¬ DualPivot.basisFace R (t+h • (-b)) (DualPivot.minusPart C c) := by
  classical
  let D := DualPivot.minusPart C c
  have sub : D⊆C := Finset.filter_subset _ _
  have nw : w₀∉D := fun hw=>by
    have neg := (Finset.mem_filter.mp (show w₀∈DualPivot.minusPart C c from hw)).2
    rw [circ.one] at neg
    norm_num at neg
  have proper : D≠C := fun eq=>nw (eq ▸ circ.center)
  filter_upwards [DualPivot.actual_face_exchange R size circ sing tightC simple dir] with h ex
  intro hp face
  have gain : D∈(DualPivot.rawFaces R (t+h • b))\(DualPivot.rawFaces R (t+h • (-b))) := by
    rw [(ex hp).1]
    exact Finset.mem_erase.mpr ⟨proper,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr sub,Finset.Subset.rfl⟩⟩
  exact (Finset.mem_sdiff.mp gain).2 ((DualPivot.mem_rawFaces _ _ _).mpr face)

theorem smaller_physical_rank (R : DualPivot.RowFrame H d) (dim : finrank ℝ H=d)
    (size : C.card=d+1) (edge : e+1=d) (big : 2≤d) (circ : NormalizedRelation θ C w₀ c)
    (sing : N) (tightC : DualPivot.active t sing.val=C)
    (simple : ∀z : N,z≠sing → (DualPivot.active t z.val).card=d)
    (positive : ∀j,0<t j) (center : ∀x : H,(∀j,x.val j≤0) → x=0) (dir : 0<value c b)
    (le : (DualPivot.minusPart C c).card≤(DualPivot.plusPart C c).card)
    (lower : HRIn.{w} e) :
    ∀ᶠ h : ℝ in 𝓝 0,0<h → ∀ (f : W↪V) (Δ : Complex W)
      (tr : Canonical.Ring Δ (rowOn θ f)→ₗ[ℝ] ℝ),
      PositiveTrace Δ (rowOn θ f) tr → Interpolates Δ (rowOn θ f) →
      (∀j,j∈Set.range f ↔ DualPivot.Contact H (t+h • (-b)) j) →
      (∀S,sideFace f Δ S ↔ DualPivot.basisFace R (t+h • (-b)) S) →
      ∀i r,i+i+r=d → finrank ℝ (ghostRaw f.injective Δ t tr i r).range =
          finrank ℝ (Grade (linear Δ (rowOn θ f)) i) := by
  classical
  let D := DualPivot.minusPart C c
  let M := DualPivot.plusPart C c
  have hs : D.card+M.card=d+1 := by
    obtain ⟨union,dis⟩ := DualPivot.sign_parts circ (R.circuit_delete size)
    rw [←Finset.card_union_of_disjoint dis,union,size]
  have pos : ∀ᶠ h : ℝ in 𝓝 0,∀j,0<(t+h • (-b)) j := by
    apply Filter.eventually_all.mpr
    intro j
    have co : Continuous (fun h : ℝ=>t j+h*(-b j)) := by fun_prop
    exact (isOpen_lt continuous_const co).mem_nhds (by simpa using positive j)
  filter_upwards [DualPivot.eventual_exterior R size circ sing tightC simple (-b),
    smaller_misses R size circ sing tightC simple dir,pos] with h near miss upos
  intro hp f Δ tr pt ip live table i r deg
  have reg : Regular ((linear Δ (rowOn θ f))^i) (Origin.descend Δ (rowOn θ f) (t∘f)^r) := by
    cases r with
    | zero =>
      intro a kernel
      apply Subtype.ext
      change a.val=0
      simpa only [pow_zero,one_mul] using kernel
    | succ k =>
      have z := chart_center_of_other_contact (θ:=θ) f t _ positive upos live center
      obtain ⟨τ,pu⟩ := chart_positive_trace f t (fun j=>positive _) Δ pt
      apply chart_regular f t (fun j=>positive _) Δ i (k+1)
      apply smaller_wall_regular_from_lower f Δ R dim edge (by omega) big positive center
        sing tightC simple near table z (R.circuit_delete size) (S:=D) (Finset.filter_subset _ _)
        (fun face=>(miss hp) ((table _).mp face)) _ lower τ pu
      change D.card≤M.card at le
      omega
  let _ := finite_reps V i
  let _ := finite_reps W i
  have g := ghostRaw_indices f.injective Δ t tr i r
  have sm (x y : Reps V i) : ghostRaw f.injective Δ t tr i r x y=ghostRaw f.injective Δ t tr i r y x := raw_symm _ _
  rw [←Signature.sum sm,g.1,g.2,Signature.sum raw_symm]
  exact raw_rank ip pt.1 deg reg

#print axioms smaller_misses
#print axioms smaller_physical_rank
end KiwiLean.R420.Wall
