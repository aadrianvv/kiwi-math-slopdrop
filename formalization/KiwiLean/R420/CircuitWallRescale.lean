import KiwiLean.R420.DiagonalTrace
import KiwiLean.R420.CircuitActiveInterpolation
import KiwiLean.R420.CircuitActiveVariables

/-! # Undoing the wall-support normalization on the actual active vertices

A positive supporting function normalizes every surviving coordinate by
a different factor. The corresponding diagonal quotient equivalence
transports injectivity of multiplication by the unit support back to the
original support, in the same homogeneous degree. The normalized angular
rows are centered even when the set of contacts was chosen at a different
nearby strictly positive support. -/
noncomputable section
namespace KiwiLean.R420.Wall
open P26a.FaceRing P26a.FaceRing.Canonical
set_option autoImplicit false
variable {V W : Type*} [Fintype W] {d : ℕ} {θ : Fin d→V→ℝ}
local notation "H" => (Submodule.span ℝ (Set.range θ))

theorem chart_positive_trace (f : W→V) (t : V→ℝ) (hp : ∀j,0<t (f j))
    (Δ : Complex W) {tr : Canonical.Ring Δ (rowOn θ f)→ₗ[ℝ] ℝ}
    (pt : PositiveTrace Δ (rowOn θ f) tr) :
    ∃ τ : Canonical.Ring Δ (rowChart θ f t)→ₗ[ℝ] ℝ, PositiveTrace Δ (rowChart θ f t) τ := by
  let c := fun j=>t (f j)
  have rel (i j) : rowChart θ f t i j*c j=rowOn θ f i j :=
    div_mul_cancel₀ _ (hp j).ne'
  exact ⟨_,diag_positive_trace Δ _ _ c rel (fun j=>(hp j).ne') tr pt hp⟩

theorem chart_regular (f : W→V) (t : V→ℝ) (hp : ∀j,0<t (f j)) (Δ : Complex W) (i k : ℕ)
    (reg : Regular ((linear Δ (rowChart θ f t))^i) (Origin.descend Δ (rowChart θ f t) 1 ^ k)) :
    Regular ((linear Δ (rowOn θ f))^i) (Origin.descend Δ (rowOn θ f) (t∘f) ^ k) := by
  let c := fun j=>(t (f j))⁻¹
  have nc (j) : c j≠0 := inv_ne_zero (hp j).ne'
  have rel (m j) : rowOn θ f m j * c j=rowChart θ f t m j := (div_eq_mul_inv _ _).symm
  let e := diagRingEquiv Δ _ _ c rel nc
  have supp : e (Origin.descend Δ (rowOn θ f) (t∘f))=Origin.descend Δ (rowChart θ f t) 1 := by
    change diagRingHom Δ _ _ c rel (Canonical.project Δ _ (form (t∘f)))=_
    rw [diag_support]
    have one : (fun j=>(t∘f) j*c j)=(1 : W→ℝ) := funext (fun j=>mul_inv_cancel₀ (hp j).ne')
    rw [one]
    rfl
  intro a zero
  have ga : e a.val∈(linear Δ (rowChart θ f t))^i := by
    rw [←diag_grade Δ _ _ c rel nc i]
    exact ⟨a.val,a.property,rfl⟩
  have mz := congrArg e zero
  rw [map_mul,map_pow,supp,map_zero] at mz
  have az := congrArg Subtype.val (reg ⟨_,ga⟩ mz)
  apply Subtype.ext
  exact e.injective (az.trans (map_zero e).symm)

omit [Fintype W] in
theorem chart_center_of_other_contact [Fintype V] (f : W→V) (t u : V→ℝ)
    (pt : ∀j,0<t j) (pu : ∀j,0<u j) (live : ∀j,j∈Set.range f ↔ DualPivot.Contact H u j)
    (center : ∀x : H,(∀j,x.val j≤0) → x=0) :
    Centered (rowChart θ f t) := by
  intro y hy nn
  rw [←chart_span f t] at hy
  obtain ⟨x,hx,rfl⟩ := hy
  have z : -(⟨x,hx⟩ : H)=0 := DualPivot.centered_by_contact pu center _ (fun j hj=>by
    obtain ⟨k,rfl⟩ := (live j).mpr hj
    change -x (f k)≤0
    exact neg_nonpos.mpr (le_of_not_gt (fun h=>(div_neg_of_neg_of_pos h (pt _)).not_ge (nn k))))
  have eq : x=0 := congrArg Subtype.val (neg_eq_zero.mp z)
  rw [eq,map_zero]

#print axioms chart_regular
#print axioms chart_positive_trace
#print axioms chart_center_of_other_contact
end KiwiLean.R420.Wall
