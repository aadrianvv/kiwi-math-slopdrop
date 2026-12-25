import KiwiLean.R420.CircuitChamberComplex
import KiwiLean.R420.CircuitWallRescale

/-! No abstract choice of physical polytope, shell or positive trace is
needed at a genuinely simple support. The exact live inequalities furnish
the physical complex, a shell, unnormalized angular-row interpolation,
and an oriented trace simultaneously. -/
noncomputable section
namespace KiwiLean.R420.Wall
open P26a.FaceRing P26a.FaceRing.Canonical P26a.Koszul Module
set_option autoImplicit false
variable {V W : Type*} [Fintype W] {d : ℕ} {θ : Fin d→V→ℝ}

omit [Fintype W] in
theorem chart_interpolates_original (Δ : Complex W) (f : W→V) (u : V→ℝ)
    (hp : ∀j,u (f j)≠0) (ip : Interpolates Δ (rowChart θ f u)) : Interpolates Δ (rowOn θ f) := by
  intro S face y
  obtain ⟨c,read⟩ := ip S face (fun j=>y j/u (f j))
  refine ⟨c,fun j hj=>?_⟩
  have eq := read j hj
  change (∑i,θ i (f j)/u (f j)*c i)=y j/u (f j) at eq
  have same (i) : θ i (f j)/u (f j)*c i=(θ i (f j)*c i)/u (f j) := by ring
  simp_rw [same] at eq
  simp only [div_eq_mul_inv] at eq
  rw [←Finset.sum_mul] at eq
  exact mul_right_cancel₀ (inv_ne_zero (hp j)) eq

variable [Fintype V] [DecidableEq V] [DecidableEq W] [Nonempty W]
local notation "H" => (Submodule.span ℝ (Set.range θ))

theorem physical_data (R : DualPivot.RowFrame H d) (dim : finrank ℝ H=d)
    (f : W↪V) (u : V→ℝ) (live : ∀j,j∈Set.range f ↔ DualPivot.Contact H u j)
    (center : ∀x : H,(∀j,x.val j≤0) → x=0) (positive : ∀j,0<u j)
    (simple : ∀z : DualPivot.Nodes H u,(DualPivot.active u z.val).card=d) :
    let Δ := DualPivot.chamberComplex R f live center positive simple
    Nonempty (Shell Δ d) ∧ Interpolates Δ (rowOn θ f) ∧
     ∃ tr : Canonical.Ring Δ (rowOn θ f)→ₗ[ℝ] ℝ,PositiveTrace Δ (rowOn θ f) tr := by
  classical
  let Δ := DualPivot.chamberComplex R f live center positive simple
  let ψ := rowChart θ f u
  obtain ⟨b,z,full⟩ := DualPivot.chamber_chart R dim f live center positive simple
  have ip : Interpolates Δ ψ := Section.interpolate b z
  have rank := Section.dim full
  obtain ⟨P⟩ := Facet.samples ip rank
  obtain ⟨τ,pt⟩ := PositiveTrace.exists_trace b z full
  let c := fun j=>(u (f j))⁻¹
  have rel (i j) : rowOn θ f i j*c j=ψ i j := (div_eq_mul_inv _ _).symm
  have h (j) : 0<c j := inv_pos.mpr (positive _)
  exact ⟨P.shell b z rank,chart_interpolates_original Δ f u (fun j=>(positive _).ne') ip,
    _,diag_positive_trace Δ _ _ c rel (fun j=>(h j).ne') τ pt h⟩

#print axioms chart_interpolates_original
#print axioms physical_data
end KiwiLean.R420.Wall
