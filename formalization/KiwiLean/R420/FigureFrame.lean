module

public import KiwiLean.R420.FigureFace

/-! # The angular parameter system on a vertex figure -/
public section
noncomputable section
namespace KiwiLean.R420.Figure
open P26a.FaceRing P26a.Koszul Module
set_option autoImplicit false

variable {V : Type*} [DecidableEq V] {d : ℕ} {θ : Fin d → V → ℝ} {v : V}
    {Δ : Complex V} {x : V → ℝ}
    (pk : Peak v x)
    (G : PolyGraph (Submodule.span ℝ (Set.range (prepend 1 θ))) (adjacent Δ))
    (hx : x ∈ Submodule.span ℝ (Set.range θ))
local notation "B" => Submodule.span ℝ (Set.range (prepend 1 θ))
local notation "H" => Submodule.span ℝ (Set.range θ)
local notation "π" => restrict Δ v x

variable [Fintype V] {e : ℕ}
include pk G

theorem dimension {M : Submodule ℝ (V → ℝ)} (le : M ≤ B) (mem : x ∈ M) (ang : x ∈ H) :
    finrank ℝ (M.map π) + 1 = finrank ℝ M := by
  let f := (π).comp M.subtype
  let a : M := ⟨x,mem⟩
  have ne : a ≠ 0 := by
    intro h
    exact one_ne_zero (α:=ℝ) (pk.apex.symm.trans (congrArg (fun y : M => y.val v) h))
  have ker : f.ker = ℝ ∙ a := by
    apply le_antisymm
    · intro b hb
      have h := proportional pk G ang (le b.property) (LinearMap.mem_ker.mp hb)
      exact Submodule.mem_span_singleton.mpr ⟨_,Subtype.ext h.symm⟩
    rw [Submodule.span_singleton_le_iff_mem]
    exact LinearMap.mem_ker.mpr (self pk Δ)
  have rank := f.finrank_range_add_finrank_ker
  rw [ker,finrank_span_singleton ne] at rank
  have range : LinearMap.range f = M.map π := by
    rw [show f = (π).comp M.subtype from rfl,LinearMap.range_comp,Submodule.range_subtype]
  rwa [range] at rank

include hx in
theorem frame (bd : Boundary Δ B) (z : Centered θ) (full : finrank ℝ B = d+1)
    (dim : e+1 = d) : ∃ φ : Fin e → Δ.Neighbors v → ℝ,
      (H).map π = Submodule.span ℝ (Set.range φ) ∧
      Boundary (Δ.link v) (Submodule.span ℝ (Set.range (prepend 1 φ))) ∧
      Centered φ ∧ finrank ℝ (Submodule.span ℝ (Set.range (prepend 1 φ))) = e+1 := by
  let M := (H).map π
  have size : finrank ℝ M = e := by
    have r := dimension pk G (Section.angular_le θ) hx hx
    rw [Section.dim full] at r
    exact Nat.add_right_cancel (r.trans dim.symm)
  let t := finBasisOfFinrankEq ℝ M size
  let φ : Fin e → Δ.Neighbors v → ℝ := fun i => (t i).val
  have m : (H).map π = Submodule.span ℝ (Set.range φ) := by
    have eq := congrArg (Submodule.map M.subtype) t.span_eq
    rw [Submodule.map_span,← Set.range_comp,Submodule.map_subtype_top] at eq
    exact eq.symm
  have aff : (B).map π = Submodule.span ℝ (Set.range (prepend 1 φ)) := by
    rw [Section.affineRows θ,Section.affineRows φ,Submodule.map_sup,m,Submodule.map_span,
      Set.image_singleton,one pk]
  have r := dimension pk G le_rfl (Section.angular_le θ hx) hx
  have fac := boundary pk G hx bd
  rw [aff] at r fac
  rw [full] at r
  exact ⟨φ,m,fac,centered pk G hx z m,(Nat.add_right_cancel r).trans dim.symm⟩

#print axioms frame
end KiwiLean.R420.Figure
