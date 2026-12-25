import KiwiLean.R420.CircuitPhysicalCharts
import KiwiLean.R420.CircuitPrimitiveIndices
import KiwiLean.R420.BaseSimplexEndpoint
import KiwiLean.R420.NongenericHR
import KiwiLean.R420.FigureInduction

/-! The concrete start (an actual physical simplex) and end (the actual
all-ones support of the given centered simplicial realization) of the
generic chamber campaign. All active coordinate types are preserved. -/
noncomputable section
namespace KiwiLean.R420.Wall
open P26a.FaceRing P26a.FaceRing.Canonical P26a.Koszul Module Origin Signature
set_option autoImplicit false
universe w
variable {V : Type w} [Fintype V] [DecidableEq V] [Nonempty V] {d e : ℕ} {θ : Fin d→V→ℝ}
local notation "H" => (Submodule.span ℝ (Set.range θ))

omit [Fintype V] [DecidableEq V] [Nonempty V] in
theorem negative_row_center (z : Centered θ) (a : H) (h : ∀j,a.val j≤0) : a=0 := by
  apply Subtype.ext
  exact neg_eq_zero.mp (z (-a.val) ((H).neg_mem a.property) (fun j=>neg_nonneg.mpr (h j)))

omit [DecidableEq V] in
theorem ones_simple {Δ : Complex V} (_R : DualPivot.RowFrame H d) (dim : finrank ℝ H=d)
    (p : Boundary Δ (Submodule.span ℝ (Set.range (prepend 1 θ))))
    (z : Centered θ) (ip : Interpolates Δ θ)
    (a : DualPivot.Nodes H (1:V→ℝ)) : (DualPivot.active 1 a.val).card=d := by
  have face : Δ.face (DualPivot.active 1 a.val) := by
    apply (p _).mpr
    change DualPivot.PresentedFace _ _
    rw [Section.affineRows]
    exact (DualPivot.affine_tight_iff (t:=(1:V→ℝ)) (fun _=>one_pos)
      (negative_row_center z) _).mpr ⟨a.val,a.property.1,rfl⟩
  exact le_antisymm (Facet.bound ip dim face) (DualPivot.enough_tight a dim)

theorem ones_actual_chart {Δ : Complex V} (R : DualPivot.RowFrame H d) (dim : finrank ℝ H=d)
    (p : Boundary Δ (Submodule.span ℝ (Set.range (prepend 1 θ))))
    (z : Centered θ) (ip : Interpolates Δ θ) :
    ActualChart R (1:V→ℝ) (Function.Embedding.refl V) Δ := by
  classical
  have simple := ones_simple (Δ:=Δ) R dim p z ip
  refine ⟨fun v=>?_ ,fun S=>?_⟩
  · have h : DualPivot.Contact H (1:V→ℝ) v := by
      have ex := (p _).mp (Δ.vertex v)
      change DualPivot.PresentedFace _ _ at ex
      rw [Section.affineRows] at ex
      obtain ⟨a,ok,e⟩ := (DualPivot.affine_tight_iff (t:=(1:V→ℝ)) (fun _=>one_pos)
        (negative_row_center z) {v}).mp ex
      exact ⟨a,ok,DualPivot.mem_active.mp (e.symm ▸ Finset.mem_singleton_self v)⟩
    exact ⟨fun _=>h,fun _=>⟨v,rfl⟩⟩
  · have eq : sideFace (Function.Embedding.refl V) Δ S ↔ Δ.face S := by
      have a : Anchored.activePart (Function.Embedding.refl V) S=S := by
        ext v
        simp [Anchored.activePart]
      simp [sideFace,a]
    rw [eq,DualPivot.basisFace_iff_presented R 1 (fun _=>one_pos) (negative_row_center z) simple,
      ← Section.affineRows]
    exact p S

theorem hr_of_good_ones {Δ : Complex V} (R : DualPivot.RowFrame H d) (dim : finrank ℝ H=d)
    (p : Boundary Δ (Submodule.span ℝ (Set.range (prepend 1 θ))))
    (z : Centered θ) (full : finrank ℝ (Submodule.span ℝ (Set.range (prepend 1 θ)))=d+1)
    (edge : e+1=d) (lower : HRIn.{w} e) (good : GoodAt R (1:V→ℝ)) : HodgeRiemann Δ θ := by
  classical
  have ip := Section.interpolate p z
  have chart := ones_actual_chart R dim p z ip
  have hard : HardLefschetz Δ θ := by
    by_cases h : d≤2
    · exact hard_small p z full h
    · exact Figure.hard p z full (by omega) edge lower
  intro tr pt
  apply (signed_predictions_iff Δ θ 1 tr ip pt.1 (PositiveTrace.volume p z full pt) hard).mp
  intro i r size
  exact good V (Function.Embedding.refl V) Δ chart tr pt i r size

#print axioms hr_of_good_ones
end KiwiLean.R420.Wall
