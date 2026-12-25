module

public import KiwiLean.R420.CircuitTangentRows
public import KiwiLean.R420.CircuitContactChart
public import KiwiLean.R420.VertexFigure
import Mathlib.Tactic.FieldSimp

/-! # The real angular map on a wall vertex figure

After rescaling positive parent supports to one, restriction down the
actual normalized peak has exactly the range of the translated tangent
frame. This identifies the geometric link chart with the coordinate
map used by the face-ring multiplication and annihilator proofs. -/
public section
noncomputable section
namespace KiwiLean.R420.DualPivot
open Module P26a.FaceRing
set_option autoImplicit false
variable {V : Type*} [DecidableEq V] {v : V} {H : Submodule ℝ (V→ℝ)}
    {t : V→ℝ} {d : ℕ}

@[expose] def neighborAway (Δ : Complex V) (v : V) : Δ.Neighbors v ↪ Away v where
  toFun j := ⟨j.val,j.property.1.symm⟩
  inj' _ _ e := Subtype.ext (congrArg (fun z : Away v=>z.val) e)

@[expose] def divideRows (t : V→ℝ) : (V→ℝ)→ₗ[ℝ] (V→ℝ) where
  toFun y j := y j/t j
  map_add' a b := by funext j; exact add_div _ _ _
  map_smul' c a := by funext j; change c*a j/t j=c*(a j/t j); ring

omit [DecidableEq V] in
theorem divided_span (θ : Fin d→V→ℝ) :
    (Submodule.span ℝ (Set.range θ)).map (divideRows t) =
       Submodule.span ℝ (Set.range (fun i j => θ i j/t j)) := by
  rw [Submodule.map_span,← Set.range_comp]
  rfl

theorem figure_tangent_range (Δ : Complex V) (o : H) (apex : o.val v=t v)
    (positive : ∀j,0<t j) (strict : ∀j,j≠v → o.val j<t j) :
    (H.map (divideRows t)).map (Figure.restrict Δ v (fun j => o.val j/t j)) =
      LinearMap.range (contactMap (LinearMap.range (tangentMap H v))
        (neighborAway Δ v) (tangentSlack t o v)) := by
  let T := (evalH H v).ker
  let K := LinearMap.range (tangentMap H v)
  let A := contactMap K (neighborAway Δ v) (tangentSlack t o v)
  let π := Figure.restrict Δ v (fun j => o.val j/t j)
  have read (y : H) (j : Δ.Neighbors v) :
      π (divideRows t y.val) j =
         (y.val j.val - (y.val v/t v)*o.val j.val)/(t j.val-o.val j.val) := by
    change (y.val j.val/t j.val - (y.val v/t v)*(o.val j.val/t j.val))/(1-o.val j.val/t j.val)=_
    have s := strict j.val j.property.1.symm
    have q : 1-o.val j.val/t j.val ≠ 0 := (sub_pos.mpr ((div_lt_one (positive _)).mpr s)).ne'
    field_simp [(positive j.val).ne',(positive v).ne',q,(sub_pos.mpr s).ne']
  apply le_antisymm
  · rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
    let h : H := ⟨y,hy⟩
    let k : T := ⟨h-(h.val v/t v) • o,LinearMap.mem_ker.mpr (by
      change h.val v-(h.val v/t v)*o.val v=0
      rw [apex,div_mul_cancel₀ _ (positive v).ne',sub_self])⟩
    refine ⟨⟨tangentMap H v k,k,rfl⟩,?_⟩
    funext j
    exact (read h j).symm
  rintro _ ⟨⟨_,⟨y,rfl⟩⟩,rfl⟩
  refine ⟨divideRows t y.val.val,⟨y.val.val,y.val.property,rfl⟩,?_⟩
  funext j
  have zero : y.val.val v=0 := LinearMap.mem_ker.mp y.property
  change π (divideRows t y.val.val) j=y.val.val j.val/(t j.val-o.val j.val)
  rw [read,zero,zero_div,zero_mul,sub_zero]

#print axioms divided_span
#print axioms figure_tangent_range
end KiwiLean.R420.DualPivot
