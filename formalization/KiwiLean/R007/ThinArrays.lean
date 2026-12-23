import KiwiLean.R007.ColumnParts
import KiwiLean.R007.Histogram
/-! A right wing is encoded by its actual column-height counts, and its
transpose by row-length counts. The bijection preserves total cells. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007
open YoungDiagram
def thinArray {d:ℕ} (v:Thin d):Fin d→ℕ:=histogram d (columnParts v.val)
def arrayShape {d:ℕ} (a:Fin d→ℕ):Thin d :=
  let p:=bag a
  let pos:∀{k},k∈p→0<k:=fun h=>(bag_bounds a h).1
  let μ:=shapeOfHeights p pos
  ⟨μ,(columnParts_le_iff μ d).1 (by
    intro k hk
    have H:k∈p:=by simpa only [μ,heights_shape] using hk
    exact (bag_bounds a H).2)⟩
@[simp] theorem arrayShape_parts {d:ℕ}(a:Fin d→ℕ):columnParts (arrayShape a).val=bag a:=by
  exact heights_shape (bag a) (fun h => (bag_bounds a h).1)
@[simp] theorem thinArray_of_shape {d:ℕ}(a:Fin d→ℕ):thinArray (arrayShape a)=a := by
  simp [thinArray]
@[simp] theorem arrayShape_of_thin {d:ℕ}(v:Thin d):arrayShape (thinArray v)=v := by
  apply Subtype.ext
  apply columnParts_injective
  rw [arrayShape_parts]
  apply bag_histogram
  intro k hk
  exact ⟨columnParts_pos v.val hk,(columnParts_le_iff v.val d).2 v.property k hk⟩
def thinArrayEquiv (d:ℕ):Thin d ≃ (Fin d→ℕ) where
  toFun := thinArray
  invFun := arrayShape
  left_inv := arrayShape_of_thin
  right_inv := thinArray_of_shape
@[simp] theorem arrayShape_card {d:ℕ} (a:Fin d→ℕ):(arrayShape a).val.card=arrayMass a:=by
  rw [←columnParts_sum (arrayShape a).val,arrayShape_parts,bag_sum]
@[simp] theorem arrayMass_thin {d:ℕ} (v:Thin d):arrayMass (thinArray v)=v.val.card:=by
  rw [←arrayShape_card,arrayShape_of_thin]
#print axioms thinArrayEquiv
#print axioms arrayShape_card
end KiwiLean.R007
