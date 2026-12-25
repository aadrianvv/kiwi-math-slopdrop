import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Linarith

/-! A straight segment meets each nonconstant linear wall at its single
explicit root. Therefore away from the finite root set, its wall sign
is constant. -/
noncomputable section
namespace KiwiLean.R420.Wall
set_option autoImplicit false
variable {I : Type*} [Fintype I] (a b : I→ℝ)

def affineRoots : Finset ℝ :=
  (Finset.univ.filter (fun i => b i≠0)).image (fun i=>-a i / b i)

theorem mem_affineRoots {t : ℝ} (ha : ∀ i,a i≠0) :
    t∈affineRoots a b ↔ ∃ i,a i+t*b i=0 := by
  classical
  constructor
  · intro ht
    obtain ⟨i,hi,e⟩ := Finset.mem_image.mp ht
    have bn := (Finset.mem_filter.mp hi).2
    refine ⟨i,?_⟩
    rw [← e,div_mul_cancel₀ _ bn]
    simp
  · rintro ⟨i,h⟩
    have bn : b i≠0 := by
      intro z
      rw [z,mul_zero,add_zero] at h
      exact ha i h
    apply Finset.mem_image.mpr
    refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,bn⟩,?_⟩
    exact (div_eq_iff bn).mpr (by linarith)

theorem wall_sign_on_rootless (ha : ∀ i,a i≠0) {x y : ℝ} (le : x≤y)
    (no : ∀ t, x≤t → t≤y → t∉affineRoots a b) (i : I) :
    (0<a i+x*b i ↔ 0<a i+y*b i) := by
  have xn : a i+x*b i≠0 := fun h => no x le_rfl le ((mem_affineRoots a b ha).mpr ⟨i,h⟩)
  have yn : a i+y*b i≠0 := fun h => no y le le_rfl ((mem_affineRoots a b ha).mpr ⟨i,h⟩)
  have cross (u v : ℝ) (uv : u≤v) (up : 0<a i+u*b i) (vn : a i+v*b i<0)
      (nu : x≤u) (nv : v≤y) : False := by
    have bn : b i<0 := by
      by_contra! h
      have e := mul_le_mul_of_nonneg_right uv h
      linarith
    let r := -a i/b i
    have rr : a i+r*b i=0 := by
      unfold r
      rw [div_mul_cancel₀ _ bn.ne]
      simp
    have ur : u<r := by
      by_contra! z
      have e := mul_le_mul_of_nonpos_right z bn.le
      linarith
    have rv : r<v := by
      by_contra! z
      have e := mul_le_mul_of_nonpos_right z bn.le
      linarith
    exact no r (nu.trans ur.le) (rv.le.trans nv) ((mem_affineRoots a b ha).mpr ⟨i,rr⟩)
  constructor
  · intro xp
    by_contra! yp
    exact cross x y le xp (lt_of_le_of_ne yp yn) le_rfl le_rfl
  · intro yp
    by_contra! xp
    have bn : 0<b i := by
      by_contra! h
      have e := mul_le_mul_of_nonpos_right le h
      linarith
    let r := -a i/b i
    have rr : a i+r*b i=0 := by
      unfold r
      rw [div_mul_cancel₀ _ bn.ne']
      simp
    have xr : x<r := by
      by_contra! z
      have e := mul_le_mul_of_nonneg_right z bn.le
      linarith [lt_of_le_of_ne xp xn]
    have ry : r<y := by
      by_contra! z
      have e := mul_le_mul_of_nonneg_right z bn.le
      linarith
    exact no r xr.le ry.le ((mem_affineRoots a b ha).mpr ⟨i,rr⟩)

#print axioms wall_sign_on_rootless
end KiwiLean.R420.Wall
