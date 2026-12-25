module

public import KiwiLean.R420.CircuitExteriorConnected
import Mathlib.Tactic.Linarith

/-! # A support ridge belongs to exactly its two endpoint vertices

The feasible rows satisfying the common d-1 tight inequalities lie on a
line. The two remaining endpoint inequalities cut it to an interval;
no strictly interior point can be a vertex determined by its tight set.
In particular the union of two subdivisions that preserve these endpoint
facets cannot acquire a new facet along their shared ridge. -/
public section
noncomputable section
namespace KiwiLean.R420.DualPivot
set_option autoImplicit false
variable {V : Type*} [DecidableEq V] [Fintype V] {H : Submodule ℝ (V→ℝ)}
    {t : V→ℝ} {r : Finset V} {i j : V}
local notation "N" => Nodes H t

theorem ridge_endpoints (x y z : N) (ir : i∉r) (jr : j∉r) (ij : i≠j)
    (fx : active t x.val=insert i r) (fy : active t y.val=insert j r)
    (rz : r⊆active t z.val) : z=x ∨ z=y := by
  classical
  have xi : x.val.val i=t i := mem_active.mp (fx ▸ Finset.mem_insert_self _ _)
  have yj : y.val.val j=t j := mem_active.mp (fy ▸ Finset.mem_insert_self _ _)
  have yi : y.val.val i < t i := lt_of_le_of_ne (y.property.1 _) (fun eq => by
    have := fy ▸ mem_active.mpr eq
    exact (Finset.mem_insert.mp this).elim ij ir)
  have xj : x.val.val j < t j := lt_of_le_of_ne (x.property.1 _) (fun eq => by
    have := fx ▸ mem_active.mpr eq
    exact (Finset.mem_insert.mp this).elim ij.symm jr)
  let u := (t i-z.val.val i)/(t i-y.val.val i)
  have u0 : 0≤u := div_nonneg (sub_nonneg.mpr (z.property.1 _)) (sub_nonneg.mpr yi.le)
  have item : u*(t i-y.val.val i)=t i-z.val.val i := div_mul_cancel₀ _ (sub_pos.mpr yi).ne'
  have line : z.val=x.val+u • (y.val-x.val) := by
    apply x.property.2
    intro k kF
    change z.val.val k=x.val.val k+u*(y.val.val k-x.val.val k)
    rcases Finset.mem_insert.mp (fx ▸ kF) with same|kR
    · subst k
      rw [xi]
      nlinarith [item]
    have xk : x.val.val k=t k := mem_active.mp (fx ▸ Finset.mem_insert_of_mem kR)
    have yk : y.val.val k=t k := mem_active.mp (fy ▸ Finset.mem_insert_of_mem kR)
    rw [xk,yk,sub_self,mul_zero,add_zero]
    exact mem_active.mp (rz kR)
  have at_coord (k : V) : z.val.val k=x.val.val k+u*(y.val.val k-x.val.val k) :=
    congrArg (fun h : H => h.val k) line
  have u1 : u ≤ 1 := by
    have l := z.property.1 j
    rw [at_coord j,yj] at l
    exact (mul_le_mul_iff_left₀ (sub_pos.mpr xj)).mp (by linarith : u*(t j-x.val.val j)≤1*(t j-x.val.val j))
  by_cases zero : u=0
  · exact .inl (Subtype.ext (by simpa only [zero,zero_smul,add_zero] using line))
  by_cases one : u=1
  · exact .inr (Subtype.ext (by simpa only [one,one_smul,add_sub_cancel] using line))
  have interior (k : V) (hk : k∈active t z.val) : x.val.val k=y.val.val k := by
    have ze : z.val.val k=t k := mem_active.mp hk
    have mix : (1-u)*(t k-x.val.val k)+u*(t k-y.val.val k)=0 := by
      nlinarith [at_coord k]
    have halves := (add_eq_zero_iff_of_nonneg
      (mul_nonneg (sub_nonneg.mpr u1) (sub_nonneg.mpr (x.property.1 _)))
      (mul_nonneg u0 (sub_nonneg.mpr (y.property.1 _)))).mp mix
    exact (sub_eq_zero.mp ((mul_eq_zero.mp halves.1).resolve_left (sub_ne_zero.mpr (Ne.symm one)))).symm.trans
      (sub_eq_zero.mp ((mul_eq_zero.mp halves.2).resolve_left zero))
  have eq := z.property.2 x.val y.val interior
  have bad := congrArg (fun h : H => h.val i) eq
  exact False.elim (yi.ne (bad.symm.trans xi))

theorem ridge_extensions {live : Finset V→Prop} (x y : N)
    (ir : i∉r) (jr : j∉r) (ij : i≠j)
    (fx : active t x.val=insert i r) (fy : active t y.val=insert j r)
    (lift : ∀ k∉r, live (insert k r) → ∃ z : N, insert k r ⊆active t z.val)
    (activeY : live (insert j r)) : Anchored.RidgeNeighbor live (insert i r) (insert j r) := by
  refine ⟨r,i,j,jr,rfl,rfl,activeY,?_⟩
  intro k kr lk
  obtain ⟨z,sub⟩ := lift k kr lk
  have xy := ridge_endpoints x y z ir jr ij fx fy ((Finset.subset_insert _ _).trans sub)
  have kt := sub (Finset.mem_insert_self k r)
  rcases xy with rfl|rfl
  · exact .inl ((Finset.mem_insert.mp (fx ▸ kt)).resolve_right kr)
  exact .inr ((Finset.mem_insert.mp (fy ▸ kt)).resolve_right kr)

#print axioms ridge_endpoints
#print axioms ridge_extensions
end KiwiLean.R420.DualPivot
