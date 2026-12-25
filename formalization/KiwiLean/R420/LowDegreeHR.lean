import KiwiLean.R420.LocalToGlobal

/-! Degree zero primitive positivity and the low-dimensional start of
the Hodge–Riemann induction. Hard Lefschetz in dimensions at most two
needs no lower-dimensional figure theorem. -/
noncomputable section
namespace KiwiLean.R420.Wall
open P26a.FaceRing P26a.FaceRing.Canonical P26a.Koszul Module Origin
set_option autoImplicit false
universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {d : ℕ}
    {Δ : Complex V} {θ : Fin d → V → ℝ}
    (p : Boundary Δ (Submodule.span ℝ (Set.range (prepend 1 θ))))
    (z : Centered θ) (full : finrank ℝ (Submodule.span ℝ (Set.range (prepend 1 θ)))=d+1)
local notation "U" => linear Δ θ
local notation "l" => descend Δ θ 1
local notation "A" => Canonical.Ring Δ θ
include p z full

theorem primitive_zero : PrimitiveSign Δ θ 0 d := by
  intro t ht a ha _ nz
  rw [pow_zero U,Submodule.one_eq_span,Submodule.mem_span_singleton] at ha
  obtain ⟨c,rfl⟩ := ha
  have cn : c≠0 := by
    intro h
    apply nz
    rw [h,zero_smul]
  have volume := PositiveTrace.volume p z full ht
  change 0<(-1:ℝ)^0 * t (l^d * (c • (1:A)) * (c • (1:A)))
  rw [pow_zero,one_mul,mul_smul_comm,mul_one,mul_smul_comm,smul_smul,mul_one,map_smul,smul_eq_mul]
  exact mul_pos (mul_self_pos.mpr cn) volume

theorem hard_small (small : d≤2) : HardLefschetz Δ θ := by
  obtain ⟨tr,h⟩ := PositiveTrace.exists_trace p z full
  intro i r size
  by_cases zero : i=0
  · subst i
    have rr : r=d := by omega
    subst r
    rintro ⟨a,ha⟩ e
    change l^d*a=0 at e
    apply Subtype.ext
    change a=0
    by_contra nz
    have t := primitive_zero p z full tr h a ha (by rw [pow_succ',mul_assoc,e,mul_zero]) nz
    rw [e,zero_mul,map_zero,mul_zero] at t
    exact (lt_irrefl _ t)
  have rr : r=0 := by omega
  subst r
  rintro ⟨a,ha⟩ e
  apply Subtype.ext
  change a=0
  change l^0*a=0 at e
  simpa only [pow_zero,one_mul] using e

theorem hr_small (small : d≤1) : HodgeRiemann Δ θ := by
  intro tr ht i r e
  have eq : i=0 := by omega
  subst i
  have rr : r=d := by omega
  subst r
  exact primitive_zero p z full tr ht

#print axioms hr_small
end KiwiLean.R420.Wall
