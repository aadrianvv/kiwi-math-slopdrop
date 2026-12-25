module

public import KiwiLean.R420.Representatives

/-! # Evaluating the same quadratic representative at any origin -/
public section
noncomputable section
namespace KiwiLean.R420.Origin
open Module
set_option autoImplicit false

variable {ι V D : Type*} [Fintype ι] [AddCommGroup D] [Module ℝ D]
    {L : Submodule ℝ (V → ℝ)}
    (B : (V → ℝ) →ₗ[ℝ] (V → ℝ) →ₗ[ℝ] D) (p : ι → V → ℝ) (o : ι → ℝ)

@[expose] def expand (L : Submodule ℝ (V → ℝ)) :
    (L × (ι → L)) →ₗ[ℝ] (ℝ × (ι → ℝ)) →ₗ[ℝ] L :=
  LinearMap.mk₂ ℝ (fun c b => b.1 • c.1 + ∑ i, (b.2 i - b.1 * o i) • c.2 i)
    (by intros; simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,smul_add,
        Finset.sum_add_distrib]; abel)
    (by intros; simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_add,
        Finset.smul_sum]; congr 1
        · rw [smul_comm]
        exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _)
    (by intros; simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,add_mul,add_sub_add_comm,
        add_smul,Finset.sum_add_distrib]; abel)
    (by intros; simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,smul_add,
        Finset.smul_sum,mul_assoc,← mul_sub,mul_smul])

theorem expand_one (c : L × (ι → L)) (u : ι → ℝ) :
    expand o L c (1,u) = c.1 + ∑ i, (u i - o i) • c.2 i := by
  simp [expand]

theorem present_at (c : L × (ι → L)) (u : ι → ℝ) :
    present B p o L c = B 1 (expand o L c (1,u)).val +
      angular B p 1 u (fun i => (c.2 i).val) := by
  have h := shift B p 1 o (u-o) (fun i => (c.2 i).val) 1
  rw [one_smul,one_smul,add_sub_cancel] at h
  rw [expand_one,h]
  simp only [present,LinearMap.coe_mk,AddHom.coe_mk,Submodule.coe_add,
    Submodule.coe_sum,Submodule.coe_smul_of_tower,map_add,Pi.sub_apply]
  abel

theorem on_edge (c : L × (ι → L)) (v w : V) (f : Dual ℝ D)
    (ev : ∀ a b, f (B a b) = a v * b w + b v * a w) :
    f (present B p o L c) = (expand o L c (1,fun i => p i v)).val w +
      (expand o L c (1,fun i => p i w)).val v := by
  rw [expand_one,expand_one]
  simp only [present,LinearMap.coe_mk,AddHom.coe_mk,angular,map_add,map_sum,ev,
    Pi.one_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_one,one_mul,
    Submodule.coe_add,Submodule.coe_sum,Submodule.coe_smul_of_tower,Pi.add_apply,
    Finset.sum_apply,Finset.sum_add_distrib]
  simp_rw [mul_comm ((c.2 _).val v)]
  abel

#print axioms present_at
#print axioms on_edge
end KiwiLean.R420.Origin
