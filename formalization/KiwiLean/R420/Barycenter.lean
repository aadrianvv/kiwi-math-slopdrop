module

public import KiwiLean.R420.MakeChart
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Tactic.Positivity

/-! # Choosing the origin inside the polytope

A positive functional on all vertex rows gives a centered presentation.
Perturbing that functional supplies a neighborhood of origins. -/
public section
noncomputable section
namespace KiwiLean.R420.Origin
open P26a.Koszul Module Filter Topology
set_option autoImplicit false

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (p : Fin d → V → ℝ)
local notation "B" => Submodule.span ℝ (Set.range (prepend 1 p))

@[expose] def Positive (f : Dual ℝ (V → ℝ)) :=
  ∀ i, 0 < f (Pi.single i 1)

omit [Fintype V] [DecidableEq V] in
theorem angular_kernel {f : Dual ℝ (V → ℝ)} (unit : f 1 = 1) {a : Fin d → ℝ}
    (loc : ∀ i, f (p i) = a i) :
    Submodule.span ℝ (Set.range (translate p a)) ≤ LinearMap.ker f := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  rw [SetLike.mem_coe,LinearMap.mem_ker,translate,map_sub,map_smul,unit,loc,
    smul_eq_mul,mul_one,sub_self]

theorem center {f : Dual ℝ (V → ℝ)} (pos : Positive f) (unit : f 1 = 1)
    {a : Fin d → ℝ} (loc : ∀ i, f (p i) = a i) : Centered (translate p a) := by
  intro b hb nn
  have z := LinearMap.mem_ker.mp (angular_kernel p unit loc hb)
  have e : b = ∑ i, b i • Pi.single i (1:ℝ) := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  have sum : ∑ i, b i * f (Pi.single i 1) = 0 := by
    simpa only [map_sum,map_smul,smul_eq_mul] using (congrArg f e).symm.trans z
  funext j
  exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (nn i) (pos i).le)).mp sum j (Finset.mem_univ _))).resolve_right
      (pos j).ne'

omit [Fintype V] [DecidableEq V] in
theorem dual_coords (ind : LinearIndependent ℝ (prepend (1 : V → ℝ) p)) (i : Fin d) :
    ∃ f : Dual ℝ (V → ℝ), f 1 = 0 ∧ ∀ j, f (p j) = if i = j then 1 else 0 := by
  let b := Basis.span ind
  obtain ⟨f,h⟩ := (b.coord i.succ).exists_extend
  have e (j : Fin (d+1)) : f (prepend 1 p j) = if i.succ = j then 1 else 0 := by
    rw [← Basis.coe_span_apply ind]
    exact (DFunLike.congr_fun h (b j)).trans (by simp [Basis.coord_apply,Finsupp.single_apply,eq_comm])
  exact ⟨f,by simpa using e 0,fun j => by simpa using e j.succ⟩

theorem near_center (full : finrank ℝ B = d+1) {f : Dual ℝ (V → ℝ)}
    (pos : Positive f) (unit : f 1 = 1) :
    ∀ᶠ u in 𝓝 (fun i => f (p i)), Centered (translate p u) := by
  have ind : LinearIndependent ℝ (prepend (1 : V → ℝ) p) := by
    rw [linearIndependent_iff_card_eq_finrank_span,Set.finrank,full,Fintype.card_fin]
  choose g hz he using dual_coords p ind
  let a := fun i => f (p i)
  let F := fun u : Fin d → ℝ => f + ∑ i, (u i - a i) • g i
  have ev (j : V) : ∀ᶠ u in 𝓝 a, 0 < F u (Pi.single j 1) := by
    have hc : Continuous (fun u => F u (Pi.single j 1)) := by
      simp only [F,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
      fun_prop
    exact hc.continuousAt.eventually (lt_mem_nhds (by simpa [F] using pos j))
  filter_upwards [Filter.eventually_all.mpr ev] with u hu
  apply center p (f:=F u) hu
  · simp [F,LinearMap.sum_apply,hz,unit]
  intro j
  simp [F,LinearMap.sum_apply,he,a]

#print axioms near_center
end KiwiLean.R420.Origin
