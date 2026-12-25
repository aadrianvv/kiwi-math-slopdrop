module

public import KiwiLean.R420.Barycenter
import Mathlib.Tactic.FieldSimp

/-! # A strictly interior origin on the separating hyperplane -/
public section
noncomputable section
namespace KiwiLean.R420.Origin
open P26a.Koszul Module
set_option autoImplicit false

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {d : ℕ}

theorem weight (v : V) (c : ℝ) (hc : 0 ≤ c) :
    ∃ f : Dual ℝ (V → ℝ), Positive f ∧ f 1 = 1 ∧ ∀ x, f x =
      (Fintype.card V + c)⁻¹ * ((∑ i, x i) + c * x v) := by
  let g : Dual ℝ (V → ℝ) := ∑ i, LinearMap.proj i
  have gp (x : V → ℝ) : g x = ∑ i, x i := by simp [g,LinearMap.sum_apply]
  have hp : 0 < (Fintype.card V : ℝ) + c := by positivity
  let f : Dual ℝ (V → ℝ) := (Fintype.card V + c)⁻¹ • (g + c • LinearMap.proj v)
  have e (x : V → ℝ) : f x = (Fintype.card V + c)⁻¹ * ((∑ i, x i) + c * x v) := by
    simp [f,gp,mul_add]
  refine ⟨f,fun i => ?_,?_,e⟩
  · rw [e]
    apply mul_pos (inv_pos.mpr hp)
    by_cases e : v = i
    · simpa [e,Pi.single_apply] using (show (0:ℝ) < 1+c by positivity)
    simp [Pi.single_apply,e]
  rw [e]
  simpa using inv_mul_cancel₀ hp.ne'

theorem balance_point {h : V → ℝ} (pos : ∃ v, 0 < h v) (neg : ∃ v, h v < 0) :
    ∃ f : Dual ℝ (V → ℝ), Positive f ∧ f 1 = 1 ∧ f h = 0 := by
  let s := ∑ i, h i
  obtain ⟨v,hv,ok⟩ : ∃ v, h v ≠ 0 ∧ 0 ≤ -s / h v := by
    rcases le_total s 0 with hs|hs
    · obtain ⟨v,hv⟩ := pos
      exact ⟨v,hv.ne',div_nonneg (neg_nonneg.mpr hs) hv.le⟩
    obtain ⟨v,hv⟩ := neg
    exact ⟨v,hv.ne,div_nonneg_of_nonpos (neg_nonpos.mpr hs) hv.le⟩
  obtain ⟨f,p,e,b⟩ := weight v _ ok
  exact ⟨f,p,e,by rw [b,div_mul_cancel₀ _ hv,show ∑ i, h i = s from rfl,add_neg_cancel,mul_zero]⟩

omit [Fintype V] [DecidableEq V] [Nonempty V] in
theorem angular_of_zero (p : Fin d → V → ℝ) {h : V → ℝ}
    (mem : h ∈ Submodule.span ℝ (Set.range (prepend 1 p))) {f : Dual ℝ (V → ℝ)}
    (unit : f 1 = 1) (zero : f h = 0) :
    h ∈ Submodule.span ℝ (Set.range (translate p (fun i => f (p i)))) := by
  rw [← translate_span p (fun i => f (p i))] at mem
  obtain ⟨c,b,hb,e⟩ := Section.split mem
  have z := LinearMap.mem_ker.mp (angular_kernel p unit (fun _ => rfl) hb)
  rw [e,map_add,map_smul,z,unit,smul_eq_mul,mul_one,add_zero] at zero
  rwa [e,zero,zero_smul,zero_add]

#print axioms balance_point
end KiwiLean.R420.Origin
