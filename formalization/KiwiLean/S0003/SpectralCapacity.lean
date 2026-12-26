import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
/-! Variational capacity versus the bottom of the killed Dirichlet form
(§1, (2)). The infima need not be attained, and no regularity of the hole
is assumed. The ambient constant is normalized to have L² norm one. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set
open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def killedCosts (D : Submodule ℝ H) (E : H → ℝ) : Set ℝ :=
  {z | ∃ f ∈ D, f ≠ 0 ∧ E f / ‖f‖^2 = z}

def meanOneCosts (u : H) (D : Submodule ℝ H) (E : H → ℝ) : Set ℝ :=
  {z | ∃ f ∈ D, (inner ℝ u (f)) = 1 ∧ E f = z}

/-- Infimum of the energy of the normalized, mean-zero obstacle, with the
constraint written as u−v belonging to the killed domain. -/
def obstacleCosts (u : H) (D : Submodule ℝ H) (E : H → ℝ) : Set ℝ :=
  {z | ∃ v, u-v ∈ D ∧ (inner ℝ u (v)) = 0 ∧ E v = z}

theorem obstacle_eq_mean_costs (u : H) (D : Submodule ℝ H) (E : H → ℝ) (un : ‖u‖=1)
    (trans : ∀f,E (u-f)=E f) : obstacleCosts u D E = meanOneCosts u D E := by
  have uu : (inner ℝ u (u)) = 1 := by rw [real_inner_self_eq_norm_sq,un,one_pow]
  ext z;constructor
  · rintro ⟨v,hv,m,rfl⟩
    exact ⟨u-v,hv,by rw [inner_sub_right,uu,m,sub_zero],trans v⟩
  · rintro ⟨f,hf,m,rfl⟩
    exact ⟨u-f,by simpa only [sub_sub_cancel] using hf,
      by rw [inner_sub_right,uu,m,sub_self],trans f⟩

/-- Sharp reciprocal-capacity sandwich for the actual variational
infima (not an eigenvalue inequality postulated as an input). With the
ordinary, unnormalized constant 1 the capacity below is C_M(K)/V. -/
theorem killed_rayleigh_capacity (u : H) (un : ‖u‖=1) (D : Submodule ℝ H)
    (E : H → ℝ) (en : ∀ f,0≤E f) (hom : ∀ (c:ℝ) f,E (c • f)=c^2 * E f)
    (trans : ∀ f,E (u-f)=E f) {g:ℝ} (gp : 0<g)
    (gap : ∀ f,g*(‖f‖^2-(inner ℝ u (f))^2)≤E f) (available : ∃ f ∈ D,(inner ℝ u (f))=1) :
    let C := sInf (obstacleCosts u D E)
    let L := sInf (killedCosts D E)
    g*C/(g+C) ≤ L ∧ L ≤ C := by
  rw [obstacle_eq_mean_costs u D E un trans]
  intro C L
  have bd : BddBelow (meanOneCosts u D E) := ⟨0,fun _ ⟨f,_,_,e⟩ => e ▸ en f⟩
  have bdL : BddBelow (killedCosts D E) := ⟨0,by rintro _ ⟨f,_,_,rfl⟩;exact div_nonneg (en _) (sq_nonneg _)⟩
  obtain ⟨a,da,ma⟩ := available
  have can : (meanOneCosts u D E).Nonempty := ⟨E a,a,da,ma,rfl⟩
  have anz : a≠0 := by intro h;rw [h,inner_zero_right] at ma;exact zero_ne_one ma
  have hasL : (killedCosts D E).Nonempty := ⟨_,a,da,anz,rfl⟩
  have cp : 0≤C := le_csInf can (fun _ ⟨f,_,_,e⟩ => e ▸ en f)
  constructor
  · refine le_csInf hasL ?_
    rintro z ⟨f,hf,fn,rfl⟩
    let t := (inner ℝ u (f))
    have ecap : C*t^2≤E f := by
      by_cases tz : t=0
      · simpa only [tz,zero_pow (by decide : 2≠0),mul_zero] using en f
      · have fe : t⁻¹ • f ∈ D := D.smul_mem _ hf
        have me : (inner ℝ u (t⁻¹ • f))=1 := by rw [real_inner_smul_right];exact inv_mul_cancel₀ tz
        have low : C≤E (t⁻¹ • f) := csInf_le bd ⟨_,fe,me,rfl⟩
        rw [hom,inv_pow,←div_eq_inv_mul] at low
        exact (le_div_iff₀ (sq_pos_of_ne_zero tz)).mp low
    have gf : g*(‖f‖^2-t^2)≤E f := gap f
    have H₁ := mul_le_mul_of_nonneg_right ecap gp.le
    have H₂ := mul_le_mul_of_nonneg_right gf cp
    apply (div_le_div_iff₀ (add_pos_of_pos_of_nonneg gp cp) (sq_pos_of_pos (norm_pos_iff.mpr fn))).mpr
    nlinarith only [H₁,H₂]
  · refine le_csInf can ?_
    rintro z ⟨f,hf,hm,rfl⟩
    have n : (1:ℝ)≤‖f‖ := by
      have q := real_inner_le_norm u f
      rwa [hm,un,one_mul] at q
    have np : 0<‖f‖ := zero_lt_one.trans_le n
    have lo : L≤E f/‖f‖^2 := csInf_le bdL ⟨f,hf,norm_pos_iff.mp np,rfl⟩
    apply lo.trans
    have den : (1:ℝ)≤‖f‖^2 := by nlinarith only [n,sq_nonneg (‖f‖-1)]
    exact (div_le_iff₀ (sq_pos_of_pos np)).mpr (by simpa only [mul_one] using mul_le_mul_of_nonneg_left den (en f))

#print axioms killed_rayleigh_capacity
end KiwiLean.S0003
