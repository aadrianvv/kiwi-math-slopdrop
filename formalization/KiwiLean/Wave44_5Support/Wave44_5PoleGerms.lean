module

public import KiwiLean.Wave44_5Support.Wave44_5Continuation
public import Mathlib.Analysis.Meromorphic.Basic

@[expose] public section

open scoped Topology
open Filter Set
namespace KiwiLean.Wave44_5

/-- A simple pole witnessed by an analytic, nonzero residue numerator. -/
def SimplePole (f : ℂ → ℂ) (a : ℂ) : Prop :=
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧ g a ≠ 0 ∧
    (fun z => (z-a)*f z) =ᶠ[𝓝[≠] a] g

theorem SimplePole.congr {f f' : ℂ → ℂ} {a : ℂ}
    (h : SimplePole f a) (H : f =ᶠ[𝓝 a] f') : SimplePole f' a := by
  obtain ⟨g,hg,hg0,he⟩ := h
  refine ⟨g,hg,hg0,?_⟩
  filter_upwards [H.filter_mono nhdsWithin_le_nhds,he] with z hZ hE
  simpa only [← hZ] using hE

theorem SimplePole.not_continuousAt {f : ℂ → ℂ} {a : ℂ}
    (h : SimplePole f a) : ¬ ContinuousAt f a := by
  intro hf
  obtain ⟨g,hg,hg0,hfg⟩ := h
  have H (z : ℂ) : ContinuousAt (fun z => z-a) z := by fun_prop
  have hP : ContinuousAt (fun z => (z-a)*f z) a := (H a).mul hf
  have HQ : Tendsto (fun z => (z-a)*f z) (𝓝[≠] a) (𝓝 0) := by
    simpa using hP.tendsto.mono_left nhdsWithin_le_nhds
  have HG := (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hfg.symm
  exact hg0 (tendsto_nhds_unique HG HQ)

theorem SimplePole.meromorphicAt {f : ℂ → ℂ} {a : ℂ}
    (h : SimplePole f a) : MeromorphicAt f a := by
  obtain ⟨g,hg,_,hEq⟩ := h
  have H : AnalyticAt ℂ (fun z : ℂ => z-a) a := by fun_prop
  refine (hg.meromorphicAt.div H.meromorphicAt).congr ?_
  filter_upwards [hEq,self_mem_nhdsWithin] with z hZ hne
  change g z/(z-a) = f z
  apply (div_eq_iff (sub_ne_zero.mpr (show z ≠ a from hne))).mpr
  rw [← hZ,mul_comm]

theorem denominator_root_iff {q : ℕ} (hq : 0 < q) (a : ℂ) :
    1-(q:ℂ)*a = 0 ↔ a = (q:ℂ)⁻¹ := by
  have h : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  constructor
  · intro H
    rw [← one_div]
    apply (eq_div_iff h).mpr
    linear_combination -H
  · intro H
    rw [H,mul_inv_cancel₀ h,sub_self]

theorem punctured_square_tendsto {a : ℂ} (ha : a ≠ 0) :
    Tendsto (fun z : ℂ => z^2) (𝓝[≠] a) (𝓝[≠] (a^2)) := by
  apply tendsto_nhdsWithin_iff.mpr
  have H : ContinuousAt (fun z : ℂ => z^2) a := by fun_prop
  have h2a : a+a ≠ 0 := by
    intro X
    have HX : (2:ℂ)*a = 0 := by linear_combination X
    exact ha ((mul_eq_zero.mp HX).resolve_left (by norm_num))
  have H' : ContinuousAt (fun z : ℂ => z+a) a := by fun_prop
  refine ⟨H.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [self_mem_nhdsWithin, (H'.eventually_ne h2a).filter_mono nhdsWithin_le_nhds] with z hz hz'
  change z^2 ≠ a^2
  have h0 : z ≠ a := hz
  exact sub_ne_zero.mp (by rw [sq_sub_sq]; exact mul_ne_zero hz' (sub_ne_zero.mpr h0))

/-- The nonvanishing pullback residue proves that a square root of an
inner pole is not cancelled by the numerator of the Mahler equation. -/
theorem pullback_simple_pole (q : ℕ) {f : ℂ → ℂ} {a : ℂ}
    (ha : a ≠ 0) (hd : 1-(q:ℂ)*a ≠ 0) (h : SimplePole f (a^2)) :
    SimplePole (fun z => ((q:ℂ)*z-f (z^2))/(1-(q:ℂ)*z)) a := by
  obtain ⟨g,hg,hg0,hEq⟩ := h
  let G (z : ℂ) := (((q:ℂ)*z)*(z-a)-g (z^2)/(z+a))/(1-(q:ℂ)*z)
  have h2a : a+a ≠ 0 := by
    intro X
    have HX : (2:ℂ)*a = 0 := by linear_combination X
    exact ha ((mul_eq_zero.mp HX).resolve_left (by norm_num))
  have hGsub : AnalyticAt ℂ (fun z : ℂ => (q:ℂ)*z*(z-a)) a := by fun_prop
  have hComp : AnalyticAt ℂ (fun z : ℂ => g (z^2)) a := hg.comp (f := fun z : ℂ => z^2) (by fun_prop)
  have hGdiv := hComp.div (show AnalyticAt ℂ (fun z : ℂ => z+a) a by fun_prop) h2a
  have hGan : AnalyticAt ℂ G a :=
    (hGsub.sub hGdiv).div (show AnalyticAt ℂ (fun z : ℂ => 1-(q:ℂ)*z) a by fun_prop) hd
  refine ⟨G,hGan,?_ ,?_⟩
  · simp only [G,sub_self,mul_zero,zero_sub]
    exact div_ne_zero (neg_ne_zero.mpr (div_ne_zero hg0 h2a)) hd
  · have HZ : ContinuousAt (fun z : ℂ => z+a) a := by fun_prop
    have HD : ContinuousAt (fun z : ℂ => 1-(q:ℂ)*z) a := by fun_prop
    filter_upwards [ (punctured_square_tendsto ha).eventually hEq,
      (HZ.eventually_ne h2a).filter_mono nhdsWithin_le_nhds,
      (HD.eventually_ne hd).filter_mono nhdsWithin_le_nhds] with z hL hz hDen
    change (z^2-a^2)*f (z^2) = g (z^2) at hL
    have H : (z-a)*f (z^2) = g (z^2)/(z+a) := by
      apply (eq_div_iff hz).mpr
      rw [← hL,sq_sub_sq]
      ring
    dsimp [G]
    rw [← H]
    field_simp

theorem root_simple_pole (q : ℕ) (hq : 0 < q) {f : ℂ → ℂ}
    (hA : AnalyticAt ℂ f (((q:ℂ)⁻¹)^2)) (hV : 1-f (((q:ℂ)⁻¹)^2) ≠ 0) :
    SimplePole (fun z => ((q:ℂ)*z-f (z^2))/(1-(q:ℂ)*z)) ((q:ℂ)⁻¹) := by
  have qne : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  let a := (q:ℂ)⁻¹
  let G (z : ℂ) := -((q:ℂ)*z-f (z^2))/(q:ℂ)
  have hC : AnalyticAt ℂ (fun z : ℂ => f (z^2)) a := hA.comp (f := fun z : ℂ => z^2) (by fun_prop)
  have hG : AnalyticAt ℂ G a :=
    ((show AnalyticAt ℂ (fun z : ℂ => (q:ℂ)*z) a by fun_prop).sub hC).neg.div_const
  have hN : (q:ℂ)*a = 1 := mul_inv_cancel₀ qne
  refine ⟨G,hG,?_ ,?_⟩
  · dsimp [G]
    rw [hN]
    exact div_ne_zero (neg_ne_zero.mpr hV) qne
  · filter_upwards [self_mem_nhdsWithin] with z hz
    have hne : z ≠ a := hz
    have hn : 1-(q:ℂ)*z ≠ 0 := fun h =>
      hne ((denominator_root_iff hq z).mp h)
    change (z-a)*(((q:ℂ)*z-f (z^2))/(1-(q:ℂ)*z)) = -((q:ℂ)*z-f (z^2))/(q:ℂ)
    have hden : 1-(q:ℂ)*z = -(q:ℂ)*(z-a) := by linear_combination -hN
    rw [hden]
    field_simp [qne,sub_ne_zero.mpr hne]

#print axioms pullback_simple_pole
#print axioms root_simple_pole
end KiwiLean.Wave44_5
