module

public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Tactic

@[expose] public section

namespace KiwiLean.P1a
open Set Filter
open scoped BigOperators Topology RealInnerProductSpace

abbrev SiteConfiguration (P V : Type*) := {v : P→V // Function.Injective v}

noncomputable def siteScale {V P : Type*} [NormedAddCommGroup V] [Fintype P]
    [DecidableEq P] (v : P→V) : ℝ :=
  1+∑ l,∑ m, if l=m then 0 else ‖v l-v m‖⁻¹

noncomputable def normalizedSite {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Fintype P] [DecidableEq P] (v : SiteConfiguration P V) (l : P) : V :=
  siteScale v.val • v.val l

theorem siteScale_pos {V P : Type*} [NormedAddCommGroup V] [Fintype P]
    [DecidableEq P] (v : P→V) : 0<siteScale v := by
  have H : 0 ≤ ∑ l,∑ m, if l=m then 0 else ‖v l-v m‖⁻¹ := by
    apply Finset.sum_nonneg; intro l _
    apply Finset.sum_nonneg; intro m _
    split <;> positivity
  unfold siteScale
  linarith

theorem normalizedSite_separated {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Fintype P] [DecidableEq P] (v : SiteConfiguration P V) (l m : P) (h : l≠m) :
    1≤‖normalizedSite v l-normalizedSite v m‖ := by
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr (fun he => h (v.property he)))
  let f (i j : P) : ℝ := if i=j then 0 else ‖v.val i-v.val j‖⁻¹
  have hf (i j : P) : 0≤f i j := by unfold f; split <;> positivity
  have H1 : f l m≤∑ j,f l j :=
    Finset.single_le_sum (fun j _ => hf l j) (Finset.mem_univ _)
  have H2 : (∑ j,f l j)≤∑ i,∑ j,f i j :=
    Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => hf i j) (Finset.mem_univ _)
  have H3 : ‖v.val l-v.val m‖⁻¹≤siteScale v.val := by
    have H := H1.trans H2
    simpa [f,h,siteScale] using H.trans (le_add_of_nonneg_left (zero_le_one' ℝ))
  rw [normalizedSite,normalizedSite,←smul_sub,norm_smul,Real.norm_of_nonneg (siteScale_pos _).le]
  have H := mul_le_mul_of_nonneg_right H3 hn.le
  rwa [inv_mul_cancel₀ hn.ne'] at H

theorem siteScale_continuous {V P : Type*} [NormedAddCommGroup V] [Fintype P]
    [DecidableEq P] : Continuous (fun v : SiteConfiguration P V => siteScale v.val) := by
  unfold siteScale
  apply continuous_const.add
  apply continuous_finsetSum
  intro l _
  apply continuous_finsetSum
  intro m _
  by_cases h : l=m
  · simp only [ite_eq_left h]; exact continuous_const
  · simp only [ite_eq_right h]
    have H (i : P) : Continuous (fun v : SiteConfiguration P V => v.val i) :=
      (continuous_apply i).comp continuous_subtype_val
    exact ((H l).sub (H m)).norm.inv₀ fun v =>
      norm_ne_zero_iff.mpr (sub_ne_zero.mpr (fun he => h (v.property he)))

theorem normalizedSite_continuous {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Fintype P] [DecidableEq P] (l : P) :
    Continuous (fun v : SiteConfiguration P V => normalizedSite v l) :=
  siteScale_continuous.smul ((continuous_apply l).comp continuous_subtype_val)

def relabelSite {V P : Type*} (e : P≃P) (v : SiteConfiguration P V) :
    SiteConfiguration P V := ⟨v.val ∘ e,v.property.comp e.injective⟩

theorem siteScale_relabel {V P : Type*} [NormedAddCommGroup V] [Fintype P]
    [DecidableEq P] (e : P≃P) (v : P→V) : siteScale (v ∘ e)=siteScale v := by
  unfold siteScale
  congr 1
  let f (i j : P) : ℝ := if i=j then 0 else ‖v i-v j‖⁻¹
  have H (i : P) : (∑ j, if i=j then 0 else ‖(v ∘ e) i-(v ∘ e) j‖⁻¹) = ∑ j,f (e i) j := by
    rw [←e.sum_comp (f (e i))]
    simp [f]
  simp_rw [H]
  exact e.sum_comp (fun i => ∑ j,f i j)

theorem normalizedSite_relabel {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Fintype P] [DecidableEq P] (e : P≃P) (v : SiteConfiguration P V) (l : P) :
    normalizedSite (relabelSite e v) l = normalizedSite v (e l) := by
  change siteScale (v.val ∘ e) • v.val (e l) = siteScale v.val • v.val (e l)
  rw [siteScale_relabel]

#print axioms normalizedSite_continuous
#print axioms normalizedSite_relabel
end KiwiLean.P1a
