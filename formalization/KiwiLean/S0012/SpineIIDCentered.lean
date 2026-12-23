import KiwiLean.S0012.SpineCenteredSample
import KiwiLean.S0012.SpineCenteredTransfer
import KiwiLean.S0012.SpineChernoffConstant
import Mathlib.Probability.Independence.InfinitePi

/-! A uniformly bounded energy for every finite iid actual generation
sample of a centered test. This is the finite denominator estimate needed
for rank-one convergence of the depth-spine averaging operator. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section
variable (ν : Measure ℕ) [IsProbabilityMeasure ν]

theorem iid_centered_quotient_bound_explicit
    (w g : Tree→ℝ) (hw : Measurable w) (hg : Measurable g)
    (hWp : ∀ T,0≤w T) (hwp : ∀ᵐ T ∂gw ν,0<w T)
    (hLp : MemLp (fun T=>w T*g T) 2 (gw ν))
    (hmean : ∫ T,w T*g T ∂gw ν=0)
    (V B : ℝ≥0∞)
    (hVar : ∫⁻ T,ENNReal.ofReal ((w T*g T)^2) ∂gw ν≤V)
    (hWeight : ∫⁻ T,ENNReal.ofReal (w T*(g T)^2) ∂gw ν≤B)
    (r : ℝ) (hr : 0<r) (_hr' : r<1)
    (hLaplace : ∫⁻ T,ENNReal.ofReal (Real.exp (-w T)) ∂gw ν=ENNReal.ofReal r)
    (β C : ℝ) (hβ : 0<β) (hC : 0≤C)
    (hTail : ∀ k : ℕ, 0<k → (k:ℝ)*(r^(k-1)/Real.exp (-β*(k:ℝ)))≤C)
    (A : Finset Address) :
      ∫⁻ X,weightedQuotient A w g X ∂Measure.infinitePi (fun _ : A=>gw ν) ≤ ENNReal.ofReal (β⁻¹+C)*(V+B) := by
  let P := Measure.infinitePi (fun _ : A=>gw ν)
  let W (i : A) (X : A→Tree) := w (X i)
  let G (i : A) (X : A→Tree) := g (X i)
  let Y (i : A) (X : A→Tree) := W i X*G i X
  let I : Finset A := Finset.univ
  let k := I.card
  by_cases hk : k=0
  · have E : I=∅ := Finset.card_eq_zero.mp hk
    simp [weightedQuotient,show (Finset.univ:Finset A)=∅ from E]
  have hkpos : 0<k := Nat.pos_of_ne_zero hk
  let a := β*(k:ℝ)
  let E := ENNReal.ofReal (r^(k-1)/Real.exp (-a))
  have ha : 0<a := mul_pos hβ (by exact_mod_cast hkpos)
  have pres (i : A) : MeasurePreserving (fun X : A→Tree=>X i) P (gw ν) :=
    measurePreserving_eval_infinitePi _ i
  have hI : iIndepFun (fun i (X : A→Tree)=>X i) P :=
    iIndepFun_infinitePi (X:=fun _ (T : Tree)=>T) (fun _=>measurable_id)
  have hW (i : A) : Measurable (W i) := hw.comp (measurable_pi_apply i)
  have hG (i : A) : Measurable (G i) := hg.comp (measurable_pi_apply i)
  have hY (i : A) : Measurable (Y i) := (hW i).mul (hG i)
  have hwp' : ∀ᵐ X ∂P,∀ i : A,0<W i X := by
    apply ae_all_iff.2
    intro i
    exact (pres i).quasiMeasurePreserving.tendsto_ae hwp
  have hsum : ∀ᵐ X ∂P,0<∑ i∈I,W i X := by
    filter_upwards [hwp'] with X hX
    exact Finset.sum_pos (fun i _=>hX i) (Finset.card_pos.mp hkpos)
  have hSide (i : A) (hi : i∈I) :
      IndepFun (fun X=>ENNReal.ofReal (W i X*(G i X)^2))
        (fun X=>∑ j∈I.erase i,W j X) P := by
    let J := I.erase i
    let L : Finset A := {i}
    have hd : Disjoint L J := by simp [L,J]
    have HI := hI.indepFun_finset L J hd (fun j=>measurable_pi_apply j)
    let f (X : L→Tree) := ENNReal.ofReal (w (X ⟨i,by simp [L]⟩)*(g (X ⟨i,by simp [L]⟩))^2)
    let b (X : J→Tree) := ∑ j : J,w (X j)
    have hf : Measurable f := ((hw.mul (hg.pow_const 2)).comp (measurable_pi_apply _)).ennreal_ofReal
    have hb : Measurable b := Finset.measurable_sum _ fun j _=>hw.comp (measurable_pi_apply j)
    have H := HI.comp hf hb
    have eq (X : A→Tree) : (∑ j : J,w (X j))=∑ j∈I.erase i,W j X := by
      rw [Finset.univ_eq_attach]
      exact Finset.sum_attach _ (fun j : A=>w (X j))
    change IndepFun (fun X=>ENNReal.ofReal (W i X*(G i X)^2)) (fun X=>∑ j : J,w (X j)) P at H
    simpa only [eq] using H
  have hBad (i : A) (hi : i∈I) : P {X | ∑ j∈I.erase i,W j X<a}≤E := by
    have H := lower_denominator_tail P (I.erase i) W hW
      (hI.comp (fun _=>w) (fun _=>hw)) a
    have Q (j : A) : ∫⁻ X,ENNReal.ofReal (Real.exp (-W j X)) ∂P=ENNReal.ofReal r := by
      have hf : Measurable (fun T=>ENNReal.ofReal (Real.exp (-w T))) := hw.neg.exp.ennreal_ofReal
      exact ((pres j).lintegral_comp hf).trans hLaplace
    simp_rw [Q] at H
    rw [Finset.prod_const,Finset.card_erase_of_mem hi,←ENNReal.ofReal_pow hr.le,
      ←ENNReal.ofReal_div_of_pos (Real.exp_pos _)] at H
    exact H
  have H := centered_quotient_sample P I W G hW hG (ae_of_all _ fun X i _=>hWp (X i))
    hsum Y (fun _ _=>rfl) (fun i _=>hLp.comp_measurePreserving (pres i))
    (hI.comp (fun _ T=>w T*g T) (fun _=>hw.mul hg))
    (fun i _=>by
      change (∫ X,w (X i)*g (X i) ∂P)=0
      have hf : Measurable (fun T=>w T*g T) := hw.mul hg
      have H := integral_map (μ:=P) (pres i).measurable.aemeasurable (f:=fun T=>w T*g T) hf.aestronglyMeasurable
      rw [(pres i).map_eq,hmean] at H
      exact H.symm)
    a ha V B E
    (fun i _=>by
      have hf : Measurable (fun T=>ENNReal.ofReal ((w T*g T)^2)) := ((hw.mul hg).pow_const 2).ennreal_ofReal
      exact ((pres i).lintegral_comp hf).le.trans hVar)
    (fun i _=>by
      have hf : Measurable (fun T=>ENNReal.ofReal (w T*(g T)^2)) := (hw.mul (hg.pow_const 2)).ennreal_ofReal
      exact ((pres i).lintegral_comp hf).le.trans hWeight)
    hSide hBad
  change (∫⁻ X,weightedQuotient A w g X ∂P) ≤ _
  refine H.trans ?_
  have hTail' : (k:ℝ≥0∞)*E≤ENNReal.ofReal C := by
    rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by simpa only [a,neg_mul] using hTail k hkpos)
  have hk0 : (k:ℝ≥0∞)≠0 := by exact_mod_cast hk
  have hkf : (k:ℝ≥0∞)≠∞ := by simp
  have eA : ENNReal.ofReal a⁻¹=(ENNReal.ofReal β*(k:ℝ≥0∞))⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos ha]
    congr 1
    unfold a
    rw [ENNReal.ofReal_mul hβ.le,ENNReal.ofReal_natCast]
  rw [eA]
  have hFirst : (ENNReal.ofReal β*(k:ℝ≥0∞))⁻¹*((k:ℝ≥0∞)*V)=ENNReal.ofReal β⁻¹*V := by
    rw [ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hβ).ne') (Or.inl ENNReal.ofReal_ne_top)]
    calc
      _ = ((k:ℝ≥0∞)⁻¹*k)*((ENNReal.ofReal β)⁻¹*V) := by ac_rfl
      _ = _ := by rw [ENNReal.inv_mul_cancel hk0 hkf,one_mul,←ENNReal.ofReal_inv_of_pos hβ]
  rw [hFirst]
  calc
    _ = ENNReal.ofReal β⁻¹*V+((k:ℝ≥0∞)*E)*B := by ac_rfl
    _ ≤ ENNReal.ofReal β⁻¹*V+ENNReal.ofReal C*B := by gcongr
    _ ≤ ENNReal.ofReal (β⁻¹+C)*(V+B) := by
      rw [ENNReal.ofReal_add (by positivity) hC]
      rw [add_mul]
      exact add_le_add (by gcongr; exact le_self_add) (by gcongr; exact le_add_self)

#print axioms iid_centered_quotient_bound_explicit
end
end KiwiLean.S0012
