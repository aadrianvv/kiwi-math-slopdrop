import KiwiLean.R007.CountableAssociation
import KiwiLean.R007.ShellGeometry
/-! Association and deterministic shell geometry, with no causal imports. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped ENNReal

theorem shell_from_unit {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω} [IsProbabilityMeasure P]
    {T p:ℝ} (hT:1≤T) (hp:0<p) (X:ℝ→Ω→ℝ) (hg:IsGaussianProcess X P)
    (hm:∀s,Measurable (X s)) (hc:∀s,(∫w,X s w ∂P)=0) (cv:∀s t,0≤cov[X s,X t;P])
    (H:∀{s:ℝ},0≤s → s+1≤T → ∀{κ:Type} [Countable κ] (x:κ→ℝ), (∀i,x i∈Icc 0 1) →
       p≤P.real {w|∀i,X (s+x i) w≤ -1}):
    ∀{ι:Type} [Countable ι] (t:ι→ℝ) (j:ℕ), (∀i,t i∈Icc 0 T) →
     (∀i,⌊endDepth T (t i)⌋₊=j) → p*p≤P.real {w|∀i,X (t i) w≤ -1} := by
  intro ι _ t j ht hj
  let s := shellBase T j
  have b := shell_base_good hT j
  have one {κ : Type} [Countable κ] (u : κ → ℝ) {a : ℝ} (ha : 0≤a) (ha' : a+1≤T)
      (hu : ∀ i, u i∈Icc a (a+1)) : p ≤ P.real {w | ∀ i, X (u i) w ≤ -1} := by
    have K := H ha ha' (fun i => u i-a) (fun i => ⟨by linarith [(hu i).1],by linarith [(hu i).2]⟩)
    simpa only [show ∀ x : ℝ, a+(x-a)=x by intro x;ring] using K
  let left (i : ι) := t i ≤ T-t i
  let u := fun i : {i // left i} => t i
  let v := fun i : {i // ¬left i} => t i
  have L := one u (a:=s) b.1 b.2 (fun i => shell_left (ht i) i.property (hj i))
  have R := one v (a:=T-s-1) (by linarith [b.2]) (by linarith [b.1])
    (fun i => shell_right (ht i) (le_of_not_ge i.property) (hj i))
  have S := countable_association hg hm hc cv u v (fun _ => -1) (fun _ => -1)
  apply (mul_le_mul L R hp.le ENNReal.toReal_nonneg).trans
  refine S.trans (measureReal_mono ?_ (measure_ne_top P _))
  rintro w ⟨wl,wr⟩ i
  by_cases z : left i
  · exact wl ⟨i,z⟩
  · exact wr ⟨i,z⟩
#print axioms shell_from_unit
end KiwiLean.R007.Gaussian
