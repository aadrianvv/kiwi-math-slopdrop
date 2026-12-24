import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
/-! An actual half-line measure uniqueness tool, not a correlation or
finite-window independence hypothesis. Two path laws which retain any
uniform positive common component under every finite-prefix projection
cannot be mutually singular. Compact separation replaces a martingale
argument, so arbitrary continuous Brownian block marks are allowed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set MeasureTheory Filter Real
open scoped ENNReal Topology MeasureTheory
variable {X:Type*} [TopologicalSpace X] [T2Space X]
def prefixProj (n:ℕ)(v:ℕ→X):Fin n→X:=fun j=>v j.val
omit [T2Space X] in
theorem prefixProj_cont (n:ℕ):Continuous (prefixProj (X:=X) n):=
  continuous_pi fun j=>continuous_apply j.val

theorem compact_disjoint_prefix {A B:Set (ℕ→X)} (ca:IsCompact A)(cb:IsCompact B)(d:Disjoint A B):
    ∃n:ℕ,Disjoint (prefixProj n '' A) (prefixProj n '' B):=by
  classical
  let U:=fun i:ℕ=>{z:(ℕ→X)×(ℕ→X)|z.1 i≠z.2 i}
  have o(i:ℕ):IsOpen (U i):=isOpen_ne_fun ((continuous_apply i).comp continuous_fst) ((continuous_apply i).comp continuous_snd)
  have covers:A×ˢB⊆⋃i,U i:=by
    rintro ⟨x,y⟩ h
    apply Set.mem_iUnion.mpr
    by_contra e
    have eq:x=y:=by
      funext i
      by_contra w
      exact e ⟨i,w⟩
    exact Set.disjoint_left.mp d h.1 (eq.symm ▸ h.2)
  obtain ⟨S,hs⟩:=(ca.prod cb).elim_finite_subcover U o covers
  refine ⟨S.sup id+1,Set.disjoint_left.mpr ?_⟩
  rintro z ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
  obtain ⟨i,hi,J⟩:=Set.mem_iUnion₂.mp (hs (show (x,y)∈A×ˢB from ⟨hx,hy⟩))
  have small:i<S.sup id+1:=Nat.lt_succ_of_le (Finset.le_sup (f:=id) hi)
  exact J ((congrFun eq (⟨i,small⟩:Fin (S.sup id+1))).symm)

variable [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
theorem prefix_overlap_not_singular (μ ν:Measure (ℕ→X))[IsProbabilityMeasure μ][IsProbabilityMeasure ν]
    [Measure.InnerRegularCompactLTTop μ] [Measure.InnerRegularCompactLTTop ν]
    {c:ℝ}(hc:0<c)(h1:c≤1)
    (overlap:∀n:ℕ,∃refLaw:Measure (Fin n→X),IsProbabilityMeasure refLaw ∧
       ∀S:Set (Fin n→X),MeasurableSet S→c*refLaw.real S≤μ.real (prefixProj n ⁻¹' S) ∧ c*refLaw.real S≤ν.real (prefixProj n ⁻¹' S)):
    ¬μ ⟂ₘ ν:=by
  rintro ⟨s,ms,hμ,hν⟩
  let a:=1-c/2
  have ap:0≤a:=by dsimp only [a];linarith
  have a1:a<1:=by dsimp only [a];linarith
  have aE:ENNReal.ofReal a<1:=ENNReal.ofReal_lt_one.mpr a1
  have u:μ sᶜ=1:=by rw [measure_compl ms (measure_ne_top μ s),measure_univ,hμ,tsub_zero]
  have v:ν s=1:=by simpa only [compl_compl] using (show ν sᶜᶜ=1 by rw [measure_compl ms.compl (measure_ne_top ν _),measure_univ,hν,tsub_zero])
  obtain ⟨A,As,ca,am⟩:=ms.compl.exists_lt_isCompact_of_ne_top (μ:=μ) (measure_ne_top μ _) (r:=ENNReal.ofReal a) (by rwa [u])
  obtain ⟨B,Bs,cb,bm⟩:=ms.exists_lt_isCompact_of_ne_top (μ:=ν) (measure_ne_top ν _) (r:=ENNReal.ofReal a) (by rwa [v])
  have ra:a<μ.real A:=by simpa only [measureReal_def,ENNReal.toReal_ofReal ap] using (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top μ A)).mpr am
  have rb:a<ν.real B:=by simpa only [measureReal_def,ENNReal.toReal_ofReal ap] using (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top ν B)).mpr bm
  obtain ⟨n,d⟩:=compact_disjoint_prefix ca cb (Set.disjoint_left.mpr (fun x ha hb=>(As ha) (Bs hb)))
  let V:=prefixProj n '' A
  have mv:MeasurableSet V:=(ca.image (prefixProj_cont n)).isClosed.measurableSet
  have mp:Measurable (prefixProj (X:=X) n):=(prefixProj_cont n).measurable
  obtain ⟨refLaw,refProb,h⟩:=overlap n
  let _ : IsProbabilityMeasure refLaw:=refProb
  have L:μ.real A≤μ.real (prefixProj n ⁻¹' V):=measureReal_mono (fun x hx=>⟨x,hx,rfl⟩)
  have R:ν.real B≤ν.real (prefixProj n ⁻¹' Vᶜ):=measureReal_mono (fun x hx ha=>Set.disjoint_left.mp d ha ⟨x,hx,rfl⟩)
  have P:=(h Vᶜ mv.compl).1
  have Q:=(h V mv).2
  rw [Set.preimage_compl,probReal_compl_eq_one_sub (mp mv)] at P R
  rw [probReal_compl_eq_one_sub mv] at P
  dsimp only [a] at ra rb
  nlinarith only [P,Q,L,R,ra,rb]
#print axioms prefix_overlap_not_singular
end KiwiLean.R033
