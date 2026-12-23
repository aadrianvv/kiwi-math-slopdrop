import KiwiLean.R404.Dec23ArmPriceReads
import KiwiLean.R404.FiniteBernoulliSignedRusso
import Mathlib.Analysis.Calculus.Deriv.MeanValue
/-! Exact signed homogeneous Russo derivative on *any* finite board
event under the original infinite triangular Bernoulli law, with an
upper bound by just the genuinely positive site changes. Useful for
simultaneously treating 2+2 and 4+2 annuli. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set Function MeasureTheory Pivotal
open scoped ENNReal BigOperators Classical

def nativePattern (U:Set Site)(E:Set Config):Set (U→Bool):={a|fillBits U a∈E}
def siteCreates (E:Set Config)(x:Site)(b:Bool):Set Config:={w|update w x b∈E ∧ update w x (!b)∉E}
private def universalPoly {α : Type*} [Fintype α] (S : Set (α → Bool)) (u : ℝ) : ℝ :=
  eventWeight (colorWeight u) S

private theorem universalSigned {α : Type*} [Fintype α] (S : Set (α → Bool)) (u : ℝ) :
    HasDerivAt (universalPoly S)
      (∑ i, (universalPoly (creates S i true) u - universalPoly (creates S i false) u)) u :=
  hasDerivAt_eventWeight_signed S u

private theorem universalReal {α : Type*} [Fintype α] (S : Set (α → Bool)) (p : Icc (0:ℝ) 1) :
    universalPoly S p = (finiteColorLaw p).real S := (finiteColorLaw_real_as_weight p S).symm

def boardWeight (U:Set Site)(fin:U.Finite)(S:Set (U→Bool))(u:ℝ):ℝ:=
  letI : Fintype U := fin.fintype
  universalPoly S u

theorem boardWeight_eq (U:Set Site)(fin:U.Finite)(S:Set (U→Bool))(p:Icc (0:ℝ) 1):
    boardWeight U fin S p=(siteLaw p).real (readColors U ⁻¹' S):=by
  let _ : Fintype U := fin.fintype
  unfold boardWeight
  rw [universalReal,← map_measureReal_apply (measurePreserving_readColors U p).measurable
    (Set.to_countable _).measurableSet,(measurePreserving_readColors U p).map_eq]
  rfl

theorem box_pattern_update (U:Set Site)(i:U)(b:Bool)(w:Config)(D:DecidableEq U):
    @Function.update U (fun _=>Bool) D (readColors U w) i b=readColors U (update w i.val b):=by
  funext j
  by_cases eq:j=i
  · subst j;simp [readColors]
  · have ne:j.val≠i.val:=fun e=>eq (Subtype.ext e)
    simp [readColors,Function.update_of_ne eq,Function.update_of_ne ne]

theorem board_creates_exact {U:Set Site}{E:Set Config}(reads:ReadsSites U E)(i:U)(b:Bool):
    readColors U ⁻¹' creates (nativePattern U E) i b=siteCreates E i.val b:=by
  have observed(w:Config):readColors U w∈nativePattern U E ↔ w∈E:=
    (reads w (fillBits U (readColors U w)) (fun x hx=>by simp [fillBits,hx,readColors])).symm
  ext w
  simp only [mem_preimage,creates,siteCreates,mem_ofPred_eq,box_pattern_update,observed]

def biasProfile (U:Set Site)(fin:U.Finite)(E:Set Config)(u:ℝ):ℝ:=
  boardWeight U fin (nativePattern U E) u

theorem biasProfile_value {U:Set Site}(fin:U.Finite){E:Set Config}(reads:ReadsSites U E)(p:Icc (0:ℝ) 1):
    biasProfile U fin E p=(siteLaw p).real E:=by
  rw [biasProfile,boardWeight_eq]
  exact congrArg (siteLaw p).real reads.preimage.symm

def physicalSignedMass (U:Set Site)(fin:U.Finite)(E:Set Config)(p:Icc (0:ℝ) 1):ℝ:=
  letI:Fintype U:=fin.fintype
  ∑x:U,((siteLaw p).real (siteCreates E x.val true) - (siteLaw p).real (siteCreates E x.val false))
def physicalPositiveMass (U:Set Site)(fin:U.Finite)(E:Set Config)(p:Icc (0:ℝ) 1):ℝ:=
  letI:Fintype U:=fin.fintype
  ∑x:U,(siteLaw p).real (siteCreates E x.val true)

theorem signed_board_russo {U:Set Site}(fin:U.Finite){E:Set Config}(reads:ReadsSites U E)(p:Icc (0:ℝ) 1):
    HasDerivAt (biasProfile U fin E) (physicalSignedMass U fin E p) (p:ℝ):=by
  let _ : Fintype U := fin.fintype
  have H := universalSigned (nativePattern U E) (p:ℝ)
  convert H using 1
  · rfl
  unfold physicalSignedMass
  apply Finset.sum_congr rfl
  intro x _
  have expand(b:Bool): (siteLaw p).real (siteCreates E x.val b) =
      universalPoly (creates (nativePattern U E) x b) (p:ℝ) := by
    rw [←board_creates_exact reads,←boardWeight_eq U fin]
    rfl
  rw [expand true,expand false]

theorem signed_le_positive (U:Set Site)(fin:U.Finite)(E:Set Config)(p:Icc (0:ℝ) 1):
    physicalSignedMass U fin E p≤physicalPositiveMass U fin E p:=by
  let _ : Fintype U := fin.fintype
  exact Finset.sum_le_sum (fun x _=>sub_le_self _ measureReal_nonneg)

theorem ordinary_growth_bound {U:Set Site}(fin:U.Finite){E:Set Config}(reads:ReadsSites U E)
    {p q:Icc (0:ℝ) 1}(pq:(p:ℝ)≤q){C:ℝ}
    (cap:∀u:Icc (0:ℝ) 1,(u:ℝ)∈Ioo (p:ℝ) (q:ℝ)→physicalPositiveMass U fin E u≤C):
    (siteLaw q).real E≤(siteLaw p).real E+((q:ℝ)-p)*C:=by
  rcases eq_or_lt_of_le pq with same|strict
  · have eq:p=q:=Subtype.ext same
    subst q;simp
  have diff:Differentiable ℝ (biasProfile U fin E):=by
    let _ : Fintype U := fin.fintype
    exact fun u=>(universalSigned (nativePattern U E) u).differentiableAt
  obtain ⟨v,hv,slope⟩:=exists_deriv_eq_slope (biasProfile U fin E) strict diff.continuous.continuousOn diff.differentiableOn
  let u:Icc (0:ℝ) 1:=⟨v,⟨p.property.1.trans hv.1.le,hv.2.le.trans q.property.2⟩⟩
  have signed:deriv (biasProfile U fin E) v≤C:=((signed_board_russo fin reads u).deriv.le.trans (signed_le_positive U fin E u)).trans (cap u hv)
  rw [biasProfile_value fin reads q,biasProfile_value fin reads p,eq_div_iff (sub_ne_zero.mpr strict.ne')] at slope
  nlinarith only [slope,mul_le_mul_of_nonneg_right signed (sub_nonneg.mpr pq)]

#print axioms signed_board_russo
#print axioms ordinary_growth_bound
end KiwiLean.R404.Triangular.ArmMenger