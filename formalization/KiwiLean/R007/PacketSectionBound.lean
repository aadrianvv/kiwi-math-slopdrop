import KiwiLean.R007.PacketReplacementEnvelope
import KiwiLean.R007.PacketTestLaw
import KiwiLean.R007.LocalResampling
/-! On independent packet and complement coordinates, exact resampling
bounds the local conditional density by a polynomial of two exports.
This lemma exposes only the unmarked exterior survival prices. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Real
open scoped ENNReal

theorem packet_section_price {ι κ:Type} {μ:Measure ((κ⊕(ι⊕Bool))→ℝ)} {ν:Measure (ι→ℝ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (t k:ι→ℝ) {a b s B α:ℝ}
    (sa:s≤a) (ab:a≤b) (bs:b≤s+1) (bp:0≤B)
    (floor:3/4≤ μ.real {x:((κ⊕(ι⊕Bool))→ℝ)| |x (.inr (.inr false))|<2 ∧ |x (.inr (.inr true))|<2})
    (price:∀D:ℝ,0≤D →
      (μ.prod ν).real {z|∀i:{i//t i∉Icc s (s+1)}, packetPredict t a b i z.1+z.2 i ≤
        k i+D*exp (-(1/2)*|t i-s|)} ≤
      B*(1+D)^α*(μ.prod ν).real (@packetTest ι κ t a b k)) :
    ∀ x:((κ⊕(ι⊕Bool))→ℝ),ν.real (Prod.mk x ⁻¹' packetTest t a b k) ≤
      ((4/3)*B*(1+exp (1/2)*packetRadius x)^α)*(μ.prod ν).real (packetTest t a b k) := by
  intro x
  let F:=fun y:((κ⊕(ι⊕Bool))→ℝ)=>exp (1/2)*packetRadius y
  let G: Set ((κ⊕(ι⊕Bool))→ℝ):={y| |y (.inr (.inr false))|<2 ∧ |y (.inr (.inr true))|<2}
  let W:=fun y:((κ⊕(ι⊕Bool))→ℝ)=>{z:(((κ⊕(ι⊕Bool))→ℝ)×(ι→ℝ))|∀i:{i//t i∉Icc s (s+1)},
    packetPredict t a b i z.1+z.2 i≤k i+F y*exp (-(1/2)*|t i-s|)}
  have fp(y:((κ⊕(ι⊕Bool))→ℝ)):0≤F y:=mul_nonneg (exp_pos _).le (by dsimp [packetRadius];positivity)
  have g : (0:ℝ)<μ.real G := lt_of_lt_of_le (by norm_num) floor
  have rep:∀y y' z,(y,z)∈packetTest t a b k → y'∈G → (y',z)∈W y := by
    intro y y' z test good i
    have e:=packet_replace_bound t i.val sa ab bs y y' good.1.le good.2.le i.property
    have hit:=test i.val
    change packetPredict t a b i.val y'+z i.val ≤ k i.val+exp (1/2)*packetRadius y*exp (-(1/2)*|t i.val-s|)
    linarith only [e,hit]
  have H:=resampled_section_bound (ν:=ν) (A:=@packetTest ι κ t a b k) (B:=W)
    (M:=fun y=>B*(1+F y)^α) g rep (fun y=>price _ (fp y)) x
  refine H.trans (mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg)
  have minor : (1:ℝ)/(μ.real G)≤4/3 := by
    have h:=one_div_le_one_div_of_le (by norm_num : (0:ℝ)<3/4) floor
    norm_num at h ⊢
    exact h
  have r:0≤(1+F x)^α:=Real.rpow_nonneg (by linarith [fp x]) _
  calc
    B*(1+F x)^α/μ.real G=(1/μ.real G)*(B*(1+F x)^α):=by ring
    _≤(4/3)*(B*(1+F x)^α):=mul_le_mul_of_nonneg_right minor (mul_nonneg bp r)
    _=_:=by dsimp [F];ring
#print axioms packet_section_price
end KiwiLean.R007.Gaussian
