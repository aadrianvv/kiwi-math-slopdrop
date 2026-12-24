import KiwiLean.R404.Dec23BoardExploration
import KiwiLean.R404.Dec23ExposureEntropy

/-! Any observable of the stopped cluster record is controlled by the
*critical expected number of occupied sites actually found*. The number of
available lattice sites and the probability of the event are not charged. -/
noncomputable section
namespace KiwiLean.R404.Triangular.BoardExposure
open Set MeasureTheory ProbabilityTheory Function Filter KiwiLean.R398.Arm
open scoped ENNReal Classical BigOperators

def reading (B A:Finset Site)(ω:Config):Leaf B A:=⟨reached B A ω,ω,rfl⟩

theorem fiber_measurable {B A:Finset Site}(a:Leaf B A):
    MeasurableSet ((reading B A) ⁻¹' ({a}:Set (Leaf B A))):=by
  have eq:(reading B A) ⁻¹' ({a}:Set (Leaf B A))=atom a:=by
    ext ω;change (reading B A ω=a)↔reached B A ω=a.val
    exact ⟨fun h=>congrArg Subtype.val h,fun h=>Subtype.ext h⟩
  rw [eq];exact measurable_atom a

private theorem reading_fiber {B A:Finset Site}(a:Leaf B A):
    (reading B A) ⁻¹' ({a}:Set (Leaf B A))=atom a:=by
  ext ω;change (reading B A ω=a)↔reached B A ω=a.val
  exact ⟨fun h=>congrArg Subtype.val h,fun h=>Subtype.ext h⟩

theorem mass_sum {B A:Finset Site}(S:Finset (Leaf B A))(p:Icc (0:ℝ) 1):
    ∑a∈S,(siteLaw p).real (atom a)=(siteLaw p).real ((reading B A) ⁻¹' (S:Set (Leaf B A))):=by
  simpa only [reading_fiber] using sum_measureReal_preimage_singleton (μ:=siteLaw p) S
    (f:=reading B A) (fun a _=>fiber_measurable a) (fun _ _=>measure_ne_top _ _)

def fair {B A:Finset Site}(a:Leaf B A):ℝ:=(siteLaw critical).real (atom a)

theorem tilted {B A:Finset Site}(a:Leaf B A)(p:Icc (0:ℝ) 1):
    fair a*ExposureEntropy.tilt a.val.card (vacancy B A a.val).card (2*(p:ℝ)-1)=(siteLaw p).real (atom a):=by
  rw [fair,atom_probability,atom_probability,ExposureEntropy.tilt]
  change ((1/2:ℝ)^a.val.card*(1-1/2:ℝ)^(vacancy B A a.val).card)*_=_
  calc _ = ((1/2:ℝ)*(1+(2*(p:ℝ)-1)))^a.val.card *
          ((1-1/2:ℝ)*(1-(2*(p:ℝ)-1)))^(vacancy B A a.val).card:=by rw [mul_pow,mul_pow];ring
       _ = _:=by ring_nf

theorem score_normalization (B A:Finset Site)(u:ℝ)(h:|u|<1):
    ∑a:Leaf B A,fair a*ExposureEntropy.tilt a.val.card (vacancy B A a.val).card u=1:=by
  have q:=abs_lt.mp h
  let p:Icc (0:ℝ) 1:=⟨(1+u)/2,by constructor <;> linarith only [q.1,q.2]⟩
  have pu:2*(p:ℝ)-1=u:=by change 2*((1+u)/2)-1=u;ring
  have atom_eq(a:Leaf B A):fair a*ExposureEntropy.tilt a.val.card (vacancy B A a.val).card u=(siteLaw p).real (atom a):=by rw [←pu];exact tilted a p
  simp_rw [atom_eq]
  simpa only [Finset.coe_univ,Set.preimage_univ,probReal_univ] using mass_sum (Finset.univ:Finset (Leaf B A)) p

theorem hellinger {B A:Finset Site}(S:Finset (Leaf B A))(p:Icc (0:ℝ) 1)
    (small:|2*(p:ℝ)-1|≤1/2):
    let E:=(reading B A) ⁻¹' (S:Set (Leaf B A))
    (Real.sqrt ((siteLaw p).real E)-Real.sqrt ((siteLaw critical).real E))^2 ≤
      2*(2*(p:ℝ)-1)^2*(∑a:Leaf B A,fair a*(a.val.card:ℝ)):=by
  dsimp only
  have bound:=ExposureEntropy.record_hellinger (fun a:Leaf B A=>fair a) (fun _=>measureReal_nonneg)
    (fun a=>a.val.card) (fun a=>(vacancy B A a.val).card) (score_normalization B A) S small
  simp_rw [tilted] at bound
  rw [mass_sum] at bound
  simpa only [fair,mass_sum] using bound

theorem expected_explored {B A:Finset Site}:
    ∑a:Leaf B A,fair a*(a.val.card:ℝ)=∫ω, ((reached B A ω).card:ℝ) ∂siteLaw critical:=by
  let L:=Leaf B A
  let g(a:L):Config→ℝ:=(atom a).indicator (fun _=> (a.val.card:ℝ))
  have gI(a:L):Integrable (g a) (siteLaw critical):=(integrable_const _).indicator (measurable_atom a)
  have intg(a:L):∫ω,g a ω ∂siteLaw critical=fair a*(a.val.card:ℝ):=by
    rw [show g a=(atom a).indicator (fun _:Config=> (a.val.card:ℝ)) from rfl,integral_indicator (measurable_atom a),
        setIntegral_const,smul_eq_mul,fair]
  have sumg(ω:Config):∑a:L,g a ω=((reached B A ω).card:ℝ):=by
    rw [Finset.sum_eq_single (reading B A ω)]
    · rw [show g (reading B A ω)=(atom (reading B A ω)).indicator (fun _:Config=>((reached B A ω).card:ℝ)) from rfl,Set.indicator_of_mem (show ω∈atom (reading B A ω) from rfl)]
    · intro a _ ne
      apply Set.indicator_of_notMem
      intro got;apply ne;apply Subtype.ext;exact (show reached B A ω=a.val from got).symm
    · simp
  calc _=∑a:L,∫ω,g a ω ∂siteLaw critical:=Finset.sum_congr rfl (fun a _=>(intg a).symm)
       _=∫ω,∑a:L,g a ω ∂siteLaw critical:=(integral_finsetSum _ (fun a _=>gI a)).symm
       _=_:=integral_congr_ae (Filter.Eventually.of_forall sumg)

#print axioms score_normalization
#print axioms hellinger
#print axioms expected_explored
end KiwiLean.R404.Triangular.BoardExposure