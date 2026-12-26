import KiwiLean.R404.Dec26RegularMeshScale
import KiwiLean.R404.Dec26FiniteCriticalJointPrices
import KiwiLean.R404.Dec25CorridorMovingRoom

/-! No homothetic covariance or convergence of translated microscopic
**joint** laws. The translated comparison prices are only individual
real numbers. One may choose a new coupled reference read for each
pair of bracketing rational scales, e.g. to avoid an aperture atom. -/
noncomputable section
namespace KiwiLean.R404.GPSRoom
open MeasureTheory Set Filter
open scoped Topology Classical
variable {Ω:Type*} [MeasurableSpace Ω]

theorem regular_dilation_reads {J:Type*}[Countable J]
    (μ:Measure Ω)[IsFiniteMeasure μ](A:ℝ→J→ℕ→Set Ω)
    (eligible:J→ℝ→Prop)(p:J→ℚ→ℝ)(mp:∀j,Monotone (p j))(bound:∀j r,p j r≤1)
    {lo hi:ℝ}(bounds:lo<hi)
    (localReads:∀s∈Ioo lo hi,∀j,eligible j s→∃ρ:ℝ,0<ρ ∧
      ∀ a b:ℚ,s-ρ<a→(a:ℝ)<s→s<b→(b:ℝ)<s+ρ→
      ∃ (L U B:ℕ→Set Ω),eventCauchy μ B ∧
        Tendsto (fun n=>μ.real (L n)) atTop (𝓝 (p j a)) ∧
        Tendsto (fun n=>μ.real (U n)) atTop (𝓝 (p j b)) ∧
        ∀ᶠ n in atTop,MeasurableSet (L n) ∧ L n⊆A s j n ∧ L n⊆B n ∧ A s j n⊆U n ∧ B n⊆U n):
    ∃s∈Ioo lo hi,∀j,eligible j s→eventCauchy μ (A s j):=by
  obtain ⟨s,hs,reg⟩:=simultaneous_regular_scales p mp bound bounds
  refine ⟨s,hs,?_⟩
  intro j hj
  obtain ⟨ρ,rp,local'⟩:=localReads s hs j hj
  apply eventCauchy_approx μ
  intro ε ep
  obtain ⟨a,b,la,as',sb,ub,sm⟩:=reg j ε ep ρ rp
  obtain ⟨L,U,B,ref,lp,up,fit⟩:=local' a b la as' sb ub
  refine ⟨B,ref,?_⟩
  filter_upwards [fit,(up.sub lp).eventually_lt_const sm] with n info small
  exact (two_rooms_bound μ info.1 info.2.1 info.2.2.1 info.2.2.2.1 info.2.2.2.2).trans small.le

theorem finite_price_of_one_dilation {Ξ I:Type*} [MeasurableSpace Ξ][Fintype I]
    (μ:Measure Ω)[IsFiniteMeasure μ](ν:Measure Ξ)(F:ℕ→Ω→Ξ)
    (mp:∀n,MeasurePreserving (F n) μ ν)(E:I→ℕ→Set Ξ)(meas:∀i n,MeasurableSet (E i n))
    {s:ℝ}(sp:0<s)(one:s≤1)
    (reads:∀i,eventCauchy μ (fun n:ℕ=>F n ⁻¹' E i ⌊s*(n:ℝ)⌋₊))
    (accept:(I→Bool)→Prop):
    ∃p:ℝ,Tendsto (fun n=>ν.real {x|accept (fun i=>decide (x∈E i n))}) atTop (𝓝 p):=by
  obtain ⟨p,hp⟩:=finite_prices_from_common_coupling μ ν F mp
    (fun i (n:ℕ)=>E i ⌊s*(n:ℝ)⌋₊) (fun i n=>meas i _) reads accept
  exact ⟨p,from_one_dilation _ sp one hp⟩

#print axioms regular_dilation_reads
#print axioms finite_price_of_one_dilation
end KiwiLean.R404.GPSRoom
end
