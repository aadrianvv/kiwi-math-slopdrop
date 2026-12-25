import KiwiLean.R404.Dec25CorridorFaceDistribution
import KiwiLean.R404.Dec25CorridorCornerSandwich
import KiwiLean.R404.Dec25CorridorDiskRadialCore

/-! No assumption about moving observations, area, marked clocks, or
probability normalization is needed for the rank-7 ring conditioners.
The sole stochastic input below is the fixed ordinary four-arm
indicator on the same unpainted critical coupling, with physical
nearest-neighbor face contacts (not a conditioned observation). -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
open Set Filter MeasureTheory Rim Clock
open KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R398.Arm (critical)
open KiwiLean.R404.GPSRoom
open scoped Topology Classical

theorem moving_ranked_from_face {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsFiniteMeasure μ]
    (charts:DomainCharts)(g:ℕ→Ω→Config)(law:∀n,MeasurePreserving (g n) μ (siteLaw critical))
    (R:ℕ→ℝ)(rp:∀n,0 < R n)(inf:Tendsto R atTop atTop)(a b:ℕ→Site)
    (C:ℕ)(close:∀n,latticeDist (a n) (b n)≤C)
    {ρ η:ℝ}(ip:0 < η)(wide:2*η < ρ)(F:ℝ→ℝ→ℝ)(reg:ContinuousAt (fun z:ℝ×ℝ=>F z.1 z.2) (ρ,η))
    (fixed:∀u i:ℝ,0 < i → 2*i < u → eventCauchy μ (placedFace g R a u i))
    (limit:∀u i:ℝ,0 < i → 2*i < u → Tendsto (fun n=>(siteLaw critical).real (faceDisk (u*R n) ⌊i*R n⌋₊)) atTop (𝓝 (F u i))):
    eventCauchy μ (fun n=>g n ⁻¹' ((shiftConfig (b n))⁻¹'radial (ρ*R n) ⌊η*R n⌋₊)):=by
  apply eventCauchy_from_arm_brackets μ
  intro ε pos
  have one: Tendsto (fun z:ℝ=>F (ρ-z) (η+z)) (𝓝 0) (𝓝 (F ρ η)):=by
    have arg:Tendsto (fun z:ℝ=>(ρ-z,η+z)) (𝓝 0) (𝓝 (ρ,η)):=by
      simpa using (by fun_prop : ContinuousAt (fun z:ℝ=>(ρ-z,η+z)) 0).tendsto
    exact reg.tendsto.comp arg
  have two: Tendsto (fun z:ℝ=>F (ρ+z) (η-z)) (𝓝 0) (𝓝 (F ρ η)):=by
    have arg:Tendsto (fun z:ℝ=>(ρ+z,η-z)) (𝓝 0) (𝓝 (ρ,η)):=by
      simpa using (by fun_prop : ContinuousAt (fun z:ℝ=>(ρ+z,η-z)) 0).tendsto
    exact reg.tendsto.comp arg
  have continuous:∀ᶠ z in 𝓝[>]0,F (ρ-z) (η+z)-F (ρ+z) (η-z) < ε:=
    ((one.sub two).eventually_lt_const (show F ρ η-F ρ η < ε by linarith)).filter_mono nhdsWithin_le_nhds
  have small:∀ᶠ z in 𝓝[>] (0:ℝ),z < min η ((ρ-2*η)/4):=
    (eventually_lt_nhds (show (0:ℝ) < min η ((ρ-2*η)/4) by rw [lt_min_iff];constructor<;>linarith)).filter_mono nhdsWithin_le_nhds
  have positive : ∀ᶠ z:ℝ in 𝓝[>]0,0 < z := self_mem_nhdsWithin
  obtain ⟨d,pd,sm,approach⟩:=Filter.Eventually.exists (Filter.Eventually.and positive (Filter.Eventually.and small continuous))
  obtain ⟨d1,d2⟩:=lt_min_iff.mp sm
  let L:=placedFace g R a (ρ+d) (η-d)
  let U:=placedFace g R a (ρ-d) (η+d)
  let A:=fun n=>g n ⁻¹' ((shiftConfig (b n))⁻¹'radial (ρ*R n) ⌊η*R n⌋₊)
  have fL:=fixed (ρ+d) (η-d) (by linarith) (by linarith)
  have LL: Tendsto (fun n=>μ.real (L n)) atTop (𝓝 (F (ρ+d) (η-d))):=
    (limit _ _ (by linarith) (by linarith)).congr (fun n=>(face_mass_translation g law R a _ _ n).symm)
  have UU: Tendsto (fun n=>μ.real (U n)) atTop (𝓝 (F (ρ-d) (η+d))):=
    (limit _ _ (by linarith) (by linarith)).congr (fun n=>(face_mass_translation g law R a _ _ n).symm)
  have pos2:0 < ε/2:=half_pos pos
  have low:=face_slide charts R rp inf (i:=η-d) (j:=η) (v:=ρ) (u:=ρ+d)
    (by linarith) (by linarith) wide (by linarith) a b C close pos2
  have high:=face_slide charts R rp inf (i:=η) (j:=η+d) (v:=ρ-d) (u:=ρ)
    ip (by linarith) (by linarith) (by linarith) b a C (fun n=>by rw [latticeDist_comm];exact close n) pos2
  let OK(n:ℕ)(E:Set Ω):Prop:=MeasurableSet (L n) ∧ MeasurableSet E ∧ μ.real E≤ε ∧ L n⊆A n∪E ∧ A n⊆U n∪E
  have all:∀ᶠ n in atTop,∃ E,OK n E:=by
    filter_upwards [low,high] with n l h
    obtain ⟨EL,ml,pl,left⟩:=l
    obtain ⟨EU,mu,pu,right⟩:=h
    refine ⟨g n ⁻¹' (EL∪EU),(law n).measurable ((measurePreserving_shiftConfig critical (a n)).measurable (face_measurable ..)),
      (law n).measurable (ml.union mu),?_,?_,?_⟩
    · rw [(law n).measureReal_preimage (ml.union mu).nullMeasurableSet]
      exact (measureReal_union_le ..).trans (by linarith only [pl,pu])
    · intro x hit
      rcases left (a:=g n x) (Or.inl hit) with good|bad
      · exact Or.inl good.2
      exact Or.inr (Or.inl bad)
    intro x hit
    rcases right (a:=g n x) (Or.inr hit) with good|bad
    · exact Or.inl good.1
    exact Or.inr (Or.inr bad)
  refine ⟨L,U,fun n=>Classical.epsilon (OK n),F (ρ+d) (η-d),F (ρ-d) (η+d),fL,approach,LL,UU,?_⟩
  exact all.mono fun _ ex=>Classical.epsilon_spec ex

theorem physical_rings_from_face_tests {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsFiniteMeasure μ]
    (charts:DomainCharts)(g:ℕ→Ω→Config)(law:∀n,MeasurePreserving (g n) μ (siteLaw critical))
    (R:ℕ→ℝ)(rp:∀n,0 < R n)(inf:Tendsto R atTop atTop)
    (fixed:∀z:ℝ×ℝ,∀u i:ℝ,0 < i → 2*i < u →
      eventCauchy μ (placedFace g R (fun n=>latticeFloorSite (R n) z) u i)):
    ∃ B:Set ℝ,B.Countable ∧ ∀ρ∉B,∃ E:Set ℝ,E.Countable ∧ ∀η∉E,0 < η → 2*η < ρ →
      ∀γ:ℝ,0≤γ→∀(k:ℕ)(y:Fin k→ℝ×ℝ),
        eventCauchy μ (fun n=>g n ⁻¹' Rim.rings (ρ*R n) ⌊η*R n⌋₊
          (Finset.univ.image (fun i=>latticeFloorSite (⌊γ*R n⌋₊+1:ℝ) (y i)))):=by
  obtain ⟨F,cf,B,hB,outer⟩:=face_distribution μ charts g law R rp inf (fixed 0)
  refine ⟨B,hB,fun ρ rr=>?_⟩
  obtain ⟨E,hE,ins⟩:=outer ρ rr
  refine ⟨E,hE,fun η ei ip wide γ gp k y=>?_⟩
  let a(i:Fin k)(n:ℕ):Site:=latticeFloorSite (R n) (γ • y i)
  let b(i:Fin k)(n:ℕ):Site:=latticeFloorSite (⌊γ*R n⌋₊+1:ℝ) (y i)
  have near(j:Fin k)(n:ℕ):latticeDist (a j n) (b j n)≤⌈‖y j‖+1⌉₊:=by
    rw [latticeDist_comm]
    have h:=(rounded_center_slip γ (R n) gp (rp n).le (y j)).trans (Nat.le_ceil (‖y j‖+1))
    exact (Nat.cast_le (α:=ℝ)).mp h
  have each (j:Fin k):eventCauchy μ (fun n=>g n ⁻¹' ((shiftConfig (b j n))⁻¹'radial (ρ*R n) ⌊η*R n⌋₊)):=
    moving_ranked_from_face μ charts g law R rp inf (a j) (b j) _ (near j) ip wide F (ins η ei ip wide) (fixed _) cf
  have all:=eventCauchy_formula μ _ each (fun f=>∀i:Fin k,f i=true)
  convert all using 1
  funext n
  ext ω
  simp [Rim.rings,b]

#print axioms moving_ranked_from_face
#print axioms physical_rings_from_face_tests
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
end


