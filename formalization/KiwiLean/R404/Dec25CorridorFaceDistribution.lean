import KiwiLean.R404.Dec25CorridorFaceSlide
import KiwiLean.R404.Dec25CorridorAnnularMass
import KiwiLean.R404.Dec25CorridorStrictRadiation

/-! No second convergence assumption, extension convention, or continuity
in either radius is attached to the ordinary fixed face-arm input. Its
probabilities converge by the Cauchy criterion on ONE coupled experiment.
Strict nesting comes from finite-mesh comparisons with a disappearing
unconditioned corner error; the two-radius surface is automatically
continuous off the stated iterated countable exceptional sets. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
open Set Filter MeasureTheory Rim Clock
open KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R398.Arm (critical)
open KiwiLean.R404.GPSRoom
open scoped Topology Classical

def placedFace {Ω:Type*}(g:ℕ→Ω→Config)(R:ℕ→ℝ)(c:ℕ→Site)(u i:ℝ)(n:ℕ):Set Ω:=
  g n ⁻¹' ((shiftConfig (c n)) ⁻¹' faceDisk (u*R n) ⌊i*R n⌋₊)

theorem face_mass_translation {Ω:Type*}[MeasurableSpace Ω]{μ:Measure Ω}
    (g:ℕ→Ω→Config)(law:∀n,MeasurePreserving (g n) μ (siteLaw critical))(R:ℕ→ℝ)
    (a:ℕ→Site)(u i:ℝ)(n:ℕ):
    μ.real (placedFace g R a u i n)=(siteLaw critical).real (faceDisk (u*R n) ⌊i*R n⌋₊):=by
  have P:MeasurePreserving (shiftConfig (a n) ∘ g n) μ (siteLaw critical):=
    (measurePreserving_shiftConfig critical (a n)).comp (law n)
  exact P.measureReal_preimage (face_measurable ..).nullMeasurableSet

theorem face_distribution {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsFiniteMeasure μ]
    (charts:DomainCharts)(g:ℕ→Ω→Config)(law:∀n,MeasurePreserving (g n) μ (siteLaw critical))
    (R:ℕ→ℝ)(rp:∀n,0 < R n)(inf:Tendsto R atTop atTop)
    (fixed:∀u i:ℝ,0 < i → 2*i < u → eventCauchy μ (placedFace g R (fun n=>latticeFloorSite (R n) 0) u i)):
    ∃F:ℝ→ℝ→ℝ,
      (∀u i,0 < i → 2*i < u → Tendsto (fun n=>(siteLaw critical).real (faceDisk (u*R n) ⌊i*R n⌋₊)) atTop (𝓝 (F u i))) ∧
      ∃B:Set ℝ,B.Countable ∧ ∀ρ∉B,∃ E:Set ℝ,E.Countable ∧ ∀η∉E,0 < η → 2*η < ρ →
        ContinuousAt (fun z:ℝ×ℝ=>F z.1 z.2) (ρ,η):=by
  have ex (u i:ℝ):∃f:ℝ,0 < i → 2*i < u →
      Tendsto (fun n=>(siteLaw critical).real (faceDisk (u*R n) ⌊i*R n⌋₊)) atTop (𝓝 f):=by
    by_cases ok:0 < i ∧ 2*i < u
    · obtain ⟨f,h⟩:=eventCauchy_has_mass μ (fixed u i ok.1 ok.2)
      exact ⟨f,fun _ _=>h.congr (face_mass_translation g law R _ u i)⟩
    exact ⟨0,fun ip gap=>(ok ⟨ip,gap⟩).elim⟩
  choose F cf using ex
  have bounds(u i:ℝ)(ip:0 < i)(g:2*i < u):0≤F u i ∧ F u i≤1:=
    ⟨ge_of_tendsto' (cf u i ip g) (fun _=>measureReal_nonneg),
     le_of_tendsto' (cf u i ip g) (fun _=>measureReal_le_one)⟩
  have nested (u i v j:ℝ)(ip:0 < i)(wide:2*j < v)(vu:v < u)(ij:i < j):F u i≤F v j:=by
    by_contra! notle
    let δ:ℝ:=(F u i-F v j)/2
    have ep:0 < δ:=by dsimp [δ];linarith only [notle]
    have sm:=face_slide charts R rp inf ip ij wide vu (fun _=>0) (fun _=>0) 0 (fun _=>by rw [latticeDist_self]) ep
    have h:∀ᶠ n in atTop,(siteLaw critical).real (faceDisk (u*R n) ⌊i*R n⌋₊)
        ≤ (siteLaw critical).real (faceDisk (v*R n) ⌊j*R n⌋₊)+δ:=by
      filter_upwards [sm] with n good
      obtain ⟨E,_,price,fit⟩:=good
      have zero (w:Config):shiftConfig 0 w=w:=by funext x;simp [shiftConfig]
      have sub:faceDisk (u*R n) ⌊i*R n⌋₊ ⊆ faceDisk (v*R n) ⌊j*R n⌋₊∪E:=by
        intro w hit
        have hx: shiftConfig 0 w ∈ faceDisk (u*R n) ⌊i*R n⌋₊ ∪ Rim.radial (u*R n) ⌊i*R n⌋₊ := by rw [zero]; exact Or.inl hit
        have h:=fit (a:=w) hx
        rcases h with yes|bad
        · left
          have t : shiftConfig (0:Site) w ∈ faceDisk (v*R n) ⌊j*R n⌋₊ := yes.1
          rwa [zero] at t
        exact Or.inr bad
      exact (measureReal_mono sub).trans ((measureReal_union_le ..).trans (add_le_add le_rfl price))
    have fin:=le_of_tendsto_of_tendsto (cf u i ip (by linarith)) ((cf v j (ip.trans ij) wide).add_const δ) h
    dsimp [δ] at fin
    linarith only [notle,fin]
  obtain ⟨B,hB,good⟩:=regular_strict_annuli (I:=Unit) (fun _=>F) (fun _=>bounds) (fun _=>nested)
  refine ⟨F,cf,B,hB,fun ρ rr=>?_⟩
  obtain ⟨E,hE,ins⟩:=good ρ rr
  exact ⟨E,hE,fun η ei ip wide=>ins η ei ip wide ()⟩

#print axioms face_mass_translation
#print axioms face_distribution
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
end
