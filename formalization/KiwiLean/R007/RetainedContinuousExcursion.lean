import KiwiLean.R007.OrdinaryToRetainedLocalEvent
import KiwiLean.P4a.WindowGrid
/-! An all-time excursion of a genuine continuous version is a local Borel
price even when its construction used a modification of the global process.
Only countably many supported physical loadings need to be exhibited. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal

theorem retained_local_excursion {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    {J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P}(law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P):
    ∃C:ℝ,0≤C ∧ ∀{ι:Type}[Countable ι](w:PriceWindow ι ℚ)(B:ℝ→Ω→ℝ)(c:ℝ),
    (∀z,Continuous (fun t=>B t z))→(∀q:ℚ,⇑(J (w.u q))=ᵐ[P] B (grid 1 q))→
    let E:={z:Ω|∃t∈Icc (0:ℝ) 1,c<abs (B t z)}
    (P.restrict (w.accept J)).real E≤P.real (w.accept J)*C*Real.sqrt (P.real E):=by
  obtain ⟨C,c0,S⟩:=retained_local_white_event law
  refine ⟨C,c0,?_⟩;intro ι _ w B c cont rep E
  let F:=fun y:ℚ→ℝ=>∃ q:ℚ,c<abs (y q)
  have fm:MeasurableSet {y|F y}:=by
    simp only [F,ofPred_exists]
    exact MeasurableSet.iUnion fun q=>measurableSet_lt measurable_const (show Measurable (fun y:ℚ→ℝ=>abs (y q)) by fun_prop)
  let X:={z:Ω|F (fun q=>J (w.u q) z)}
  have same:X=ᵐ[P] E:=by
    filter_upwards [ae_all_iff.mpr rep] with z eq
    apply propext
    change (∃q:ℚ,c<abs (J (w.u q) z)) ↔ ∃t∈Icc (0:ℝ) 1,c<abs (B t z)
    constructor
    · rintro ⟨q,h⟩
      exact ⟨grid 1 q,grid_mem zero_le_one q,(eq q) ▸ h⟩
    · rintro ⟨t,ht,inside⟩
      by_contra! h
      have U:=((grid_test zero_le_one (Y:=fun y=>abs (B y z)-c) ((cont z).abs.sub continuous_const)).mp
        (fun q=>sub_nonpos.mpr ((eq q) ▸ h q))) t ht
      exact (not_le_of_gt inside) (sub_nonpos.mp U)
  have raw:=S w {y|F y} fm
  change (P.restrict (w.accept J)).real X≤P.real (w.accept J)*C*Real.sqrt (P.real X) at raw
  rwa [measureReal_congr (ae_restrict_of_ae same),measureReal_congr same] at raw
#print axioms retained_local_excursion
end KiwiLean.R007.Gaussian
