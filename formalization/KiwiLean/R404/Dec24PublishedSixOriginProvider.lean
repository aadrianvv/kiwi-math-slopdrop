import KiwiLean.R404.Dec24NolinWordTranslation
import KiwiLean.R404.Dec24PublishedNolinWindows
import KiwiLean.R404.Dec24CriticalSixUnitAnnulus
import KiwiLean.R404.Dec24DiskBoundaryCoasts
/-! Final physical shortcut input from the ordinary references alone.
The near-critical comparison is allowed its own constant AND parameter
neighbourhood for each of the 62 polychromatic words, at the origin only.
Camia--Newman, *Two-Dimensional Critical Percolation: The Full Scaling Limit* (arXiv:math/0605035, p.25), Lemma 6.1 proof (11) is required only with outer Euclidean radius
one and center zero. The disk-normalizer prior uses the physical hexagon
circles of Du--Gao--Li--Zhuang, not an equality of distinct clock domains. -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms
open Set Filter MeasureTheory Clock
open scoped ENNReal Topology
def PublishedSixWordsAtOrigin (ε:ℝ) (free:Bool) : Prop :=
  ∀ s:WordSet,∃ v K:ℝ,0<v ∧ 0≤K ∧ ∀ (p:Bias) (r t:ℕ),
    |(p:ℝ)-1/2|<v → (1 ≤ r) → (r + 1 < t) → embeddedWindow p (nolinLength ε) t →
    (siteLaw p).real (cyclicArmEvent free 0 r t s.val) ≤
      K*(siteLaw KiwiLean.R398.Arm.critical).real (cyclicArmEvent free 0 r t s.val)

theorem PublishedNolin.of_origin_words {ε q g η:ℝ} {free:Bool}
    (P:PublishedStrips ε q g η) (W:PublishedSixWordsAtOrigin ε free) :
    ∃ K:ℝ,PublishedNolin ε K q g η := by
  classical
  let : Fintype WordSet:=Fintype.ofFinite _
  let word:Fin 6→Bool:=fun i=>decide (i=0)
  have both:polyWord word:=⟨⟨0,by decide⟩,⟨1,by decide⟩⟩
  let : Nonempty WordSet:=⟨⟨word,both⟩⟩
  choose v K vp kp hw using W
  let e:=Finset.univ.inf' (Finset.univ_nonempty: (Finset.univ:Finset WordSet).Nonempty) v
  have ep:0<e:=(Finset.lt_inf'_iff _).mpr fun i _=>vp i
  have sub (s:WordSet):e≤v s:=Finset.inf'_le v (Finset.mem_univ s)
  obtain ⟨B,hB,all⟩:=uniform_cyclic_comparison_from_origin (nolinLength ε) free
    (fun p:Bias=>|(p:ℝ)-1/2|<e) (fun s=>⟨K s,kp s,fun p r t hp=>hw s p r t (hp.trans_le (sub s))⟩)
  refine ⟨B,{toPublishedStrips:=P,positive_K:=hB,comp:=?_}⟩
  exact ⟨e,ep,free,fun p hp c r t=>all p c r t hp⟩

theorem multipoint_shortcuts_from_ordinary_sources {ι:Type*} {z:ι→PhysicalPlane}{o:ι}
    {lam c q g η ε C β C₀:ℝ} {free:Bool} {D:ℝ→Set Site}
    (f:NearCriticalMultipointPath z o lam)
    (P:PublishedStrips ε q g η) (W:PublishedSixWordsAtOrigin ε free)
    (cp:0≤C) (bp:0<β)
    (unit:∀a:ℝ,0<a→a<1→∀ᶠ R:ℝ in atTop,
     (siteLaw KiwiLean.R398.Arm.critical).real (mixedRound R (scaledEquilateral R 0) a 1) ≤ C*a^(2+β))
    (cpref:0<c)(circles:∀ᶠ R in atTop,Clock.BoundaryCircle (D R) R C₀)
    (sharp:Sharp (fun R=>annularWeight (D R)) c) :
    ∃ b B,0<b ∧ b≤1 ∧ 0≤B ∧ ShortcutUnitPublishedInputs f.p b B β := by
  obtain ⟨K,H⟩:=PublishedNolin.of_origin_words P W
  exact multipoint_shortcut_inputs f H cp bp (six_at_unit_disk unit)
    (center_from_physical_annuli (disk_domains_of_boundary_circles circles) cpref sharp)
#print axioms PublishedNolin.of_origin_words
#print axioms multipoint_shortcuts_from_ordinary_sources
end KiwiLean.R404.Triangular.OrdinaryArms
