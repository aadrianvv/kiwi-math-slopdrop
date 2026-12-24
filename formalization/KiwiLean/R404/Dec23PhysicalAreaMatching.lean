import KiwiLean.R404.Dec23MatchedAreaCoupling
import KiwiLean.R404.Dec23VisibleAreaEnsemble

/-! A true finite ensemble match compares the supports and their normalized
Dirac measures, not the numerical occupation that is to be proved convergent.
The labels, their number, and the stabilization time may depend on the sample.
The continuum restriction is only regularity of the specific levels tested. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Finset Real MeasureTheory Metric TopologicalSpace UnmarkedArea
open scoped ENNReal NNReal Topology Classical BigOperators

variable {Y:Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
variable {C:Y→NonemptyCompacts (ℝ×ℝ)} {z:Y→ℝ×ℝ} {w b A:Y→ℝ}
variable {lo hi:ℕ→ℝ≥0} {l h:ℝ≥0}

def visibleSet (ω:Config) (center:Site) (t m:ℕ):Finset (Set Site):=
  visibleComponents ω (reservoirCore center t) (3*t) m

def visibleGeometry {ω:Config} {center:Site} {t m:ℕ} (H:visibleSet ω center t m):
    Finset Site:=(visibleComponent_genuinely_finite H.property).1.toFinset

theorem visibleGeometry_nonempty {ω:Config} {center:Site} {t m:ℕ} (H:visibleSet ω center t m):
    (visibleGeometry H).Nonempty:=by
  obtain ⟨x,hx⟩:=(visibleComponent_genuinely_finite H.property).2
  exact ⟨x,(visibleComponent_genuinely_finite H.property).1.mem_toFinset.mpr hx⟩

/-- All six equalities identify literal geometry and measure. In particular
there is no distributional or aggregate identity in this predicate. -/
def IsTrueAreaPart (P:MatchedPart C z w b A lo hi l h) (i:ℕ)
    (R:ℝ) (center:Site) (n t m:ℕ) {ω:Config} (H:visibleSet ω center t m):Prop:=
  C (P.position i)=areaFiniteSupport R (visibleGeometry H) (visibleGeometry_nonempty H) ∧
  P.areas i=areaClusterMeasure R (n:ℝ≥0)⁻¹ (visibleGeometry H) ∧
  z (P.position i)=areaPoint R center ∧ w (P.position i)=((t/20:ℕ):ℝ)/R ∧
  b (P.position i)=((3*t:ℕ):ℝ)/R ∧ A (P.position i)=(m:ℝ)/R

theorem trueAreaPart_reads (P:MatchedPart C z w b A lo hi l h) (i:ℕ)
    (R:ℝ) (center:Site) (n t m u v:ℕ) {ω:Config} (H:visibleSet ω center t m)
    (lower:lo i=(u:ℝ≥0)*(n:ℝ≥0)⁻¹) (upper:hi i=(v:ℝ≥0)*(n:ℝ≥0)⁻¹)
    (truePart:IsTrueAreaPart P i R center n t m H):
    P.siteMass i=actualComponentArea R center n t m u v H.val:=by
  obtain ⟨support,area,anchor,cell,inner,outer⟩:=truePart
  obtain ⟨fin,present⟩:=visibleComponent_genuinely_finite H.property
  unfold MatchedPart.siteMass
  rw [lower,upper,area]
  unfold actualComponentArea
  rw [dif_pos fin,dif_pos present]
  unfold gridComponentArea
  congr 1
  unfold hardSpatialWindow actualGridWindow
  rw [support,anchor,cell,inner,outer]

/-- From a bijection of *real visible components*, true Dirac measures
and support convergence we recover the samplewise occupation matching.
Its scalar lattice identity is a theorem, not an external input. -/
theorem match_visible_occupations (center:Site) (size t m u v:ℕ→ℕ)
    (ω:ℕ→Config) (good:∀ᶠ i:ℕ in atTop,0<size i ∧ size i≤u i ∧ v i≤2*size i)
    (lower:∀i,lo i=(u i:ℝ≥0)*(size i:ℝ≥0)⁻¹) (upper:∀i,hi i=(v i:ℝ≥0)*(size i:ℝ≥0)⁻¹)
    (count:ℕ) (parts:Fin count→MatchedPart C z w b A lo hi l h)
    (matching:∀ᶠ i:ℕ in atTop,∃e:Fin count ≃ ↥(visibleSet (ω i) center (t i) (m i)),
      ∀k,IsTrueAreaPart (parts k) i (volumeRadius (size i)) center (size i) (t i) (m i) (e k))
    (ν:ℝ):
    MatchesOccupation C z w b A lo hi l h
      (fun i=>cellAverage ((size i:ℝ)^(5/91:ℝ)) (reservoirCore center (t i))
        (trimmedMacroMass (size i) (m i) (t i) (u i) (v i)) (ω i))
      (ν*∑k:Fin count,((parts k).limitMass:ℝ))
      (fun i=>(volumeRadius (size i))^2/((reservoirCore center (t i)).card:ℝ)) ν:=by
  refine ⟨count,parts,?_,rfl⟩
  filter_upwards [good,matching] with i ⟨sp,low,hi'⟩ ⟨e,phys⟩
  rw [trimmed_area_eq_visible_ensemble _ _ sp _ _ _ _ low hi']
  congr 1
  let S:=visibleSet (ω i) center (t i) (m i)
  let f:=fun s:Set Site=>(actualComponentArea (volumeRadius (size i)) center (size i) (t i) (m i) (u i) (v i) s:ℝ)
  change ∑s∈S,f s=∑k:Fin count,((parts k).siteMass i:ℝ)
  calc _ = ∑s:S,f s:=(Finset.sum_attach S f).symm
       _ = ∑k:Fin count,f (e k):=(e.sum_comp (fun s:S=>f s)).symm
       _ = _:=Finset.sum_congr rfl fun k _=>by rw [trueAreaPart_reads (parts k) i _ _ _ _ _ _ _ (e k) (lower i) (upper i) (phys k)]

#print axioms trueAreaPart_reads
#print axioms match_visible_occupations
end KiwiLean.R404.Triangular.RecordCross
end
