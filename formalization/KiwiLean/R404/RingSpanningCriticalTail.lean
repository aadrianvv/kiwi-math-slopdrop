import KiwiLean.R404.RingSpanningComponents
import KiwiLean.R398.Dec23CriticalColorReversal
/-! # The uniform multiplicity tail for the *two actual colors* of one sample -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel
open Set MeasureTheory KiwiLean.R404 KiwiLean.R404.Triangular
open scoped Classical
theorem spanningPieces_card_cap (V E F S:Set Site) (fin:V.Finite):
    (spanningPieces V E F S fin).card≤fin.toFinset.card:=
  (Finset.card_filter_le ..).trans Finset.card_image_le
theorem spanningPieces_count_reads (V E F:Set Site) (fin:V.Finite) (k:ℕ) :
    ReadsColors V {ω|k≤(spanningPieces V E F (openSites ω) fin).card}:=by
  intro ω ν he
  have eq:openSites ω∩V=openSites ν∩V:=by
    ext x;by_cases hx:x∈V
    · simp [openSites,hx,he hx]
    · simp [hx]
  simp only [spanningPieces,mem_ofPred_eq,eq]
theorem spanning_two_critical_tails {V E F:Set Site} (fin:V.Finite) {q:ℝ}
    (cap:(siteLaw critical).real (roomPortCross V E F)≤q) (k:ℕ) :
    (siteLaw critical).real {ω|k≤(spanningPieces V E F (openSites ω) fin).card}≤q^k ∧
    (siteLaw critical).real {ω|k≤(spanningPieces V E F (openSites (flipColors ω)) fin).card}≤q^k:=by
  let G:Set Config:={ω|k≤(spanningPieces V E F (openSites ω) fin).card}
  have gp:(siteLaw critical).real G≤q^k:=(spanning_count_BK critical V E F fin k).trans
    (pow_le_pow_left₀ measureReal_nonneg cap k)
  have mp:MeasurePreserving flipColors (siteLaw critical) (siteLaw critical):=
    ⟨measurable_flipColors,criticalLaw_map_flip⟩
  have gm:MeasurableSet G:=(spanningPieces_count_reads V E F fin k).measurableSet fin
  refine ⟨gp,?_⟩
  change (siteLaw critical).real (flipColors ⁻¹' G)≤q^k
  rw [mp.measureReal_preimage gm.nullMeasurableSet]
  exact gp
#print axioms spanning_two_critical_tails
end KiwiLean.R398.Arm.Transform.Stop.Peel
