import KiwiLean.R404.Dec26RegularMeshScale
import Mathlib.MeasureTheory.Measure.Real

/-! Locally available physical probabilities need no arbitrary completion
when a putative aperture becomes negative, or exceeds the separated-
terminal regime. Extend the *rational* marginal spectrum monotonically
from just its eligible points before choosing a common real dilation. -/
noncomputable section
namespace KiwiLean.R404.GPSRoom
open MeasureTheory Set Filter
open scoped Topology

theorem extend_marginals {α:Type*}[Preorder α](S:Set α)(p:S→ℝ)
    (nn:∀x,0≤p x)(bd:∀x,p x≤1)(mono:Monotone p):
    ∃P:α→ℝ,Monotone P ∧ (∀x,0≤P x ∧ P x≤1) ∧ ∀x:S,P x=p x:=by
  let L (a:α):Set ℝ:={0}∪{v|∃x:S,x.val≤a ∧ p x=v}
  have nz(a:α):(L a).Nonempty:=⟨0,Or.inl rfl⟩
  have up(a:α):∀x∈L a,x≤1:=by
    rintro x (h|⟨i,_,rfl⟩)
    · have h':x=0:=h;rw [h'];exact zero_le_one
    exact bd i
  have bounded(a:α):BddAbove (L a):=⟨1,up a⟩
  refine ⟨fun a=>sSup (L a),?_,?_,?_⟩
  · intro a b ab
    apply csSup_le_csSup (bounded b) (nz a)
    rintro x (h|⟨i,ia,rfl⟩)
    · exact Or.inl h
    exact Or.inr ⟨i,ia.trans ab,rfl⟩
  · intro a;exact ⟨le_csSup (bounded a) (Or.inl rfl),csSup_le (nz a) (up a)⟩
  intro i
  apply le_antisymm
  · apply csSup_le (nz i.val)
    rintro x (h|⟨j,ji,rfl⟩)
    · have h':x=0:=h;rw [h'];exact nn i
    exact mono ji
  exact le_csSup (bounded i.val) (Or.inr ⟨i,le_rfl,rfl⟩)

theorem rational_lattice_prices {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ]
    (good:Set ℚ)(A:good→ℕ→Set Ω)
    (conv:∀r,∃p:ℝ,Tendsto (fun n=>μ.real (A r n)) atTop (𝓝 p))
    (nested:∀r s:good,r.val<s.val→∀ᶠ n in atTop,A r n⊆A s n):
    ∃P:ℚ→ℝ,Monotone P ∧ (∀x,0≤P x ∧ P x≤1) ∧
      ∀r:good,Tendsto (fun n=>μ.real (A r n)) atTop (𝓝 (P r.val)):=by
  choose p hp using conv
  have non(r:good):0≤p r:=ge_of_tendsto (hp r) (Eventually.of_forall fun _=>measureReal_nonneg)
  have bd(r:good):p r≤1:=le_of_tendsto (hp r) (Eventually.of_forall fun _=>measureReal_le_one)
  have monotone:Monotone p:=by
    intro r s rs
    rcases lt_or_eq_of_le rs with h|rfl
    · apply le_of_tendsto_of_tendsto (hp r) (hp s)
      filter_upwards [nested r s h] with n hn
      exact measureReal_mono hn
    exact le_rfl
  obtain ⟨P,mp,bp,eq⟩:=extend_marginals good p non bd monotone
  exact ⟨P,mp,bp,fun r=>by rw [eq r];exact hp r⟩

#print axioms extend_marginals
#print axioms rational_lattice_prices
end KiwiLean.R404.GPSRoom
end
