import KiwiLean.R398.CardyScan

/-!
# A literal reveal tree yields a crossing survey

Encoding the finite range gives history labels even if two distinct
branches happen to arrive at the same marked domain.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Cardy

open KiwiLean.R404.Triangular Set Filter MeasureTheory Real Metric
open scoped Topology
noncomputable section

namespace Scan

variable {Q : Quad} (S : Scan Q)

def encode : range S.final ≃ Fin (S.finite.toFinset.card) :=
  let _ := S.finite.fintype
  Fintype.equivFinOfCardEq (α := range S.final) (by
    classical
    simp)

def num (ω : Config) := S.encode ⟨S.final ω,ω,rfl⟩

def last (i : Fin S.finite.toFinset.card) := (S.encode.symm i).val

theorem last_num (ω : Config) : S.last (S.num ω) = S.final ω := by
  simp [num,last]

theorem num_measurable : Measurable S.num := by
  apply finite_local_measurable Q.domain.1
  intro ω ν he
  apply congrArg S.encode
  exact Subtype.ext (S.untouched ω ν fun x hx _ => he x hx)

theorem last_subset (i : Fin S.finite.toFinset.card) : (S.last i).sites ⊆ Q.sites := by
  obtain ⟨ω,h⟩ : S.last i ∈ range S.final := (S.encode.symm i).property
  rw [← h]
  exact S.subset ω

theorem last_iff (ω : Config) (i : Fin S.finite.toFinset.card) :
    S.num ω = i ↔ S.final ω = S.last i := by
  constructor
  · intro h
    rw [← h,S.last_num]
  · intro e
    unfold num
    rw [← Equiv.eq_symm_apply]
    exact Subtype.ext e

def survey {B₀ : Block} (start : Fresh B₀.cell Q.sites) : Survey B₀ where
  start := Q
  fresh := start
  count := S.finite.toFinset.card
  label := S.num
  measurable := S.num_measurable
  last := S.last
  left i := by
    simp_rw [S.last_iff]
    exact S.fresh start _ (S.last_subset i)
  preserve ω _ := by
    rw [S.last_num]
    exact S.crossing ω

theorem survey_final {B₀ : Block} (start : Fresh B₀.cell Q.sites) (ω : Config) :
    (S.survey start).final ω = S.final ω := S.last_num ω

theorem martingale {B₀ : Block} (start : Fresh B₀.cell Q.sites)
    (me : MeasurableSet B₀.cell) :
    B₀.total (fun ω => (S.final ω).prob) = B₀.mass * Q.prob := by
  have h := (S.survey start).martingale me
  simp_rw [S.survey_final] at h
  exact h

end Scan

end
end KiwiLean.R398.Arm.Transform.Stop.Cardy
