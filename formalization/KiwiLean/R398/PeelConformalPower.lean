import KiwiLean.R398.PeelTileHolder
import KiwiLean.R398.PeelPhysicalPower

/-!
# Discharging the tile mesh in the physical reduction

The local exponent may be made smaller and the constant larger
uniformly. This absorbs the universal deterministic tile estimate
without changing the charts, marked quadrilaterals, crossing laws
or physical transitions.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter Metric Real Cardy
open scoped Topology
noncomputable section

theorem error_mono {V : Set Site} {A A' β β' : ℝ} (large : 1 ≤ radius V) (ap : 0 < A)
    (le : A ≤ A') (weak : β' ≤ β) : localError A β V ≤ localError A' β' V :=
  mul_le_mul le (rpow_le_rpow_of_exponent_le large (neg_le_neg weak))
    (rpow_nonneg (zero_le_one.trans large) _) (ap.le.trans le)

namespace Physical

variable {U : Set Site} {A β L p : ℝ} (P : Physical U A β L)

def relax (ap : 0 < A) : Physical U (max A tileConstant) (min β holder) (max L 1) where
  pos := P.pos
  view := P.view
  maps := P.maps
  first := P.first
  sites := P.sites
  exterior := P.exterior
  starts := P.starts
  sound := P.sound
  domains := P.domains
  arc := P.arc
  marked := P.marked
  marks := P.marks
  select i large := P.select i (max_le_iff.mp large).1
  reveal i Q R marked near large gap := by
    obtain ⟨le,one⟩ := max_le_iff.mp large
    have cmp := error_mono one ap (le_max_left A tileConstant) (min_le_left β holder)
    exact P.reveal i Q R marked near le (by linarith only [cmp,gap])

theorem mesh_relax (ap : 0 < A) : (P.relax ap).TileMesh := by
  intro i large s hs z hz w hw
  have cmp := error_mono (max_le_iff.mp large).2 tileConstant_pos
    (le_max_right A tileConstant) (min_le_right β holder)
  exact ((P.maps i).toDiskMap.power_mesh s hs z hz w hw).trans cmp

theorem tests_relax (ap : 0 < A) (tests : P.CardyEstimate) : (P.relax ap).CardyEstimate := by
  intro i Q R m n large
  obtain ⟨le,one⟩ := max_le_iff.mp large
  have cmp := error_mono one ap (le_max_left A tileConstant) (min_le_left β holder)
  exact ⟨(tests i Q R m n le).reg.trans cmp,(tests i Q R m n le).sk.trans cmp⟩

theorem rings_relax (ap : 0 < A) (rings : P.RingEstimate p) : (P.relax ap).RingEstimate p := by
  intro i large r low high
  obtain ⟨le,one⟩ := max_le_iff.mp large
  have cmp := error_mono one ap (le_max_left A tileConstant) (min_le_left β holder)
  exact rings i le r (cmp.trans low) high

end Physical

def ConformalPower : Prop :=
  ∃ A β L p R₀ : ℝ, 0 < A ∧ 0 < β ∧ 0 < p ∧ p < 1 ∧
    ∀ U : Set Site, Domain U → R₀ ≤ radius U →
      ∃ P : Physical U A β L, P.CardyEstimate ∧ P.RingEstimate p

theorem ConformalPower.physical (h : ConformalPower) : PhysicalPower := by
  obtain ⟨A,β,L,p,R₀,ap,bp,pp,lt,build⟩ := h
  refine ⟨max A tileConstant,min β holder,max L 1,p,R₀,ap.trans_le (le_max_left _ _),
    lt_min bp holder_pos,pp,lt,?_⟩
  intro U dom big
  obtain ⟨P,tests,rings⟩ := build U dom big
  exact ⟨P.relax ap,P.mesh_relax ap,P.tests_relax ap tests,P.rings_relax ap rings⟩

theorem ConformalPower.transform_power (h : ConformalPower) :
    ∃ c : ℝ, 0 < c ∧ TransformPower c := h.physical.transform_power

end
end KiwiLean.R398.Arm.Transform.Stop.Peel
