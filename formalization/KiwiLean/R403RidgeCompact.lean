import KiwiLean.R403RidgePacket
import KiwiLean.R403RidgeModel

/-! # Reduction of the facet identity to the transverse monomials

The compactness condition below is tested only on the two explicit
middle symbols, with a single stationary projection and its actual
relative trace. In particular there is no assumption on a second
limit, on the four individual traces or on a ridge comparison.
-/

set_option autoImplicit false

open Set Filter MeasureTheory TopologicalSpace
open scoped ENNReal Real ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403

universe u

open Transfer Transfer.Action Trace

variable {E : Type u} {X ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] [MeasurableSpace X] {μ : Measure X}
    {a : Action E μ} {f : E →L[ℝ] ℝ} {S : Slab E f.ker ι} {l : f.ker →L[ℝ] ℝ}

local notation "H" => Lp ℂ 2 μ

def RidgePacket.CompactCrossing {P : Set E → H →L[ℂ] H} {M : E → H →L[ℂ] H}
    (q : RidgePacket a S l P M) (m : E) : Prop :=
  ∀ n : ℕ, q.cuts.cut (S.border m S.width) *
    (q.R - (q.cuts.cut (S.middle m) + q.cuts.cut (S.border m S.width))) ^ n *
    (q.cuts.cut (S.middle m) - q.cuts.cut (S.middle (-m))) ∈ q.seeds.frame.ideal.comp

variable [MetricSpace X] [CompactSpace X] [BorelSpace X]
    [IsProbabilityMeasure μ] {k : Kernel E X} {K : Set E} {ρ : Measure E}
    [ρ.IsAddHaarMeasure] {γ : ℝ} {c : E}

set_option maxHeartbeats 3200000 in
theorem Transfer.Action.Realization.ridge_jumps [SeparableSpace H]
    {M B : E → H →L[ℂ] H} {P : Set E → H →L[ℂ] H}
    (d : a.Realization k K ρ B M P γ)
    (hc : IsCompact K) (hk : Convex ℝ K) (hi : (interior K).Nonempty)
    (hV : ∃ V : Set E, V.Finite ∧ convexHull ℝ V = K)
    (hs : ∀ z, z ∈ K ↔ c+c-z ∈ K)
    (hcompact : ∀ {g : E →L[ℝ] ℝ}, g ≠ 0 → ∀ {ι : Type u} [Finite ι] (A : Slab E g.ker ι),
      A.ClosedDescription K → A.tangent = g.ker.subtypeL → A.height = -g →
      ∀ {j : g.ker →L[ℝ] ℝ}, j ≠ 0 → ∀ q : RidgePacket a A j P M,
      ∀ e : g.ker, 0 < j e → A.RegularMotion (A.tangent e) → q.CompactCrossing (A.tangent e)) :
    RidgeJumps a K c := by
  intro g hg p hp hm hpatch
  dsimp only
  intro j hj x hx y hy hmin hmax _
  obtain ⟨ι,hι,A,hp',hA,hh,r⟩ :=
    exists_ridge_frame hV hk hi hs hg hp hm hpatch hj hx hy hmin hmax
  obtain ⟨e,he,hreg⟩ := A.generic_motion volume hj
  obtain ⟨q⟩ := d.ridge_packet (l := j) hA
  have h := r.phase_jump q.data q.vac q.seeds hc hA d.projections d.moments q.cuts
    volume d.continuous d.nonneg d.strict d.comparison q.acts q.proj q.mem he hreg
    (hcompact hg A r.closed hA hh hj q e he hreg)
  have he' : A.tangent (y-x) = (y:E)-x := by rw [hA]; rfl
  rw [hp',he',show p+(x:E)+((y:E)-x) = p+y by abel,
    show p+(x:E)+(c+c-(p+x)-(p+x)-((y:E)-x)) = c+c-(p+y) by abel,
    show p+(x:E)+(c+c-(p+x)-(p+x)) = c+c-(p+x) by abel] at h
  exact h

end KiwiLean.R403
