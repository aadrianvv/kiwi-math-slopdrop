import KiwiLean.R403DirectedBoundary

/-! # The transverse null set and a geometric border test

Off a finite union of hyperplanes transverse to the ridge, a directed
facet cut is equivalent to being able to move forward in that facet,
allowing an arbitrary further displacement along the ridge.
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory TopologicalSpace
open scoped Classical
noncomputable section
namespace KiwiLean.R403.Slab

variable {E T ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup T] [NormedSpace ℝ T] (S : Slab E T ι)
    (l : T →L[ℝ] ℝ) {K : Set E} {z : E}

def transverseRidge (i : ι) : Prop := ∃ u : l.ker, S.wall i (S.tangent u) ≠ 0

def exceptional : Set E := {z | ∃ i, S.transverseRidge l i ∧ S.wall i z = S.cap i}

/-- Keep only transverse walls; the ordinary spectral null-set argument
now lives in the smaller parameter space. -/
def transverseSlab : Slab E l.ker {i // S.transverseRidge l i} where
  p := S.p
  tangent := S.tangent.comp l.ker.subtypeL
  height := S.height
  parallel := fun u => S.parallel u
  inward := S.inward
  width := S.width
  pos := S.pos
  wall := fun i => S.wall i.val
  cap := fun i => S.cap i.val
  transverse := fun i => i.property

theorem exceptional_fibre (s : l.ker) :
    fibreCut (S.tangent s) (S.exceptional l) = (S.transverseSlab l).bad s := by
  ext θ
  constructor
  · rintro ⟨i,hi,h⟩
    exact ⟨⟨i,hi⟩,h⟩
  · rintro ⟨⟨i,hi⟩,h⟩
    exact ⟨i,hi,h⟩

theorem ae_exceptional [Finite ι] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] [MeasurableSpace T] [BorelSpace T] [FiniteDimensional ℝ T]
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [SeparableSpace H]
    {P : Set E → H →L[ℂ] H} (hP : Spectral P)
    (ν : Measure l.ker) [ν.IsAddHaarMeasure] :
    ∀ᵐ (s : l.ker) ∂ν, P (fibreCut (S.tangent s) (S.exceptional l)) = 0 := by
  simpa only [S.exceptional_fibre l] using (S.transverseSlab l).ae_spectral_bad ν hP

/-- Move a strictly positive amount in a specified tangent direction,
with a correction in the ridge subspace. -/
def reaches (K : Set E) (v : T) (z : E) : Prop :=
  ∃ t : ℝ, 0 < t ∧ ∃ u : l.ker, S.p + (z + S.tangent (t • v + u)) ∈ K

def parallelBand (K : Set E) (a : E) : Set E :=
  {z | S.p+z ∈ K ∧ ∃ u : l.ker, a + S.tangent u = z}

def activeBorder (K : Set E) (v : T) (b : ℝ) : Set E :=
  {z | S.height z = b ∧ S.p+z ∈ K ∧ S.reaches l K v z}

theorem active_iff [Finite ι] (hk : S.ClosedDescription K) {v : T}
    (hm : S.RegularMotion (S.tangent v))
    {b : ℝ} (hb : b = 0 ∨ b = S.width) (hz : z ∉ S.exceptional l) :
    z ∈ S.border (S.tangent v) b ↔ z ∈ S.activeBorder l K v b := by
  constructor
  · intro h
    refine ⟨h.1,S.border_mem hk hb h,?_⟩
    obtain ⟨t,ht,ht'⟩ := (eventually_mem_nhdsWithin.and (S.curved_wall hm z 0)).exists
    have hc := ht'.mpr h.2
    rw [smul_zero,add_zero] at hc
    refine ⟨t,ht,0,?_⟩
    rw [Submodule.coe_zero,add_zero,map_smul,hk,map_add,map_smul,hm.1,smul_zero,
      add_zero,h.1]
    refine ⟨?_,?_,fun i => (hc i).le⟩ <;> rcases hb with rfl|rfl <;>
      first | exact le_rfl | exact S.pos.le
  · rintro ⟨he,hz',t,ht,u,hu⟩
    refine ⟨he, fun i => ?_⟩
    rcases ((hk z).mp hz').2.2 i |>.lt_or_eq with h|h
    · exact Or.inl h
    have h₀ : S.wall i (S.tangent u) = 0 := by
      by_contra hn
      exact hz ⟨i,⟨u,hn⟩,h⟩
    have hlo := ((hk _).mp hu).2.2 i
    rw [map_add,map_add,map_add,map_smul,map_smul,smul_eq_mul,h,h₀,add_zero] at hlo
    exact Or.inr ⟨h,lt_of_le_of_ne (by nlinarith) (hm.2 i)⟩

/-- The non-common part of the central symbols can see only the
remaining tilted walls; all of them annihilate the ridge direction. -/
theorem middle_change {v w : T} (hz : z ∉ S.exceptional l)
    (h : z ∈ S.middle (S.tangent v) \ S.middle (S.tangent w)) :
    ∃ i, (∀ u : l.ker, S.wall i (S.tangent u) = 0) ∧ S.wall i z = S.cap i := by
  have hn : ¬S.directed (S.tangent w) z := fun hw => h.2 ⟨h.1.1,h.1.2.1,hw⟩
  obtain ⟨i,hi⟩ := not_forall.mp hn
  have he := (h.1.2.2 i).resolve_left (fun hl => hi (Or.inl hl))
  exact ⟨i,fun u => by by_contra hu; exact hz ⟨i,⟨u,hu⟩,he.1⟩, he.1⟩

end KiwiLean.R403.Slab
