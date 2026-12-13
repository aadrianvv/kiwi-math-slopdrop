import KiwiLean.P5e.SpectralCenter
import KiwiLean.P5e.RestartDIID

/-! A bounded measurable seed obtained by paying one on reaching past
radius two while staying in the open exterior. No exterior continuity
or regularity of the killed kernel is assumed. -/
namespace KiwiLean.P5e.Cone.Caps
open MeasureTheory ProbabilityTheory Filter Set Metric KiwiLean.P5d RestartD
open scoped ENNReal NNReal Topology Classical
noncomputable section

variable {d : ℕ} {K : Set (Euclid d)} {r : ℝ} {z : Euclid d}

def place (z : Euclid d) (x : Path d) (t : ℝ≥0) := z + toEuclidean d (x t)

def wins (K : Set (Euclid d)) (z : Euclid d) (x : Path d) :=
  ∃ t : ℝ≥0, 2 < ‖place z x t‖ ∧ ∀ u ≤ t, place z x u ∉ K

def seed (K : Set (Euclid d)) (z : Euclid d) := (brown d).real {x | wins K z x}

theorem wins_open (hk : IsClosed K) : IsOpen {p : Euclid d × Path d | wins K p.1 p.2} := by
  let f (t : ℝ≥0) (p : (Euclid d × Path d) × ↥(Icc 0 t)) :=
    place p.1.1 p.1.2 p.2
  have hf (t : ℝ≥0) : Continuous (f t) := by unfold f place; fun_prop
  have he (t : ℝ≥0) : {p : Euclid d × Path d | ∀ u ≤ t, place p.1 p.2 u ∉ K} =
      (Prod.fst '' (f t ⁻¹' K))ᶜ := by
    ext p
    constructor
    · rintro hp ⟨⟨q,u⟩,hu,rfl⟩
      exact hp _ u.property.2 hu
    · intro hp u hu hy
      exact hp ⟨(p,⟨u,bot_le,hu⟩),hy,rfl⟩
  simp only [wins,Set.ofPred_exists,Set.ofPred_and]
  refine isOpen_iUnion (fun t ↦ IsOpen.inter ?_ ?_)
  · exact isOpen_lt continuous_const (show Continuous
      (fun p : Euclid d × Path d ↦ ‖place p.1 p.2 t‖) by unfold place; fun_prop)
  rw [he]
  exact (isClosedMap_fst_of_compactSpace _ (hk.preimage (hf t))).isOpen_compl

theorem seed_meas (hk : IsClosed K) : Measurable (seed K) :=
  (measurable_measure_prodMk_left (ν := brown d) (wins_open hk).measurableSet).ennreal_toReal

theorem seed_range (K : Set (Euclid d)) (z : Euclid d) : seed K z ∈ Icc (0:ℝ) 1 :=
  ⟨measureReal_nonneg,measureReal_le_one⟩

theorem seed_zero (hz : z ∈ K) : seed K z = 0 := by
  have he : brown d {x | wins K z x} = 0 := by
    refine measure_mono_null (t := {x : Path d | ¬ x 0 = 0}) ?_ (ae_iff.mp (starts (standard d)))
    intro x hw hx
    obtain ⟨t,_,ht⟩ := hw
    exact ht 0 bot_le (by rw [place,hx,map_zero,add_zero]; exact hz)
  rw [seed,measureReal_def,he,ENNReal.toReal_zero]

variable [Nonempty (Fin d)] {x : Path d}

def land (z : Euclid d) (r : ℝ) (u : Surface (Euclid d)) := z + r • u.val

theorem land_eq (hr : 0 < r) (ht : radius d r x ≠ ∞) :
    land z r (dir r x) = place z x (radius d r x).toNNReal := by
  rw [land,dir_eq hr ht,smul_inv_smul₀ hr.ne']
  rfl

theorem place_after (hr : 0 < r) (ht : radius d r x ≠ ∞) (u : ℝ≥0) :
    place (land z r (dir r x)) (fresh (radius d r) x) u =
      place z x ((radius d r x).toNNReal+u) := by
  rw [land_eq hr ht,place,place,place,fresh,shift_apply,map_sub]
  abel

omit [Nonempty (Fin d)] in
theorem place_before (hr : 0 < r) (hx : x 0 = 0)
    {t : ℝ≥0} (ht : t < (radius d r x).toNNReal) : place z x t ∈ closedBall z r := by
  have hh : (t:ℝ≥0∞) < radius d r x := by
    by_cases h : radius d r x = ∞
    · rw [h]; exact ENNReal.coe_lt_top
    have hu := ENNReal.coe_lt_coe.mpr ht
    rwa [ENNReal.coe_toNNReal h] at hu
  rw [mem_closedBall,dist_eq_norm,place,add_sub_cancel_left]
  exact (norm_before hr hx hh).le

theorem before_after (hr : 0 < r) (hx : x 0 = 0) (ht : radius d r x ≠ ∞)
    (hz : closedBall z r ⊆ closedBall (0 : Euclid d) 2) (hw : wins K z x) :
    wins K (land z r (dir r x)) (fresh (radius d r) x) := by
  obtain ⟨t,hh,hk⟩ := hw
  let a := (radius d r x).toNNReal
  have ha : a ≤ t := by
    by_contra! h
    have hu := hz (place_before hr hx h)
    rw [mem_closedBall,dist_zero_right] at hu
    exact hh.not_ge hu
  refine ⟨t-a,?_,fun u hu ↦ ?_⟩
  · rw [place_after hr ht,add_tsub_cancel_of_le ha]
    exact hh
  rw [place_after hr ht]
  exact hk _ ((add_le_add (le_refl a) hu).trans_eq (add_tsub_cancel_of_le ha))

theorem after_before (hr : 0 < r) (hx : x 0 = 0) (ht : radius d r x ≠ ∞)
    (hz : closedBall z r ⊆ Kᶜ)
    (hw : wins K (land z r (dir r x)) (fresh (radius d r) x)) :
    wins K z x := by
  obtain ⟨t,hh,hk⟩ := hw
  let a := (radius d r x).toNNReal
  rw [place_after hr ht] at hh
  refine ⟨a+t,hh,fun u hu ↦ ?_⟩
  rcases lt_or_ge u a with h|h
  · exact hz (place_before hr hx h)
  have he := hk (u-a) ((tsub_le_iff_right).mpr (by rw [add_comm]; exact hu))
  rwa [place_after hr ht,add_tsub_cancel_of_le h] at he

#print axioms before_after
#print axioms after_before
end
end KiwiLean.P5e.Cone.Caps
