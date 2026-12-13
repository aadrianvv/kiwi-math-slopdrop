import KiwiLean.P5e.VisitScale

/-! Uniform visits bound for all closed spatial squares and closed
time cells, under the same Gaussian hypotheses as the segment test. -/
namespace KiwiLean.P5e.Visits
open Real MeasureTheory Finset Cooldown
noncomputable section

variable {d R : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : Ω → ℝ → Plane} (H : PlanarLaw X μ)

def coefficient (D : ℕ) := 2 * (400/drop * (D:ℝ)^2 + 1)

theorem cutoff_polylog {D : ℕ} (hr : 0 < R) (hd : 1 ≤ D) :
    (2:ℝ) * cutoff (R^D) ≤ coefficient D * (1+log (R:ℝ))^2 := by
  have hp := drop_pos
  have hu : 1 ≤ 1+log (R:ℝ) := span_ge hr
  have hf : 0 ≤ spanLog (R^D) :=
    zero_le_one.trans (span_ge (by positivity))
  have hs : spanLog (R^D) ≤ D*(1+log (R:ℝ)) := by
    rw [spanLog,Nat.cast_pow,log_pow]
    linarith only [show (1:ℝ) ≤ D by exact_mod_cast hd]
  have hw := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hf hs 2)
    (show (0:ℝ) ≤ 400/drop by positivity)
  have hc : (cutoff (R^D):ℝ) < 400/drop * spanLog (R^D)^2 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  unfold coefficient
  linarith only [hw,hc,one_le_pow₀ hu (n := 2)]

include H

theorem packed_tail (hr : 0 < R) (hu : R ≤ d) :
    μ.real {ω | packed R (cutoff d) (X ω)} ≤ (4*exp 1+1)/(d:ℝ) := by
  have hd := hr.trans_le hu
  let T := (d:ℝ)^2/2
  let U (w : ℤ × ℤ) := {ω | Windowed (R^2) (cutoff d) (recover (d+1) w) (X ω)}
  let E := {ω | Range.Escape T (X ω)}
  have sub : {ω | packed R (cutoff d) (X ω)} ⊆ E ∪ ⋃ w ∈ lattice (d+1), U w := by
    intro ω hw
    by_cases he : ω ∈ E
    · exact Or.inl he
    obtain ⟨w,hw',ht⟩ := packed_witness hr hu (cutoff_pos hd) hw he
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨w,hw',ht⟩)
  have he : μ.real E ≤ 4*exp 1/(d:ℝ) := by
    refine (Range.escape_bound H (show 0 < T by unfold T; positivity)).trans ?_
    have hl : (1:ℝ) ≤ d := by exact_mod_cast hd
    unfold T
    rw [show exp 1*(2/((d:ℝ)^2/2)) = 4*exp 1/(d:ℝ)^2 by ring]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by rw [sq]; exact le_mul_of_one_le_right (by positivity) hl)
  have hw : μ.real (⋃ w ∈ lattice (d+1), U w) ≤ 1/(d:ℝ) := by
    refine (measureReal_biUnion_finset_le _ _).trans ((sum_le_sum
      (fun w _ ↦ windowed_bound H (show 0 < R^2 by positivity) (cutoff d)
        (recover (d+1) w))).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact absorb_lattice hr hu
  refine (measureReal_mono sub (measure_ne_top μ _)).trans
    ((measureReal_union_le _ _).trans ((add_le_add he hw).trans_eq ?_))
  rw [add_div]

theorem square_visits {D : ℕ} (hd : 1 ≤ D) (hr : 0 < R) :
    μ.real {ω | ∃ p : Plane, coefficient D * (1+log (R:ℝ))^2 <
      ((occupied R p (X ω)).card:ℝ)} ≤ (4*exp 1+1)/(R:ℝ)^D := by
  rw [← Nat.cast_pow]
  refine (measureReal_mono ?_ (measure_ne_top μ _)).trans
    (packed_tail H hr (show R ≤ R^D from Nat.le_self_pow (by omega) _))
  rintro ω ⟨p,hp⟩
  refine ⟨p,?_⟩
  exact_mod_cast (cutoff_polylog hr hd).trans hp.le

#print axioms packed_tail
#print axioms square_visits
end
end KiwiLean.P5e.Visits