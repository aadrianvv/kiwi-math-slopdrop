import KiwiLean.P5e.DirectionTail
import KiwiLean.P5e.PlaneProjection

/-! A geometric outer tail for the projected sup norm. -/
namespace KiwiLean.P5e.Pieces
open MeasureTheory ProbabilityTheory KiwiLean.P5d Directional Real
noncomputable section

def horiz : Direction where
  proj := Prod.fst
  add _ _ := rfl
  origin := rfl
  cont := continuous_fst
  law h := by simp [planar]

def vert : Direction where
  proj := Prod.snd
  add _ _ := rfl
  origin := rfl
  cont := continuous_snd
  law h := by simp [planar]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : Ω → ℝ → Plane}

theorem norm_escape (H : PlanarLaw X μ) (L : ℝ) :
    μ.real {ω | ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ L < ‖X ω t‖} ≤ 4*(exp 1 * exp (-L)) := by
  let U (D : Direction) := {ω | High D 1 L (X ω)} ∪ {ω | High D (-1) L (X ω)}
  have hu (D : Direction) : μ.real (U D) ≤ exp 1 * exp (-L) + exp 1 * exp (-L) :=
    (measureReal_union_le _ _).trans (add_le_add (high_bound D L H (by norm_num))
      (high_bound D L H (by norm_num)))
  have he {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (D : Direction) (ω : Ω)
      (hx : L < ‖D.proj (X ω t)‖) : ω ∈ U D := by
    rw [Real.norm_eq_abs,lt_abs] at hx
    rcases hx with hh | hh
    · exact Or.inl ⟨t,ht,ht',by simpa using hh⟩
    · exact Or.inr ⟨t,ht,ht',by linarith⟩
  have hs : {ω | ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ L < ‖X ω t‖} ⊆ U horiz ∪ U vert := by
    rintro ω ⟨t,ht,ht',hh⟩
    rw [Prod.norm_def,lt_max_iff] at hh
    exact hh.imp (he ht ht' horiz ω) (he ht ht' vert ω)
  refine (measureReal_mono hs (measure_ne_top μ _)).trans
    ((measureReal_union_le _ _).trans ((add_le_add (hu horiz) (hu vert)).trans_eq ?_))
  ring

variable {d : ℕ} (A : VectorD d →L[ℝ] Plane)

def projected (f : WalkPath d) : C(↥unitInterval,Plane) := ⟨A ∘ f,A.continuous.comp f.continuous⟩
def mag (f : WalkPath d) : ℝ := ‖projected A f‖
def shell (m : ℕ) := {f : WalkPath d | m ≤ ⌈8*mag A f⌉₊}

theorem mag_nonneg (f : WalkPath d) : 0 ≤ mag A f := norm_nonneg _

theorem mag_point (f : WalkPath d) (t : ↥unitInterval) : ‖A (f t)‖ ≤ mag A f :=
  (projected A f).norm_coe_le_norm t

theorem mag_le {f : WalkPath d} {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ t, ‖A (f t)‖ ≤ C) : mag A f ≤ C :=
  ((projected A f).norm_le hc).mpr h

theorem shell_tail {ν : Measure (WalkPath d)} [IsProbabilityMeasure ν]
    (H : PlanarLaw (project A) ν) (m : ℕ) :
    ν.real (shell A m) ≤ (4*exp 2)*exp (-(1:ℝ)/16)^(2*m) := by
  let L := (m:ℝ)/8-1
  refine (measureReal_mono ?_ (measure_ne_top ν _)).trans ((norm_escape H L).trans_eq ?_)
  · intro f hf
    have hh : L < mag A f := by
      have hh' : (m:ℝ) ≤ (⌈8*mag A f⌉₊:ℝ) := Nat.cast_le.mpr hf
      unfold L
      linarith only [hh',Nat.ceil_lt_add_one
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (mag_nonneg A f))]
    have he : ∃ t : ↥unitInterval, L < ‖A (f t)‖ := by
      by_contra! h
      exact hh.not_ge (mag_le A ((norm_nonneg _).trans (h 0)) h)
    obtain ⟨t,ht⟩ := he
    exact ⟨t,t.property.1,t.property.2,by rwa [point_eq]⟩
  · rw [← exp_nat_mul,mul_assoc 4 (exp 2),← exp_add,← exp_add]
    congr 2
    unfold L
    push_cast
    ring

#print axioms shell_tail
end
end KiwiLean.P5e.Pieces