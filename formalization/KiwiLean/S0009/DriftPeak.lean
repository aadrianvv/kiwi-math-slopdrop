import KiwiLean.S0009.KilledPeak

/-! The matching drifted maximum upper bound up to the first
passage of a positive level. The part of the walk below zero has
the same spatial decay as in the killed experiment. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory
open scoped Topology

lemma pass_ceiling {n : ℕ} {w : Word} (h : w ∈ pass n) {z : ℤ}
    (l : 0 < localCount w z) : z ≤ n := by
  obtain ⟨u,hu,v,rfl⟩ := tick_split (k := 1) (S := {z}) l
  have E := (tick_one.mp hu).2
  by_contra! p
  obtain ⟨s,hs,t,rfl⟩ := crosses (w := u) (z := n) (Or.inl ⟨by omega,by omega⟩)
  have D := h.2 s (t++v) (by simp) hs.1
  obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp D
  simp only [List.append_nil,hs.1] at E
  omega

namespace Tilt
variable (V : Tilt)

def hitFactor (z : ℤ) := V.drift.law.real (Tick {z} 1)

lemma hitFactor_nn (z : ℤ) : 0 ≤ V.hitFactor z := measureReal_nonneg

lemma hitFactor_low (z : ℤ) (p : z ≤ 0) : V.hitFactor z ≤ V.corr z := by
  rcases p.eq_or_lt with rfl|e
  · simp only [hitFactor,corr,Int.natAbs_zero,pow_zero]
    exact V.drift.stop_real (tick_stop _ _)
  have E : z = -↑z.natAbs := by omega
  unfold hitFactor corr
  rw [←pass_tick e.ne]
  nth_rw 1 [E]
  rw [V.drift_pass_neg]
  exact pow_le_pow_of_le_one V.rp.le V.ru.le (by omega)

lemma reach_hit {D : Set Word} (h : Stop D) :
    V.Reaches (V.drift.law.restrict D) V.hitFactor := by
  intro z A g e
  have K := (tick_stop {z} 1).join g
  let B := join (Tick {z} 1) A
  have L : V.drift.law (join B univ ∩ D) ≤ V.drift.law B := by
    refine V.drift.stop_prefix K (h.subset inter_subset_right) ?_
    rintro _ ⟨⟨u,hu,v,_,rfl⟩,_⟩
    exact ⟨u,hu,v,rfl⟩
  rw [measureReal_def,Measure.restrict_apply (word_meas _)]
  apply (ENNReal.toReal_mono (V.drift.finite K) L).trans
  change V.drift.law.real B ≤ _
  unfold B hitFactor
  rw [V.drift.join_real (tick_stop _ _),V.law_real e,zpow_zero,one_mul]

def through (n : ℕ) := V.drift.law.restrict (pass n)

instance through_prob (n : ℕ) : IsProbabilityMeasure (V.through n) := by
  constructor
  rw [through,Measure.restrict_apply_univ,←ofReal_measureReal (V.drift.finite (pass_stop _)),
    V.drift_pass,ENNReal.ofReal_one]

lemma drift_crest (n : ℕ) (a : ℤ) (N : ℕ) {x : ℝ} (p : 2 ≤ x) :
    (V.through n).real (V.Crest x a N) ≤ blockConstant*(1+N*V.speed*x)*exp (-x) := by
  have : IsFiniteMeasure (V.drift.law.restrict (pass n)) := inferInstanceAs
    (IsFiniteMeasure (V.through n))
  simpa only [through,mul_one] using (V.reach_drift (pass_stop n)).block
    (fun _ => zero_le_one) p zero_le_one (a := a) (N := N) (fun _ _ => le_rfl)

theorem drift_peak (n : ℕ) {x : ℝ} (p : 2 ≤ x) :
    (V.through n).real (V.Peak x) ≤ 9*blockConstant*(1+n*V.speed)*x*exp (-x) := by
  have R : V.Reaches (V.through n) V.hitFactor := V.reach_hit (pass_stop _)
  have B := R.half_peak V.hitFactor_nn (neg := true) V.hitFactor_low p
  have C := V.drift_crest n 0 n p
  have E : V.Peak x ∩ pass n ⊆ V.HalfPeak x true ∪ V.Crest x 0 n := by
    rintro w ⟨⟨z,hz⟩,h⟩
    rcases le_total z 0 with l|l
    · exact Or.inl ⟨z,l,hz⟩
    have H : 0 < localCount w z := by
      by_contra! q
      simp only [height,Nat.eq_zero_of_le_zero q,Nat.cast_zero,mul_zero] at hz
      linarith
    exact Or.inr ⟨z,⟨l,by rw [zero_add];exact pass_ceiling h H⟩,hz⟩
  have F : (V.through n).real (V.Peak x ∩ pass n) = (V.through n).real (V.Peak x) := by
    simp [through,measureReal_def,Measure.restrict_apply (word_meas _),inter_assoc]
  rw [←F]
  apply (measureReal_mono E).trans
  apply (measureReal_union_le _ _).trans
  apply (add_le_add B C).trans
  have A := blockConstant_pos
  have S := V.speed_pos
  have xp : 0 < x := by linarith
  linarith [mul_nonneg (show 0 ≤ blockConstant*exp (-x) by positivity)
    (show 0 ≤ x-1+8*n*V.speed*x by nlinarith [show 0 ≤ 8*n*V.speed*x by positivity])]

end Tilt
end KiwiLean.S0009
