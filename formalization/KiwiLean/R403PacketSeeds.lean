import KiwiLean.R403PacketCut

/-!
# R403 Part II: total columns from constant multipliers and bounded bands

If J embeds the invariant fibre, a bounded spectral cutoff Qₙ turns its
vacuum into an L² column. Multiplying QₙJ by bounded coefficients gives
a total family: scalar packets times these coefficients, cut off in
balls exhausting the parameter space, already detect every vector.
-/

open Filter MeasureTheory SchwartzMap FourierTransform Set Topology
open scoped ENNReal ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403.Trace

variable {L F H : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma cut_packets_total (b : ℕ → H) (hb : DenseRange b)
    (d : ℕ → Set L) (hd : ∀ n, MeasurableSet (d n)) (hc : ∀ x, ∃ n, x ∈ d n)
    (S : Submodule ℂ (Sections L H)) (hS : IsClosed (S : Set (Sections L H)))
    (hs : ∀ i n (φ : 𝓢(L, ℂ)), ∃ f ∈ S, ∀ᵐ x,
      f x = φ x • (d n).indicator (fun _ ↦ b i) x) :
    ∀ f, f ∈ S := by
  let : CompleteSpace S := hS.completeSpace_coe
  rw [← Submodule.eq_top_iff', ← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro u hu
  have he (i n : ℕ) :
      ∀ᵐ x, ⟪u x, (d n).indicator (fun _ ↦ b i) x⟫ = 0 := by
    let a (x : L) := ⟪u x, b i⟫
    have ha : MemLp a 2 := by
      refine (Lp.memLp u).of_le_mul (c := ‖b i‖)
        ((Lp.aestronglyMeasurable u).inner aestronglyMeasurable_const) ?_
      exact Eventually.of_forall fun x ↦ (norm_inner_le_norm (𝕜 := ℂ) (u x) (b i)).trans_eq
        (mul_comm _ _)
    have h₀ : (d n).indicator a =ᵐ[volume] (fun _ ↦ (0 : ℂ)) := by
      apply schwartz_ext ((ha.indicator (hd n).nullMeasurableSet).locallyIntegrable (by norm_num))
        (continuous_const.locallyIntegrable)
      intro φ _
      obtain ⟨f,hf,hx⟩ := hs i n φ
      have hz := (S.mem_orthogonal' u).mp hu f hf
      rw [L2.inner_def] at hz
      simp only [smul_zero, integral_zero]
      rw [← hz]
      apply integral_congr_ae
      filter_upwards [hx] with x hx
      rw [hx, inner_smul_right]
      by_cases h : x ∈ d n
      · simp only [indicator_of_mem h, a, smul_eq_mul]
      · simp [indicator_of_notMem h]
    filter_upwards [h₀] with x hx
    by_cases h : x ∈ d n
    · simpa only [indicator_of_mem h, a] using hx
    · simp [indicator_of_notMem h]
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr (fun i ↦ ae_all_iff.mpr (he i)), Lp.coeFn_zero
    (E := H) (p := 2) (μ := (volume : Measure L))] with x hx hz
  obtain ⟨n,hn⟩ := hc x
  rw [hz]
  apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
  refine hb.induction_on (p := fun y ↦ ⟪u x, y⟫ = 0) (u x)
    (isClosed_eq (by fun_prop) continuous_const) ?_
  intro i
  simpa only [indicator_of_mem hn] using hx i n

namespace PacketSystem
variable {W : PacketSystem L F H}

structure Bands (W : PacketSystem L F H) (j : F →L[ℂ] H) where
  d : ℕ → Set L
  measurable : ∀ n, MeasurableSet (d n)
  finite : ∀ n, volume (d n) ≠ ⊤
  cover : ∀ x, ∃ n, x ∈ d n
  Q : ℕ → EndSec L H
  q : ℕ → L → H →L[ℂ] H
  act : ∀ n, Acts (Q n) (q n)
  norm_le : ∀ n, ‖Q n‖ ≤ 1
  mem : ∀ n, Q n ∈ W.alg
  vacuum : ∀ n x, q n x (j W.v) = (d n).indicator (fun _ ↦ j W.v) x

structure Multipliers (W : PacketSystem L F H) (j : F →L[ℂ] H) where
  M : ℕ → EndSec L H
  m : ℕ → H →L[ℂ] H
  act : ∀ i, Acts (M i) (fun _ ↦ m i)
  norm_le : ∀ i, ‖M i‖ ≤ 1
  mem : ∀ i, M i ∈ W.alg
  c : ℕ → ℂ
  dense : DenseRange (fun i ↦ c i • m i (j W.v))

variable {j : F →L[ℂ] H} {J : Sections L F →L[ℂ] Sections L H}

lemma Bands.finite_column (r : W.Bands j) (n : ℕ) :
    MemLp (fun x ↦ r.q n x (j W.v)) 2 := by
  simp_rw [r.vacuum]
  exact memLp_indicator_const _ (r.measurable n).nullMeasurableSet _ (Or.inr (r.finite n))

lemma seed_total (r : W.Bands j) (m : W.Multipliers j) (hj : Acts J (fun _ ↦ j))
    (S : Submodule ℂ (Sections L H)) (hS : IsClosed (S : Set (Sections L H)))
    (hs : ∀ i : ℕ, ∀ f, m.M i.unpair.1 (r.Q i.unpair.2 (J f)) ∈ S) :
    ∀ f, f ∈ S := by
  apply cut_packets_total _ m.dense r.d r.measurable r.cover S hS
  intro i n φ
  let f := packet φ W.v
  have h := hs (Nat.pair i n) f
  rw [Nat.unpair_pair] at h
  refine ⟨_, S.smul_mem (m.c i) h, ?_⟩
  filter_upwards [Lp.coeFn_smul (m.c i) (m.M i (r.Q n (J f))), m.act i (r.Q n (J f)),
    r.act n (J f), hj f, packet_ae φ W.v] with x hs₁ hs₂ hs₃ hs₄ hs₅
  change f x = _ at hs₅
  simp only [hs₁, Pi.smul_apply, hs₂, hs₃, hs₄, hs₅, map_smul, r.vacuum]
  by_cases hx : x ∈ r.d n
  · simp only [indicator_of_mem hx]
    exact smul_comm _ _ _
  · simp [indicator_of_notMem hx]

def seeds (r : W.Bands j) (m : W.Multipliers j) (hj : Acts J (fun _ ↦ j))
    (hn : ‖J‖ ≤ 1) (hi : W.Intertwines J) : W.system.Seeds where
  Y i := m.M i.unpair.1 ∘L (r.Q i.unpair.2 ∘L J)
  y i := m.M i.unpair.1 ((r.finite_column i.unpair.2).toLp _)
  col i := (hi.cut hj (r.mem _) (r.act _) (r.finite_column _)).left (m.mem _)
  norm_le i := by
    apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
    apply (mul_le_of_le_one_left (norm_nonneg _) (m.norm_le _)).trans
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (r.norm_le _)).trans hn)
  total := seed_total r m hj

#print axioms seeds

end PacketSystem
end KiwiLean.R403.Trace
