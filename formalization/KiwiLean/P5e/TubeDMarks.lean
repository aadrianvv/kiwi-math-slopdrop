import KiwiLean.P5e.TubeDInsert

namespace KiwiLean.P5e.TubeD
open MeasureTheory ProbabilityTheory Filter Set KiwiLean.P5d
open RestartD Real
open scoped NNReal ENNReal Topology

noncomputable section
set_option maxHeartbeats 1000000

variable {d : ℕ}

open _root_.KiwiLean.P5e.Squash

variable {v : Ambient d} {K : Set (Ambient d)} {p C₀ : ℝ} {μ : ℝ → Measure (Ambient d)}

def injected (C : Cone.Corridor K v p C₀ μ) (r : ℝ≥0) (A : Set (Path d)) :=
  (launched v K r C.z C.η ∩ fresh (delay (stamp r) r) ⁻¹' A) ∩ landing v K r C.x C.η

/-- A measurable trial at a random stopping time can be embedded after
a successful launch. Its probability costs one factor of order 1/k.
No independence between the trial reward and its duration is required. -/
theorem insertion_lower (hk : Pointed K) (C : Cone.Corridor K v p C₀ (weighted v K)) :
    ∃ c > (0:ℝ), ∀ k : ℝ, 1 ≤ k →
      ∀ {σ : Path d → ℝ≥0∞}, Stop σ → ∀ {A : Set (Path d)}, Decided σ A →
        (∀ x ∈ A, confined σ (spanTime C.D p k) C.η x) →
        Decided (enter v K) (injected C (spanTime C.D p k) A) ∧
        c/k ≤ (world d).real (landing v K (spanTime C.D p k) C.y C.η) ∧
        c/k*(world d).real A ≤ (world d).real (injected C (spanTime C.D p k) A) := by
  obtain ⟨a,ha,ha'⟩ := launch_pair hk C
  obtain ⟨b,hb,hb'⟩ := landing_lower hk C (w := C.x) (by simp)
  refine ⟨min a (b*a),by positivity,?_⟩
  intro k hk' σ hσ A hA hconf
  let r := spanTime C.D p k
  let τ : Path d → ℝ≥0∞ := delay (stamp r) r
  let U := launched v K r C.z C.η
  let V := U ∩ fresh τ ⁻¹' A
  have hr : 0 < r := span_pos C.pos.2.2.2.2 hk' p
  have ht : Stop τ := (const_stop r).delay r
  have hu : Decided τ U := launched_decided hk v r _ _
  have hv : Decided (after τ σ) V := hu.after ht hA
  have hs : V ⊆ reach (after τ σ) v K r C.H := fun x hx =>
    reach_after (C := C) hk hr hx.1 (hA.2 _ hx.2).1 (hconf _ hx.2)
  have he : (world d).real V = (world d).real U*(world d).real A := by
    have hh := restart (wiener_spec (High.identityMatrix d)) ht hu hA.1
    change world d V = world d U*world d A at hh
    rw [measureReal_def,hh,ENNReal.toReal_mul]
    rfl
  have hp := hb' hr (ht.after hσ) hv hs
  rw [he] at hp
  have hk₀ := (zero_lt_one.trans_le hk').le
  refine ⟨decided_at_exit hv (fun _ hx => (hs hx).1) (landing_decided hk v _ _ _),
    (div_le_div_of_nonneg_right (min_le_left _ _) hk₀).trans (ha' k hk').1,?_⟩
  refine le_trans ?_ hp
  rw [← mul_assoc b]
  exact mul_le_mul_of_nonneg_right
    ((div_le_div_of_nonneg_right (min_le_right _ _) hk₀).trans
      (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (ha' k hk').2 hb.le))
    measureReal_nonneg

theorem mark_event {τ : Path d → ℝ≥0∞} {A : Set (Path d)}
    (ht : Stop τ) (ha : Decided τ A) :
    ∃ D : Set (Stopped d), MeasurableSet D ∧
      ∀ x, τ x ≠ ∞ → (parts τ 0 x ∈ D ↔ x ∈ A) := by
  refine ⟨Prod.snd ⁻¹' A,ha.1.preimage measurable_snd,?_⟩
  intro x hx
  let y := clip x (τ x).toNNReal
  have he : Agree (τ x).toNNReal x y := by
    intro t hh
    change x t = x (min t (τ x).toNNReal)
    rw [min_eq_left hh]
  change y ∈ A ↔ x ∈ A
  refine ⟨fun hy => (ha.2 _ hy).2 x ?_,fun hh => (ha.2 _ hh).2 y he⟩
  rw [ht.equal_of_agree hx he]
  exact fun t hh => (he t hh).symm

#print axioms insertion_lower
#print axioms mark_event

end
end KiwiLean.P5e.TubeD
