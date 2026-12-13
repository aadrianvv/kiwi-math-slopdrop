import KiwiLean.P5e.SpacedHits
import KiwiLean.P5e.WienerMesh

/-! No modulus of continuity is needed to transfer a finite list
of spaced visits to an open disk. Work on meshes refining the Q cells. -/
namespace KiwiLean.P5e.Cooldown
open Real MeasureTheory Filter
noncomputable section

def Windowed (Q k : ℕ) (c : Plane) (X : ℝ → Plane) : Prop :=
  ∃ t : ℕ → ℝ, (∀ j < k, 0 ≤ t j ∧ t j ≤ 1 ∧ radial (X (t j)-c) < 1/(Q:ℝ)) ∧
    ∀ j, j+1 < k → t j+1/(Q:ℝ) ≤ t (j+1)

variable {Q k M : ℕ} {c : Plane} {s t : ℝ}

theorem floor_spacing (hq : 0 < Q) (hs : 0 ≤ s) (ht : s+1/(Q:ℝ) ≤ t) (M : ℕ) :
    index (M*Q) s + M ≤ index (M*Q) t := by
  apply Nat.le_floor
  rw [Nat.cast_add]
  have hl : (index (M*Q) s : ℝ) ≤ s*((M*Q:ℕ):ℝ) := Nat.floor_le (by positivity)
  have he : (s+1/(Q:ℝ))*((M*Q:ℕ):ℝ) = s*((M*Q:ℕ):ℝ)+M := by
    rw [add_mul,Nat.cast_mul]
    field_simp
  exact (add_le_add hl (le_refl (M:ℝ))).trans (he.ge.trans
    (mul_le_mul_of_nonneg_right ht (by positivity)))

theorem Windowed.mesh {X : ℝ → Plane} (hs : Windowed Q k c X) (hq : 0 < Q)
    (hx : Continuous X) :
    ∀ᶠ M : ℕ in atTop, Spaced (1/(Q:ℝ)) M k (M*Q) c (sample (M*Q) X) := by
  obtain ⟨t,ht,hg⟩ := hs
  have hm : Tendsto (fun M : ℕ ↦ M*Q) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_right n hq) tendsto_id
  have he : ∀ᶠ M : ℕ in atTop, ∀ j ∈ Finset.range k,
      radial (sample (M*Q) X (index (M*Q) (t j))-c) < 1/(Q:ℝ) := by
    refine (eventually_all_finset _).mpr fun j hj ↦ ?_
    have hw := ht _ (Finset.mem_range.mp hj)
    have hc : Continuous (fun t ↦ radial (X t - c)) := by unfold radial; fun_prop
    exact (((hc.tendsto _).comp (limit_index hw.1)).comp hm).eventually (gt_mem_nhds hw.2.2)
  filter_upwards [he] with M hM
  exact ⟨fun j ↦ index (M*Q) (t j),fun j hj ↦
    ⟨index_le (ht j hj).2.1 _,(hM j (Finset.mem_range.mpr hj)).le⟩,fun j hj ↦
      floor_spacing hq (ht j (by omega)).1 (hg _ hj) _⟩

theorem refinement (hq : 0 < Q) (hm : 0 < M) :
    Mesh (1/(Q:ℝ)) ((M*Q:ℕ):ℝ)⁻¹ (M*Q) ∧ (M:ℝ)*((M*Q:ℕ):ℝ)⁻¹ = 1/(Q:ℝ) := by
  have hp : (0:ℝ) < ((M*Q:ℕ):ℝ) := by positivity
  have he : (M:ℝ)*((M*Q:ℕ):ℝ)⁻¹ = 1/(Q:ℝ) := by rw [Nat.cast_mul]; field_simp
  have hl := le_mul_of_one_le_left (inv_nonneg.mpr hp.le) (show (1:ℝ) ≤ M by exact_mod_cast hm)
  exact ⟨⟨inv_pos.mpr hp,hl.trans_eq he,div_le_one_of_le₀ (by exact_mod_cast hq)
    (by positivity),mul_inv_cancel₀ hp.ne'⟩,he⟩

theorem windowed_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ → Plane} (H : PlanarLaw X μ)
    (hq : 0 < Q) (k : ℕ) (c : Plane) :
    μ.real {ω | Windowed Q k c (X ω)} ≤
      exp 1 * (score (1/(Q:ℝ)) ^ k * budget (1/(Q:ℝ))) := by
  refine eventual_bound (U := fun M ↦ {ω | Spaced (1/(Q:ℝ)) M k (M*Q) c (sample (M*Q) (X ω))})
    (fun ω hw ↦ Windowed.mesh hw hq (H.continuous ω)) ?_
  filter_upwards [eventually_gt_atTop 0] with M hm
  obtain ⟨h₁,h₂⟩ := refinement hq hm
  exact spaced_bound h₁ h₂ (H.mesh _ (by positivity)) k c

#print axioms windowed_bound
end
end KiwiLean.P5e.Cooldown