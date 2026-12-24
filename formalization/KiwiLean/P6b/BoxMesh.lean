import KiwiLean.P6a.GridVolume
import Mathlib

/-! Restricted clique meshes. A down-closed event has an actual volume
limit by quotienting its mesh. Finite box covers allow repeated boxes
and zero endpoints. -/
namespace KiwiLean.P6b.Box
open Finset Filter KiwiLean.P6a
open scoped Classical Topology
noncomputable section

variable {V : Type}

def Down (P : (V → ℝ) → Prop) : Prop := ∀ ⦃x y⦄, x ≤ y → P y → P x

/-- At most Q high vertices on a fixed set. -/
def Few (A : Finset V) (h : ℝ) (Q : ℕ) (f : V → ℝ) : Prop :=
  (A.filter (fun x ↦ h ≤ f x)).card ≤ Q

theorem few_down (A : Finset V) (h : ℝ) (Q : ℕ) : Down (Few A h Q) := by
  intro x y hxy hy
  refine le_trans (card_le_card ?_) hy
  intro i hi
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨h₁,h₂.trans (hxy i)⟩

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) (P : (V → ℝ) → Prop)

def restrictedGrid (k : ℕ) :=
  (grid G k).filter (fun z ↦ P (fun i ↦ (z i : ℝ) / k))

theorem mem_restricted {k : ℕ} {z : V → ℕ} :
    z ∈ restrictedGrid G P k ↔ z ∈ grid G k ∧ P (fun i ↦ (z i : ℝ) / k) := mem_filter

def restrictedVolume : ℝ :=
  limUnder atTop (fun k : ℕ ↦ ((restrictedGrid G P k).card : ℝ) / (k:ℝ)^(Fintype.card V))

theorem restricted_cover (hdn : Down P) :
    Mesh.Cover (Fintype.card V) (fun k ↦ (restrictedGrid G P k).card) := by
  intro j k d hd hk
  apply Mesh.cover_count hd
  intro z hz
  obtain ⟨hg,hp⟩ := (mem_restricted G P).mp hz
  apply (mem_restricted G P).mpr
  constructor
  · apply mem_grid.mpr
    intro S hS
    apply Nat.le_of_mul_le_mul_left _ hd
    rw [mul_sum]
    exact (sum_le_sum (fun i _ ↦ Nat.mul_div_le (z i) d)).trans
      ((mem_grid.mp hg S hS).trans hk)
  · refine hdn ?_ hp
    intro i
    change ((z i / d : ℕ):ℝ) / j ≤ (z i:ℝ) / k
    by_cases h : k = 0
    · have hzi : z i ≤ k := by simpa using mem_grid.mp hg {i} (by simp)
      have he : z i = 0 := by omega
      simp [he]
    have hk' : 0 < k := Nat.pos_of_ne_zero h
    have hj : 0 < j := by
      by_contra! hzero
      rw [show j = 0 by omega,mul_zero] at hk
      omega
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hb : z i / d * k ≤ z i * j := by
      refine (Nat.mul_le_mul_left _ hk).trans ?_
      rw [← mul_assoc,mul_comm (z i/d)]
      exact Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)
    exact_mod_cast hb

theorem restricted_limit (hdn : Down P) :
    Tendsto (fun k : ℕ ↦ ((restrictedGrid G P k).card : ℝ) / (k:ℝ)^(Fintype.card V))
      atTop (𝓝 (restrictedVolume G P)) := by
  have h := Mesh.tendsto_inf (restricted_cover G P hdn)
  rw [restrictedVolume,h.limUnder_eq]
  exact h

private theorem grid_box {k : ℕ} (hk : 0 < k) (a : V → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ((Fintype.piFinset (fun i ↦ range (⌊a i * k⌋₊+1))).card : ℝ) ≤
      (∏ i, (a i + (k:ℝ)⁻¹)) * (k:ℝ)^(Fintype.card V) := by
  have he : (k:ℝ)^(Fintype.card V) = ∏ _i : V, (k:ℝ) := by simp
  rw [Fintype.card_piFinset,Nat.cast_prod,he,← prod_mul_distrib]
  refine prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun i _ ↦ ?_
  rw [card_range,Nat.cast_add_one,add_mul,inv_mul_cancel₀ (by positivity : (k:ℝ) ≠ 0)]
  exact add_le_add (Nat.floor_le (mul_nonneg (ha i) (Nat.cast_nonneg _))) le_rfl

/-- Count a finite cover first, then take the limit with all graph
parameters fixed. No condition on overlaps between boxes. -/
theorem volume_of_cover (hdn : Down P) {Ω : Type} (s : Finset Ω) (a : Ω → V → ℝ)
    (ha : ∀ p ∈ s, ∀ i, 0 ≤ a p i)
    (cover : ∀ x, Feasible G x → (∀ i, 0 ≤ x i) → P x → ∃ p ∈ s, ∀ i, x i ≤ a p i) :
    restrictedVolume G P ≤ ∑ p ∈ s, ∏ i, a p i := by
  have hi : Tendsto (fun k : ℕ ↦ (k:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have ht : Tendsto (fun k : ℕ ↦ ∑ p ∈ s, ∏ i, (a p i + (k:ℝ)⁻¹)) atTop
      (𝓝 (∑ p ∈ s, ∏ i, a p i)) := by
    refine tendsto_finsetSum s fun p _ ↦ tendsto_finsetProd univ fun i _ ↦ ?_
    simpa only [add_zero] using (tendsto_const_nhds (x := a p i)).add hi
  apply le_of_tendsto_of_tendsto (restricted_limit G P hdn) ht
  filter_upwards [eventually_gt_atTop 0] with k hk
  let B (p : Ω) := Fintype.piFinset (fun i ↦ range (⌊a p i * k⌋₊+1))
  have hs : restrictedGrid G P k ⊆ s.biUnion B := by
    intro z hz
    obtain ⟨hg,hp⟩ := (mem_restricted G P).mp hz
    have hf : Feasible G (fun i ↦ (z i:ℝ) / k) := by
      intro S hS
      simp only [div_eq_mul_inv,← sum_mul]
      rw [← div_eq_mul_inv,div_le_one (by positivity)]
      exact_mod_cast mem_grid.mp hg S hS
    obtain ⟨p,hp',hle⟩ := cover _ hf (fun _ ↦ by positivity) hp
    refine mem_biUnion.mpr ⟨p,hp',Fintype.mem_piFinset.mpr fun i ↦ ?_⟩
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor
      ((div_le_iff₀ (by positivity : 0 < (k:ℝ))).mp (hle i))))
  rw [div_le_iff₀ (by positivity),sum_mul]
  refine (Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  exact sum_le_sum fun p hp ↦ grid_box hk (a p) (ha p hp)

#print axioms restricted_limit
#print axioms volume_of_cover
end
end KiwiLean.P6b.Box
