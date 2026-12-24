import KiwiLean.P5e.ConeTrace

/-! Transfer from fine finite grids to open exits and compact landings. -/
namespace KiwiLean.P5e.Wedge
open MeasureTheory Metric Filter
open scoped Topology
noncomputable section

def Escapes (Z : ℝ → ℂ) : Prop :=
  ∃ t ∈ Set.Icc (0:ℝ) 1, 1/2 < ‖Z t‖ ∧
    ∀ u ∈ Set.Icc (0:ℝ) t, 0 < margin (Z u)

def Clear (ε : ℝ) (Z : ℝ → ℂ) : Prop :=
  ∃ t ∈ Set.Icc (0:ℝ) 1, 1/2 < ‖Z t‖ ∧
    ∀ u ∈ Set.Icc (0:ℝ) t, ε ≤ v (Z u)

def Lands (Z : ℝ → ℂ) : Prop :=
  ∃ t ∈ Set.Icc (0:ℝ) 1, Z t ∈ landing ∧
    ∀ u ∈ Set.Icc (0:ℝ) t, 0 < margin (Z u)

theorem Escapes.eventually {Z : ℝ → ℂ} (h : Escapes Z) (hc : Continuous Z) :
    ∀ᶠ n : ℕ in atTop, Clear ((n:ℝ)⁻¹) Z := by
  obtain ⟨t,ht,hr,hw⟩ := h
  obtain ⟨u,hu,hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr ht.1) (v_cont.comp hc).continuousOn
  have hp := (v_pos _).mpr (hw u hu)
  filter_upwards [tendsto_inv_atTop_nhds_zero_nat.eventually (gt_mem_nhds hp)] with n hn
  exact ⟨t,ht,hr,fun w h' ↦ hn.le.trans (hmin h')⟩

namespace Game
variable {s ε : ℝ} {b : ℂ} (A : Game s ε b) {X : ℝ → Plane}

theorem clear_radius (hc : Continuous X) (hw : Clear ε (track s b X)) :
    ∀ᶠ N in atTop, A.radius (sample N X) N := by
  obtain ⟨t,ht,hr,hv⟩ := hw
  have hz := track_cont hc s b
  have hn := (hz.norm.tendsto t).comp (limit_index ht.1)
  filter_upwards [A.fine_eventually hz,hn.eventually (lt_mem_nhds hr),
    eventually_gt_atTop 0] with N hf hh hN
  let i := index N t
  have hi : i ≤ N := index_le ht.2 N
  obtain ⟨j,hj,hz',hj',_⟩ := A.trace hN hf hi
  have he : 1/2 < ‖A.reg.run (sample N X) i‖ := by
    rw [hz']
    rcases hj' with rfl|hm
    · exact hh
    by_contra! h
    apply hm
    have hu : (i:ℝ) ≤ t*N := Nat.floor_le (mul_nonneg ht.1 (Nat.cast_nonneg N))
    have h' : (j:ℝ)/N ≤ t := (div_le_iff₀ (by positivity)).mpr ((Nat.cast_le.mpr hj).trans hu)
    exact ⟨hv _ ⟨by positivity,h'⟩,h⟩
  have hn' : A.reg.run (sample N X) i ∉ core ε := fun hh ↦ he.not_ge hh.2
  unfold radius
  rw [A.locked _ hi hn']
  exact he.le

theorem favorable_lands (hc : Continuous X)
    (hw : ¬ (Lands (track s b X) ∨ ‖track s b X 1‖ ≤ 1/2)) :
    ∀ᶠ N in atTop, ¬ A.favorable (sample N X) N := by
  filter_upwards [A.fine_eventually (track_cont hc s b),eventually_gt_atTop 0] with N hf hN
  intro hh
  obtain ⟨j,hj,hz,hk,hm⟩ := A.trace hN hf (le_refl N)
  unfold favorable at hh
  rw [hz] at hh
  apply hw
  rcases hh with hl|hc'
  · exact Or.inl ⟨_,⟨by positivity,(div_le_one (by positivity : 0 < (N:ℝ))).mpr
      (Nat.cast_le.mpr hj)⟩,hl,hm⟩
  · have he := hk.resolve_right (not_not.mpr hc')
    subst j
    rw [div_self (by positivity : (N:ℝ) ≠ 0)] at hc'
    exact Or.inr hc'.2

#print axioms clear_radius
#print axioms favorable_lands
end Game
end
end KiwiLean.P5e.Wedge