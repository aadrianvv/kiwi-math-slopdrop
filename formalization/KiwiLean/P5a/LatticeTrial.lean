import KiwiLean.P5a.LatticeReturn
import KiwiLean.P5a.LaunchMass

/-! Sum over the bounded menu of delays before pricing future signs.
The delay is chosen from the released state, never from a future toss. -/
namespace KiwiLean.P5a.Crossing.Dual.LatticeHit
open MeasureTheory Set Local Launch
noncomputable section

variable {R d M h c : ℝ} {N j k T : ℕ} {w : ℕ → Bool}
  {π : Measure Proposal} [IsProbabilityMeasure π] {E : Set Tape}

set_option maxHeartbeats 800000 in
theorem return_trial (hp : ∀ᵐ p ∂π, live p) (hr : 0 < R) (hu : w k = true)
    (hM : M ≤ d) (hd : d < R) (hE : Early j E)
    (hh : ∀ ω ∈ E, ω ∈ matched R N w j ∧ boundary (path R N j ω) (k+1) ∧ ready d (path R N j ω))
    (hc : 0 < c)
    (hl : ∀ z, |z| ≤ d → ∃ m ≤ T, c ≤ land π R m ((Ico 0 h).indicator 1) z) :
    c / ((T:ℝ)+1) * (π.real (near M)/2) * (source π).real (E ∩ spells R N w) ≤
      (source π).real (⋃ m : ℕ, trial E R d N k j w (Ico 0 h) m) := by
  let F := released E R d N k j
  let G (i : Fin (T+1)) := F ∩ {ω | c ≤ land π R i.val ((Ico 0 h).indicator 1)
    (offset R (path R N (j+1) ω))}
  let U := ⋃ m : ℕ, trial E R d N k j w (Ico 0 h) m
  have he : Early (j+1) F := early_released R d N k hE
  have hre := release_mass hp hr hM hd hE (fun ω hω ↦ (hh ω hω).2)
  have hc' (ω : Tape) (hω : ω ∈ F) := released_data (fun x hx ↦ (hh x hx).1) hω
  have hf : F ⊆ ⋃ i, G i := by
    intro ω hω
    obtain ⟨m,hm,hz⟩ := hl _ (hc' ω hω).2.2
    exact mem_iUnion.mpr ⟨⟨m,Nat.lt_succ_iff.mpr hm⟩,hω,hz⟩
  have hg (i : Fin (T+1)) : Early (j+1) (G i) := by
    apply early_inter he
    refine ⟨measurableSet_le measurable_const (((land_test hp (cell_test h) R i.val).1.comp
      (offset_meas R)).comp (path_meas R N (j+1))),?_⟩
    intro x y heq
    simp only [mem_ofPred_eq,path_prefix R N (j+1) x y heq]
  have htrial (i : Fin (T+1)) :
      ((1/2:ℝ)^(k+1) * c) * (source π).real (G i) ≤ (source π).real U := by
    have H := (hit_mass hp hr measurableSet_Ico (hg i)
      (fun ω hω ↦ (hc' ω hω.1).2.1) i.val (a := c) (b := 1)
      (J := Ico 0 h) (fun _ hω ↦ ⟨hω.2,((land_test hp (cell_test h) R i.val).2 _).2⟩)).1
    have hs := (hit_signed hp hr hu (J := Ico 0 h) measurableSet_Ico
      (fun _ hx ↦ hx.1) (hg i)
      (fun ω hω ↦ ⟨(hc' ω hω.1).1,(hc' ω hω.1).2.1.1.le⟩)
      (Nat.le_add_right _ i.val)).1
    rw [mul_assoc]
    refine ((mul_le_mul_of_nonneg_left H (by positivity)).trans hs).trans (measureReal_mono ?_)
    rintro ω ⟨⟨hω,h₁⟩,h₂⟩
    exact mem_iUnion.mpr ⟨i.val,⟨hω.1,h₁⟩,h₂⟩
  have hu' := hre.trans ((measureReal_mono hf).trans (measureReal_iUnion_fintype_le G))
  have hs := mul_le_mul_of_nonneg_left hu'
    (show 0 ≤ (1/2:ℝ)^(k+1) * c by positivity)
  rw [Finset.mul_sum] at hs
  have ht := hs.trans (Finset.sum_le_sum (fun i _ ↦ htrial i))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ] at ht
  rw [boundary_mass hp hr w hE (fun ω hω ↦ ⟨(hh ω hω).1,(hh ω hω).2.1⟩)]
  calc
    _ = ((1/2:ℝ)^(k+1) * c * (π.real (near M)/2 * (source π).real E)) /
        ((T:ℝ)+1) := by ring
    _ ≤ _ := (div_le_iff₀ (by positivity)).mpr (ht.trans_eq (mul_comm _ _))

#print axioms return_trial
end
end KiwiLean.P5a.Crossing.Dual.LatticeHit
