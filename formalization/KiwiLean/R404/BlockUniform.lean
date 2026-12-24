import KiwiLean.R404.BlockCircuit
import KiwiLean.R404.GateLocalLower

/-! A uniform enlargement estimate for block pivotal probabilities.
The small physical window is needed only at the size of the enlarged
block. The ambient crossing can be arbitrarily large. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin.Gates
open Set MeasureTheory KiwiLean.R398.Arm Pivotal RectPivotal ArmMenger
open scoped Classical

theorem block_mono {B C : Set Site} (sub : B ⊆ C) (A : Set Config) :
    blockPivot A B ⊆ blockPivot A C := by
  rintro ω ⟨⟨ν,hν,e⟩,⟨μ,hμ,f⟩⟩
  exact ⟨⟨ν,hν,e.mono (compl_subset_compl.mpr sub)⟩,⟨μ,hμ,f.mono (compl_subset_compl.mpr sub)⟩⟩

theorem uniform_enlargement {D : ℝ → Set Site} {B M H : ℝ}
    (disks : PhysicalArm.DiskMasks D B) (papers : CriticalPaperLimits D)
    (env : CriticalEnvelope M H) :
    ∃ b K : ℝ, 0 < b ∧ 0 < K ∧ ∀ (n t : ℕ) (z : Site), 20 ≤ t → innerBlock n z t →
    ∀ p : Icc (0:ℝ) 1, (p:ℝ) < 1/2 → (1/2-(p:ℝ))*(t:ℝ)^(3/4:ℝ) ≤ b →
    ∀ (I : Finset Site) (E : Site → Set Site), boxAround z t ⊆ ⋃ i ∈ I, E i →
    (siteLaw p).real (blockPivot (horizontalRect 0 0 n n) (boxAround z (t/4))) ≤
      K * ∑ i ∈ I, (siteLaw p).real (blockPivot (horizontalRect 0 0 n n) (E i)) := by
  obtain ⟨e,q,ep,qp,windows⟩ := local_windows disks papers env
  let c := (q^(2*20+1))^4
  have cp : 0 < c := by unfold c; positivity
  let L : ℝ := (804:ℝ)^(3/4:ℝ)
  have lp : 0 < L := by unfold L; positivity
  refine ⟨e/L,2/c,div_pos ep lp,by positivity,?_⟩
  intro n t z ht inner p pc dose I E cover
  have bound : (1/2-(p:ℝ)) * ((804*t:ℕ):ℝ)^(3/4:ℝ) ≤ e := by
    push_cast
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 804) (Nat.cast_nonneg _),mul_left_comm]
    exact (mul_comm _ _).trans_le ((le_div_iff₀ lp).mp dose)
  obtain ⟨white,black⟩ := windows (804*t) t (by omega) le_rfl p pc bound
  have u : c ≤ (siteLaw p).real (openSurroundingCircuit z t) :=
    white.open_circuit (by omega) z ht (by decide : 20 ≤ 20) (by omega)
  have v : c ≤ (siteLaw p).real (closedShortcutCircuit z t) := by
    rw [measureReal_closedCircuit]
    exact black.open_circuit (by omega) z ht (by decide : 20 ≤ 20) (by omega)
  let F := fun i => E i ∩ boxAround z t
  have eq : boxAround z t = ⋃ i ∈ I, F i := by
    ext x
    constructor
    · intro h
      obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp (cover h)
      exact mem_iUnion₂.mpr ⟨i,hi,hx,h⟩
    intro h
    obtain ⟨_,_,hx⟩ := mem_iUnion₂.mp h
    exact hx.2
  rw [div_mul_eq_mul_div,le_div_iff₀ cp,mul_comm _ c]
  apply (circuit_cover p inner ht u v I F eq).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Finset.sum_le_sum fun _ _ => measureReal_mono (block_mono inter_subset_left _)

#print axioms uniform_enlargement
end KiwiLean.R404.Triangular.Nolin.Gates
