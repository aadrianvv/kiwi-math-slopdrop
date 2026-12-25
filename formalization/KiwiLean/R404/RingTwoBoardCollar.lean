import KiwiLean.R404.RingAdaptiveCollars

/-! # A single shoulder for a pair of different conditioned meshes

The source and target need not agree on the conditioning probability:
both are normalized separately, then the two laws are mixed to select
one index. The event panel can include both sets of lattice domains
without coupling the samples. -/
noncomputable section
namespace KiwiLean.R404.RingTransfer
open Set MeasureTheory
open scoped NNReal Classical

theorem two_board_collar {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (G H : Set Ω)
    (gm : MeasurableSet G) (hm : MeasurableSet H) (gp : 0 < μ.real G) (hp : 0 < ν.real H)
    (E : ι → ℕ → Set Ω) (m : ∀ j i, MeasurableSet (E j i))
    (o : ∀ j, Monotone (E j) ∨ Antitone (E j)) (k : ℕ) (kp : 0 < k) :
    ∃ i < k, let D := ⋃ j, different (E j i) (E j (i+1))
             μ.real (G ∩ D)/μ.real G + ν.real (H ∩ D)/ν.real H ≤
               2*(Fintype.card ι : ℝ)/k := by
  let a : ℝ≥0 := ⟨1/μ.real G,by positivity⟩
  let b : ℝ≥0 := ⟨1/ν.real H,by positivity⟩
  let μ' := a • μ.restrict G
  let ν' := b • ν.restrict H
  have sm (S : Set Ω) : (μ'+ν').real S =
      μ.real (G ∩ S)/μ.real G + ν.real (H ∩ S)/ν.real H := by
    rw [measureReal_add_apply]
    dsimp only [μ',ν']
    rw [measureReal_nnreal_smul_apply,measureReal_nnreal_smul_apply,
      measureReal_restrict_apply' gm,measureReal_restrict_apply' hm,
      inter_comm S G,inter_comm S H]
    change 1/μ.real G*_+1/ν.real H*_ = _
    ring
  have total : (μ'+ν').real univ = 2 := by rw [sm];simp only [inter_univ,div_self gp.ne',div_self hp.ne'];norm_num
  obtain ⟨i,ik,small⟩ := simultaneous_collar (μ'+ν') univ E m o k kp
  refine ⟨i,ik,?_⟩
  rw [univ_inter,sm,total,mul_comm (Fintype.card ι : ℝ) 2] at small
  exact small

#print axioms two_board_collar
end KiwiLean.R404.RingTransfer
