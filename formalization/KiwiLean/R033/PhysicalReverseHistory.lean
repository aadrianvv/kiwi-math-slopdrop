import KiwiLean.R033.ReverseHistoryConvergence

/-! All reversed cumulative paths are observed on one conditional
dyadic world. At every fixed depth the translations coincide exactly
once that depth lies inside the finite window. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

def reversePhysicalHistory (F : FBM.{0} (1/2)) (h K : ℕ) (sg : Bool) (s : ℝ)
    (z : DyadicWorld F) : ReverseHistory :=
  fun j => reversePhysicalPath F h (K-j) sg (reverseClock s j) z

theorem reversePhysicalHistory_meas (F : FBM.{0} (1/2)) (h K : ℕ) (sg : Bool) (s : ℝ) :
    Measurable (reversePhysicalHistory F h K sg s) :=
  Measurable.of_eval fun _ => reversePhysicalPath_meas ..

theorem reverseClock_translate (s : ℝ) {j K : ℕ} (hj : j ≤ K) :
    cutClock (K-j) - reverseClock s j = cutClock K - s := by
  rw [cutClock_embedding,cutClock_embedding,Nat.cast_sub hj,reverseClock]
  ring

theorem reverseClock_inside {j K : ℕ} (hj : j ≤ K) {w : ℝ} {S : Set ℝ}
    (inside : Icc (cutClock K - (w + j * log 2)) (cutClock K) ⊆ S) :
    Icc (cutClock (K-j) - w) (cutClock (K-j)) ⊆ S := by
  apply Subset.trans _ inside
  rw [cutClock_embedding,cutClock_embedding,Nat.cast_sub hj]
  apply Icc_subset_Icc
  · exact le_of_eq (by ring)
  · linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (log_pos (by norm_num : (1:ℝ)<2)).le]

theorem physical_history_observation (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W] (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {h : ℕ} (h2 : 2 ≤ h) (S : Set ℝ) (ne : S.Nonempty)
    (band : ∀ t ∈ S, 2 ≤ exp t ∧ exp t ≤ (h:ℝ)+2)
    (g : ℝ → ℝ) (cg : Continuous g) (gp : ∀ t ∈ S, 0 ≤ g t)
    (K : ℕ) (sg : Bool) (s : ℝ) (f : ℝ → ℝ)
    (wall : ∀ t, g (t + (cutClock K-s)) ≤ f t)
    {P : ProbabilityMeasure ReverseHistory}
    (law : MeasurePreserving (reversePhysicalHistory F h K sg s)
      (ProbabilityTheory.cond W (physicalSignedEvent F h S g g)) (P : Measure ReverseHistory))
    {j : ℕ} (hj : j ≤ K) {w : ℝ}
    (inside : Icc (cutClock K - (w + j * log 2)) (cutClock K) ⊆ S) :
    Nonempty (ReverseObservation F (P.map (reverseAt j)) (reverseClock s j) f (fun y t => y t) w) := by
  refine ⟨⟨W,ind,noise,h,h2,S,ne,band,g,cg,gp,K-j,sg,reverseClock_inside hj inside,?_,
    reversePhysicalPath F h (K-j) sg (reverseClock s j),fun _ _ => rfl,?_⟩⟩
  · rwa [reverseClock_translate s hj]
  intro B mb
  let A := physicalSignedEvent F h S g g
  let path := reversePhysicalPath F h (K-j) sg (reverseClock s j)
  have pm : Measurable path := reversePhysicalPath_meas ..
  have push : MeasurePreserving path (ProbabilityTheory.cond W A)
      ((P.map (reverseAt j)) : Measure C(ℝ,ℝ)) :=
    (MeasurePreserving.mk (reverseAt_continuous j).measurable rfl).comp law
  rw [← push.map_eq,measureReal_def,Measure.map_apply pm mb,cond_apply' (pm mb) W]
  simp only [Measure.real,ENNReal.toReal_mul,ENNReal.toReal_inv,div_eq_mul_inv]
  exact mul_comm ..

#print axioms physical_history_observation
end KiwiLean.R033
