import KiwiLean.R033.InitialEarly

/-! On the likely sets, a stricter finite wall detects survival after a prefix refresh in both directions. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

variable {F : FBM.{0} (1/2)}

theorem initialTest_agree (F : FBM.{0} (1/2)) {h k K : ℕ} (size : firstDyadSite K ≤ h)
    (kk : k ≤ K) {B D J δ : ℝ} (bp : 0 < B) (dp : 0 < D) (jp : 0 ≤ J) (pos : 0 < δ)
    (margin : (B+D+1)*exp (-(1/4:ℝ)*J) ≤ δ) (L η : ℝ)
    (U : Set (DyadicWorld F))
    (ok : ∀ z ∈ U, (∀ sg, initialHeight F h k sg z ≤ D) ∧
        ∀ sg, ∀ t ∈ escapeWindow h,
          wallRead F h sg z t ≤ radialShave (cutClock k) (1/4) δ (forwardBarrier h L η) t)
    {z x : DyadicWorld F} (hz : z ∈ U) (small : ∀ sg, initialHeight F h K sg z ≤ D)
    (fresh : ∀ sg, initialHeight F (firstDyadSite k+2) k sg x ≤ B)
    (surv : initialReplace k z x ∈ symmetricPhysicalEvent F h L η → initialReplace k z x ∈ U) :
    let s := cutClock k+J
    let r := δ * exp (-(1/4:ℝ)*(s-log 2)) / 2
    s ≤ cutClock K → D * exp (-2*(cutClock K-s)) ≤ r →
    2*s-log 2 ≤ log ((h:ℝ)+2) →
    (initialReplace k z x ∈ symmetricPhysicalEvent F h L η ↔
      initialReplace k z x ∈ initialTest F K s L η r) := by
  intro s r loc gap far
  let y := initialReplace k z x
  have ks : cutClock k ≤ s := le_add_of_nonneg_right jp
  have eq (t : ℝ) (ht : t ≤ s) :
      forwardBarrier h L η t = L * exp (-η * (t-log 2)) := by
    unfold forwardBarrier
    rw [min_eq_left (by linarith only [ht,far] : t-log 2 ≤ log ((h:ℝ)+2)-t)]
  constructor
  · intro ha
    rw [initialTest,physicalSignedEvent_read]
    intro sg t ht
    have mem : t ∈ escapeWindow h := ⟨ht.1,by linarith only [ht.2,ht.1,far]⟩
    have bound := (ok y (surv ha)).2 sg t mem
    rw [radialShave,eq t ht.2] at bound
    have low := (abs_le.mp (initialEarly_bound F size kk dp loc gap (small sg) x ht.2)).1
    have m : 2*r ≤ δ * exp (-(1/4)*|t-cutClock k|) := initialSmallMargin pos ks ht
    unfold y at bound
    linarith only [bound,low,m]
  intro ha
  change y ∈ physicalSignedEvent F h (escapeWindow h) (forwardBarrier h L η) (forwardBarrier h L η)
  rw [physicalSignedEvent_read]
  rw [initialTest,physicalSignedEvent_read] at ha
  intro sg t ht
  rcases le_total t s with te|te
  · rw [eq t te]
    have hi := (abs_le.mp (initialEarly_bound F size kk dp loc gap (small sg) x te)).2
    unfold y
    linarith only [hi,ha sg t ⟨ht.1,te⟩]
  exact initialLate_bound F ((firstDyad_strict.monotone kk).trans size) bp dp jp margin
    (fresh sg) ((ok z hz).1 sg) te _ ((ok z hz).2 sg t ht)

#print axioms initialTest_agree
end KiwiLean.R033
