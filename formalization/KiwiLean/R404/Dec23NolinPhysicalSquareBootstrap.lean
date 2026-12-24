import KiwiLean.R404.Dec23NolinLocalSquareRusso
import KiwiLean.R404.Dec23FourArmFisherBootstrap
import KiwiLean.R404.TriangularRectPivotalSum

/-! No independent characteristic-product lower bound is used. At the
actual first failing square, the Nolin below-length comparison for 4-
and 6-words supplies four-power on the entire parameter segment.
The already-native one-arm induction at r = L/2 upgrades this to the
three- and four-arm rectangle Russo estimate, ruling out first failure
through a fixed small multiple of the physical scale. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin
open Real Set Filter MeasureTheory KiwiLean.R398.Arm Pivotal RectPivotal
open scoped ENNReal Classical Topology

theorem square_russo_from_critical_disk {c η:ℝ} (hc:0<c)(he:0<η)(one:DiskPrefactor c η)
    (K:ℝ)(K1:1≤K):∃M C:ℝ,0≤M ∧ 0<C ∧ LocalSquareRusso K M C := by
  obtain ⟨M,D,env⟩:=criticalEnvelope_of_disk hc he one
  let A:=tripleCoeff M D K
  let B:=pivotalSumConstant (completeCoeff M D A)
  have A1:1≤A:=K1.trans (tripleCoeff_ge K1 M D)
  refine ⟨B,rectRussoConstant A,pivotalSumConstant_nonneg
    ((zero_le_one.trans A1).trans (completeCoeff_ge _ _ _)),
    rectRussoConstant_pos (zero_lt_one.trans_le A1),?_⟩
  intro p n np δRange small four
  have ready:FourReady (minority p) ((n:ℝ)/2) K M D:=by
    refine ⟨(minor_dist p).le.trans δRange,?_,?_⟩
    · simpa only [minor_dist] using small
    intro q hq x k kp limit
    have rk:(k:ℝ)≤n:=by linarith only [limit]
    exact four q hq x k kp (by exact_mod_cast rk)
  have drift:=rect_crossing_probability_difference np np (by omega) (by omega) critical (minority p)
    (K:=A) (fun u hu=>ready.rectangle env K1 (q:=minority p) le_rfl hu
      (by rw [max_self];linarith : (((max n n):ℕ):ℝ) ≤ 2*((n:ℝ)/2)))
  simpa only [minor_dist,max_self] using drift

theorem windows_from_below_length_only {D:ℝ→Set Site} {B C₄ C₆ β:ℝ}
    (disks:PhysicalArm.DiskMasks D B)(powers:DiskPowers D B C₄ C₆ β)
    {ε G:ℝ}(eps:ε<1/2)(words:BelowLengthWords ε G)
    {c η:ℝ} (hc:0<c)(he:0<η)(one:DiskPrefactor c η):
    ∃b:ℝ,0<b ∧ (∃U:ℝ,1≤U ∧ Clock.Window b U) ∧
      ∃V:ℝ,0≤V ∧ ∀(z:Site)(s t:ℕ),1≤s → s<t → ∀p:Icc (0:ℝ) 1,
        |(p:ℝ)-(critical:ℝ)| *(t:ℝ)^(3/4:ℝ)≤b →
        (siteLaw p).real {ω|AnnularShortcutSixArms ω z s t}≤V*((s:ℝ)/(t:ℝ))^(2+β) :=
  protected_four_six_of_russo disks powers eps words (square_russo_from_critical_disk hc he one)

#print axioms square_russo_from_critical_disk
#print axioms windows_from_below_length_only
end KiwiLean.R404.Triangular.Nolin
