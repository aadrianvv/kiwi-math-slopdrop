import KiwiLean.R404.MixOpt

/-! # A strict improvement from the positive part of the local likelihood -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge
open Set Filter MeasureTheory Nolin Nolin.Gates Clock PivotalAngle
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Classical
open GPSLocal GPSMarks Real
variable {s r b t n m : ℕ} {S : Set Site} {E F : Set Config} {ε : ℝ}
variable {d : ℝ}

theorem broad_lower (s m t : ℕ) (e : Remote r E) (dp : 0 ≤ d) :
    broad 0 r m t E - broad s r m t E ≤
    broad 0 r m t (opt s r m t d) + d*broad 0 r m t E := by
  let A := opt s r m t d
  have rem : Remote r A := opt_remote ..
  have no := opt_no (e.inter rem.compl) (show E ∩ Aᶜ ⊆ (opt s r m t d)ᶜ from inter_subset_right)
  have cut := broad_split 0 r m t E rem.meas
  have upper := broad_mono 0 r m t (show E ∩ A ⊆ A from inter_subset_right)
  have lower := broad_mono s r m t (show E ∩ Aᶜ ⊆ E from inter_subset_left)
  have b := mul_le_mul_of_nonneg_left (broad_mono 0 r m t
    (show E ∩ Aᶜ ⊆ E from inter_subset_left)) dp
  change _ ≤ broad 0 r m t A + _
  linarith only [no,cut,upper,lower,b]

theorem broad_gain (s m t : ℕ) (e : Remote r E) (dp : 0 ≤ d) :
    broad 0 r m t E - broad s r m t E + d*broad 0 r m t (opt s r m t d ∩ Eᶜ) ≤
      broad 0 r m t (opt s r m t 0) - broad s r m t (opt s r m t 0) := by
  let A := opt s r m t d
  let B := opt s r m t 0
  have a : Remote r A := opt_remote ..
  have b : Remote r B := opt_remote ..
  have ab : A ⊆ B := opt_mono _ _ _ _ dp
  have no := opt_no (e.inter b.compl)
    (show E ∩ Bᶜ ⊆ (opt s r m t 0)ᶜ from inter_subset_right)
  have yes := opt_yes (a.inter e.compl)
    (show A ∩ Eᶜ ⊆ opt s r m t d from inter_subset_left)
  have weak := opt_yes ((b.inter e.compl).inter a.compl)
    (show (B ∩ Eᶜ) ∩ Aᶜ ⊆ opt s r m t 0 from inter_subset_left.trans inter_subset_left)
  have identity : (B ∩ Eᶜ) ∩ A = A ∩ Eᶜ := by
    ext x;exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨ab h.1,h.2⟩,h.1⟩⟩
  have cut (j : ℕ) := broad_split j r m t E b.meas
  have split (j : ℕ) := broad_split j r m t B e.meas
  have last (j : ℕ) := broad_split j r m t (B ∩ Eᶜ) a.meas
  rw [inter_comm B E] at split
  rw [identity] at last
  change _ + d*broad 0 r m t (A ∩ Eᶜ) ≤ broad 0 r m t B - broad s r m t B
  linarith only [no,yes,weak,cut 0,cut s,split 0,split s,last 0,last s]

def bias (s t : ℕ) (E : Set Config) := law 0 t E - law s t E

theorem opt_lower (first : Approx 0 r m t ε) (next : Approx s r m t ε)
    (e : Remote r E) (dp : 0 ≤ d) (small : ε ≤ 1) :
    bias s t E ≤ law 0 t (opt s r m t d) + 2*d + 2*ε := by
  have bound := mul_le_mul_of_nonneg_left
    ((first E).2.trans (add_le_add (law_le ..) small)) dp
  unfold bias
  linarith only [broad_lower s m t e dp,bound,(first E).1,(next E).2,(first (opt s r m t d)).2]

theorem opt_gain (first : Approx 0 r m t ε) (next : Approx s r m t ε)
    (e : Remote r E) (dp : 0 ≤ d) :
    bias s t E + d*law 0 t (opt s r m t d ∩ Eᶜ) - 2*ε ≤ bias s t (opt s r m t 0) := by
  have bound := mul_le_mul_of_nonneg_left (first (opt s r m t d ∩ Eᶜ)).1 dp
  unfold bias
  linarith only [broad_gain s m t e dp,bound,(first E).1,(next E).2,
    (first (opt s r m t 0)).2,(next (opt s r m t 0)).1]

#print axioms opt_lower
#print axioms opt_gain
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge
