import KiwiLean.R404.DriveArcTracking
import KiwiLean.R404.DriveArcWindow
import KiwiLean.R404.DriveAlarm

/-! The first passage of the shifted comparison process locates
the actual physical region. The comparison time need not be a
continuity point of a hitting functional. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric
namespace Shadow

open ChartPlan
variable {U : Set Site} {ε K A M b : ℝ} {P : ChartPlan U ε K A M b}
    {ω : Config} {L δ t : ℝ} {a : ℝ → ℝ} {Z : Set ℂ} {j : ℕ}

structure Fit {V : Set Site} {u k A' M' β : ℝ} (Q : ChartPlan V u k A' M' β)
    (ν : Config) (L δ t : ℝ) (a : ℝ → ℝ) (Z : Set ℂ) (j : ℕ) : Prop where
  level : j ≤ V.ncard
  span : t ∈ Icc (Q.clock ν j) (Q.clock ν (j+1))
  bound : t ≤ L
  driver : Q.closeDriver ν a L δ
  inner : Q.back ν 0 j '' ball 0 (1-δ) ⊆ Z
  outer : Z ⊆ Q.back ν 0 j '' ball 0 1

def moment (a f : ℝ → ℝ) (c L r : ℝ) :=
  sInf (arrivals (fun v => a v + c) f L r)

theorem locate_between {k : ℕ} (jk : j ≤ k) (s : P.clock ω j ≤ t) (u : t ≤ P.clock ω k) :
    ∃ i ∈ Icc j k, t ∈ Icc (P.clock ω i) (P.clock ω (i+1)) := by
  induction k,jk using Nat.le_induction with
  | base => exact ⟨j,⟨le_rfl,le_rfl⟩,s,u.trans (P.clock_mono ω (Nat.le_succ _))⟩
  | succ k le ih =>
    rcases le_total t (P.clock ω k) with l | l
    · obtain ⟨i,hi,e⟩ := ih l
      exact ⟨i,⟨hi.1,hi.2.trans (Nat.le_succ _)⟩,e⟩
    exact ⟨k,⟨le,Nat.le_succ _⟩,l,u⟩

theorem TrackArc.fit {p c d r : ℝ} {f : ℝ → ℝ} (T : TrackArc P p)
    (dom : Domain U) (rp : 0 < r) (dr : d ≤ r) (er : ε ≤ r) (mr : 40*mesh ε ≤ r)
    (late : L < log (radius U)/2) (early : P.clock ω U.ncard ≤ L)
    (tracks : T.Tracks ω a f c d L r) (safe : T.secure (3*r) ω)
    (tiny : 3*(3*r)^(1/2:ℝ) ≤ δ) (close : P.closeDriver ω a L δ) :
    ∃ i, Fit P ω L δ (moment a f c L r) a (T.actual ω) i := by
  let k := T.hit ω r
  let j := T.hit ω (3*r)
  have jk : j ≤ k := T.hit_mono ω (by linarith : r ≤ 3*r)
  have le : k ≤ T.hit ω d := T.hit_mono ω dr
  have sm : P.clock ω k ≤ L := (P.clock_mono ω (T.hit_bound ω r)).trans early
  have near : 2*π-T.angle ω k ≤ r := by
    rw [TrackArc.angle,Mark.angle,sub_sub_cancel]
    exact T.small_at_hit ω r dom er (sm.trans_lt late)
  let S := arrivals (fun v => a v + c) f L r
  have arrive : P.clock ω k ∈ S := by
    have err := (abs_le.mp (tracks k le _ (left_mem_Icc.mpr
      (P.clock_mono ω (Nat.le_succ k))) sm)).1
    refine ⟨⟨(P.clock_zero ω).symm.trans_le (P.clock_mono ω (Nat.zero_le k)),sm⟩,?_⟩
    linarith only [err,near]
  have low : P.clock ω j ∈ lowerBounds S := by
    intro x hx
    by_contra! h
    obtain ⟨i,hi,hx'⟩ := P.locate ω hx.1.1 _ h
    have err := (abs_le.mp (tracks i (hi.le.trans (jk.trans le)) x hx' hx.1.2)).2
    exact hi.not_ge (T.hit_le ω (3*r) (.inr (by linarith only [err,hx.2])))
  have high := csInf_le (show BddBelow S from ⟨_,low⟩) arrive
  obtain ⟨i,hi,span⟩ := locate_between jk (le_csInf ⟨_,arrive⟩ low) high
  refine ⟨i,hi.2.trans (T.hit_bound ω r),span,high.trans sm,close,?_,T.upper r ω mr hi.2⟩
  exact (image_mono (ball_subset_ball (sub_le_sub_left tiny 1))).trans
    (T.lower (3*r) ω (by linarith only [rp,mr]) safe hi.1
      (((P.clock_mono ω hi.2).trans sm).trans_lt late))

#print axioms TrackArc.fit

end Shadow

end
end KiwiLean.R404.Triangular.Drive
