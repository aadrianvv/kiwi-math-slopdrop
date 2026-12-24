import KiwiLean.R404.PivotalCardy

/-! # Comparison on marked quadrilaterals by finite descent

The normalized pivotal probability has upper and lower barriers.
In the region of wide angular separations, one may replace a marked
quadrilateral by strictly smaller quadrilaterals satisfying the same
two inequalities. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Real MeasureTheory Set Filter KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel

def decay (δ : ℝ) (Q : Quad) := exp (-δ*log (radius Q.sites))

def barrier (δ sign : ℝ) (Q : Quad) :=
  decay (5/4) Q * testWeight δ (sign*decay δ Q) Q.offsets

def Between (δ low high : ℝ) (Q : Quad) : Prop :=
  low * barrier δ (-1) Q ≤ price Q ∧ price Q ≤ high * barrier δ 1 Q

structure Ready (Q : Quad) {A : ℝ} (D : Calibration A) (δ L ε K C : ℝ) : Prop where
  layer : Layer ε K A
  le : C ≤ A
  thin : C*mesh ε^3 ≤ 1/2
  small : mesh ε ≤ min D.r D.s
  lp : 1 ≤ L
  tiny : 10000*(L*mesh ε) ≤ 1
  dp : 0 < δ
  d1 : δ ≤ 1
  v1 : decay δ Q ≤ 1
  size : decay δ Q * factor δ ≤ 1
  clock : D.coeff*mesh ε ≤ 1/100
  room : 32*(110000+7*D.coeff)*L^3*mesh ε ≤ decay δ Q

namespace Parallel
variable {Q : Quad} {S : Scan Q} {ε C : ℝ} (P : Parallel S ε C)

theorem integrable (g : Quad → ℝ) :
    IntegrableOn (fun ω => g (S.final ω)) P.block.cell (siteLaw critical) := by
  simpa only [Scan.survey_final] using (S.survey (P.fresh Q.sites)).integrable g

theorem decay_next (δ : ℝ) (ω : Config) :
    decay δ (S.final ω) = decay δ Q * exp (δ*dt P.block.start (P.block.next ω)) := by
  have d : dt P.block.start (P.block.next ω) =
      log (radius Q.sites)-log (radius (S.final ω).sites) := P.time ω
  rw [d,decay,decay,← exp_add]
  congr 1
  ring

theorem barrier_next (δ sign : ℝ) :
    P.block.total (fun ω => barrier δ sign (S.final ω)) =
    decay (5/4) Q * P.block.total
      (futureWeight P.block (fun ω => (S.final ω).offsets) δ (sign*decay δ Q)) := by
  have e : (fun ω => barrier δ sign (S.final ω)) = fun ω => decay (5/4) Q *
      futureWeight P.block (fun ω => (S.final ω).offsets) δ (sign*decay δ Q) ω := by
    funext ω
    rw [barrier,P.decay_next,P.decay_next,futureWeight,mul_assoc,←mul_assoc sign]
  rw [e,Block.total,Block.total,integral_const_mul]

theorem barriers {A : ℝ} {D : Calibration A} {δ K L : ℝ}
    (ready : Ready Q D δ L ε K C) (m : maximal Q.offsets) (wide : Wide L Q.offsets) :
    P.block.total (fun ω => barrier δ 1 (S.final ω)) ≤ P.block.mass * barrier δ 1 Q ∧
    P.block.mass * barrier δ (-1) Q ≤ P.block.total (fun ω => barrier δ (-1) (S.final ω)) := by
  have obs := P.observations D ready.layer ready.le ready.thin ready.small
    ready.lp ready.tiny wide
  obtain ⟨a,b⟩ := obs.comparison ready.dp ready.d1 (exp_pos _).le ready.v1 ready.size m
    ready.clock ready.room
  rw [P.barrier_next,P.barrier_next,barrier,barrier,one_mul,neg_one_mul,mul_left_comm P.block.mass,
    mul_left_comm P.block.mass]
  exact ⟨mul_le_mul_of_nonneg_left a (exp_pos _).le,mul_le_mul_of_nonneg_left b (exp_pos _).le⟩

include P in
theorem descend {A : ℝ} {D : Calibration A} {δ K L low high : ℝ}
    (ready : Ready Q D δ L ε K C) (m : maximal Q.offsets) (wide : Wide L Q.offsets)
    (lp : 0 ≤ low) (hp : 0 ≤ high) (smaller : ∀ ω, Between δ low high (S.final ω)) :
    Between δ low high Q := by
  have hit := P.integrable price
  have l := setIntegral_mono_on ((P.integrable (barrier δ (-1))).const_mul low)
    hit P.test.1 (fun ω _ => (smaller ω).1)
  have r := setIntegral_mono_on hit ((P.integrable (barrier δ 1)).const_mul high)
    P.test.1 (fun ω _ => (smaller ω).2)
  rw [integral_const_mul] at l r
  have mart := pivot_martingale S (P.fresh Q.sites) P.test.1
  obtain ⟨a,b⟩ := P.barriers ready m wide
  have one : P.block.mass = 1 := by simp [Block.mass,block]
  rw [one,one_mul] at mart a b
  constructor
  · exact ((mul_le_mul_of_nonneg_left b lp).trans l).trans_eq mart
  exact mart.symm.le.trans (r.trans (mul_le_mul_of_nonneg_left a hp))

end Parallel

/-- At every wide node choose the steepest tip. The permutation of marked
arcs and the treatment of small or narrow quadrilaterals are left to
the geometric construction. -/
theorem finite_comparison {δ low high : ℝ} (family : Set Quad)
    (lp : 0 ≤ low) (hp : 0 ≤ high)
    (step : ∀ Q ∈ family, Between δ low high Q ∨
      ∃ (R : Quad) (S : Scan R) (A : ℝ) (D : Calibration A) (L ε K C : ℝ),
        R.sites = Q.sites ∧ (Between δ low high R → Between δ low high Q) ∧
        Ready R D δ L ε K C ∧ maximal R.offsets ∧ Wide L R.offsets ∧
        Nonempty (Parallel S ε C) ∧ (∀ ω, S.final ω ∈ family)) :
    ∀ Q ∈ family, Between δ low high Q := by
  intro Q
  induction Q using (measure (fun Q : Quad => Q.sites.ncard)).wf.induction with
  | h Q ih =>
    intro hQ
    rcases step Q hQ with done|⟨R,S,A,D,L,ε,K,C,same,go,ready,m,wide,⟨P⟩,inside⟩
    · exact done
    apply go (P.descend ready m wide lp hp _)
    intro ω
    apply ih (S.final ω) _ (inside ω)
    change (S.final ω).sites.ncard < Q.sites.ncard
    rw [← same]
    exact ncard_lt_ncard (P.smaller ω) R.domain.1

#print axioms Parallel.descend
#print axioms finite_comparison
end KiwiLean.R404.Triangular.PivotalAngle
