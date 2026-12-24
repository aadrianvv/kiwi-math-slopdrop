import KiwiLean.R404.MixRelative

/-! # A uniform critical lower bridge across a fixed annular gap -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge
open Set Filter MeasureTheory Nolin Nolin.Gates Clock PivotalAngle
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Classical
open GPSLocal GPSMarks Shore
variable {R T m l r a n : ℕ} {S : Set Site} {E F : Set Config} {ε : ℝ}

theorem widths (np : 1 ≤ n) (big : 64*(1201*n) ≤ R) :
    let D := 1201*n
    let h := (2*R)/D
    3 ≤ h ∧ 1200*h < (2*R)/n ∧ 16*R ≤ 2*R + 2048*D*(h/64) ∧ 2*(16*R) ≤ 160*D*h := by
  let D := 1201*n
  let h := (2*R)/D
  have dp : 0 < D := by unfold D;omega
  have hp : 64 ≤ h := (Nat.le_div_iff_mul_le dp).mpr (by unfold D;omega)
  have hlo : D*h ≤ 2*R := Nat.mul_div_le ..
  have hi := Nat.mod_add_div (2*R) D
  have rem := Nat.mod_lt (2*R) dp
  change 2*R%D+D*h = _ at hi
  have left : D ≤ D*h := Nat.le_mul_of_pos_right _ (by omega)
  have le : R ≤ D*h := by omega
  have small : h ≤ 128*(h/64) := by omega
  have high := Nat.mul_le_mul_left D small
  rw [← mul_assoc D (128:ℕ),mul_comm D (128:ℕ),mul_assoc (128:ℕ)] at high
  refine ⟨le_trans (by decide : 3 ≤ 64) hp,?_,?_,?_⟩
  · have cost : 1201*h ≤ (2*R)/n := by
      apply (Nat.le_div_iff_mul_le np).mpr
      rw [mul_right_comm];exact hlo
    change 1200*h < _
    omega
  · rw [mul_assoc (2048:ℕ)]
    change 16*R ≤ 2*R + 2048*(D*(h/64))
    omega
  rw [mul_assoc (160:ℕ)]
  change 2*(16*R) ≤ 160*(D*h)
  omega

theorem lower_bridge (charts : DomainCharts) (ep : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℕ in atTop, ∀ T : ℕ, 32*R ≤ T →
      ∀ {S : Set Site} {E F : Set Config}, ReadsColors (boxAround 0 R) E →
      S.Finite → ReadsColors S F → (∀ x ∈ S, 32*R ≤ latticeDist 0 x) →
      max (joint 0 (4*R) E - ε * charge 0 R) 0 *
        max (joint (8*R) T F - ε * charge (32*R) T) 0 ≤ C * joint 0 T (E ∩ F) := by
  obtain ⟨n,np,good⟩ := Shore.unsafe_price ep
  let D := 1201*n
  let N := 2048*D
  have dp : 1 ≤ D := by unfold D;omega
  obtain ⟨C,cp,pay⟩ := grid_price D N dp
  obtain ⟨L,large⟩ := eventually_atTop.mp good
  refine ⟨C,cp,?_⟩
  filter_upwards [eventually_ge_atTop (64*D+L)] with R big
  intro T rt S E F er fin fr out
  have rp : 1 ≤ R := by omega
  have tp : 1 ≤ T := by omega
  obtain ⟨a,M,left⟩ := large (2*R) (by omega)
  obtain ⟨b,K,right⟩ := large (16*R) (by omega)
  obtain ⟨hp,sep,many,size⟩ := widths (show 1 ≤ n by omega) (R:=R) (show 64*D ≤ R by omega)
  apply (mul_le_mul (left_loss (E:=E) rp M left) (right_loss (F:=F) tp K right)
    (le_max_right ..) measureReal_nonneg).trans
  rw [← cut_independent M K er fin fr out rp,joint,← inter_assoc (frozen 0 0 T) E F]
  have pay' := pay (s:=8*R) (T:=T) (E:=E) charts M K (by omega) (by omega) (by omega) hp
    (Nat.div_le_div_right (by omega)) sep many size (by rwa [show 2*R/2=R by omega]) fin fr
    (fun x hx => by have := out x hx;omega)
  rw [show 2*(2*R)=4*R by omega] at pay'
  exact pay'

#print axioms lower_bridge
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge
