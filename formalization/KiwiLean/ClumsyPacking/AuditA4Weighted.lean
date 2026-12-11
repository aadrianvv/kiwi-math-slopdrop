import KiwiLean.ClumsyPacking.AuditA4Arithmetic
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace KiwiLean.AuditA4
open scoped BigOperators
noncomputable section

variable {ι : Type*} [Fintype ι]
def weighted (w f : ι → ℝ) : ℝ := ∑ i : ι,w i*f i

theorem weighted_add (w f g : ι → ℝ) :
    weighted w (fun i => f i+g i)=weighted w f+weighted w g := by
  simp only [weighted,mul_add,Finset.sum_add_distrib]

theorem weighted_sub (w f g : ι → ℝ) :
    weighted w (fun i => f i-g i)=weighted w f-weighted w g := by
  simp only [weighted,mul_sub,Finset.sum_sub_distrib]

theorem weighted_const_mul (w f : ι → ℝ) (c : ℝ) :
    weighted w (fun i => c*f i)=c*weighted w f := by
  unfold weighted
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem weighted_mono (w : ι → ℝ) (hw : ∀ i, 0≤w i) {f g : ι → ℝ} (h : ∀ i, f i≤g i) :
    weighted w f ≤ weighted w g :=
  Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i))

theorem weighted_forest_bound (w a h v : ι → ℝ) (hw : ∀ i, 0≤w i)
    (hTest : ∀ j, 1≤weighted w a*a j-weighted w h*h j-weighted w v*v j) :
    weighted w (fun _ => 1)≤(weighted w a)^2-(weighted w h)^2-(weighted w v)^2 := by
  have H := weighted_mono w hw hTest
  simp only [weighted_sub,weighted_const_mul,← sq] at H
  exact H

theorem weighted_tree_identity (w a h v : ι → ℝ)
    (hTree : ∀ i, h i+v i=a i-1) :
    weighted w h+weighted w v=weighted w a-weighted w (fun _ => 1) := by
  rw [← weighted_add,← weighted_sub]
  simp_rw [hTree]

theorem normalize_forest_budget {P d H V : ℝ}
    (hP : 0<P) (hd : 0<d) (hSum : H+V=d-P)
    (hIneq : P≤d^2-H^2-V^2) :
    1≤d*forestRate (d/P) ((H-V)/P) := by
  let s := d/P
  let m := (H-V)/P
  have hs : 0<s := div_pos hd hP
  have HD : d=P*s := by dsimp [s]; field_simp
  have HM : H-V=P*m := by dsimp [m]; field_simp
  have HH : H=P*(s-1+m)/2 := by nlinarith
  have HV : V=P*(s-1-m)/2 := by nlinarith
  have HE : (d^2-H^2-V^2)/P = d*forestRate s m := by
    rw [HD,HH,HV]
    unfold forestRate
    field_simp
    ring
  change 1≤d*forestRate s m
  rw [← HE,le_div_iff₀ hP,one_mul]
  exact hIneq

theorem normalize_small_test {P d H V b h v : ℝ}
    (hP : 0<P) (hd : 0<d) (hSum : H+V=d-P) (hB : h+v=b-1) :
    d*b-H*h-V*v =
      d*(b-(((d/P)-1)*(b-1)+((H-V)/P)*(h-v))/(2*(d/P))) := by
  let s := d/P
  let m := (H-V)/P
  have hs : 0<s := div_pos hd hP
  have HD : d=P*s := by dsimp [s]; field_simp
  have HM : H-V=P*m := by dsimp [m]; field_simp
  have HH : H=P*(s-1+m)/2 := by nlinarith
  have HV : V=P*(s-1-m)/2 := by nlinarith
  change d*b-H*h-V*v=d*(b-((s-1)*(b-1)+m*(h-v))/(2*s))
  rw [HD,HH,HV,show b-1=h+v by linarith]
  field_simp
  ring

#print axioms weighted_forest_bound
#print axioms normalize_forest_budget
end
end KiwiLean.AuditA4
