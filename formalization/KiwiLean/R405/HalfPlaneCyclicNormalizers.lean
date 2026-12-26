import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Tactic

/-! # Normalizers of the genuine cyclic half-plane groups
The upper-half-plane matrix is tested through its actual rational action.
Three interior arguments recover all coefficients; boundary continuity and
the Möbius classification on a multiply connected surface are unnecessary.
-/
namespace KiwiLean.R405
open Set Function Matrix Complex
open scoped MatrixGroups UpperHalfPlane
noncomputable section

/-- A quadratic identity on the upper half-plane determines the three
coefficients. The equally spaced test points are genuine interior points. -/
private theorem half_plane_quadratic (a b c:ℂ)
    (h:∀z:ℂ,0<z.im → a*z^2+b*z+c=0) : a=0 ∧ b=0 ∧ c=0 := by
  have h₀:=h I (by simp)
  have h₁:=h (I+1) (by simp)
  have h₂:=h (I+2) (by simp)
  have ha:a=0 := by linear_combination (h₂+h₀)/2-h₁
  rw [ha] at h₁ h₀
  have hb:b=0 := by linear_combination h₁-h₀
  exact ⟨ha,hb,by simpa only [hb,zero_mul,zero_add] using h₀⟩

def mobRead (a b c d:ℝ) (z:ℂ) : ℂ := (a*z+b)/(c*z+d)

/-- Translation generator normalizer: the possible negative action on the
infinite cyclic group is impossible for a holomorphic half-plane map, and
the resulting transformation is an ordinary translation. -/
theorem parabolic_normalizer_is_translation (a b c d t u:ℝ) (det:0<a*d-b*c)
    (ht:t≠0) (sg:u=t ∨ u= -t)
    (h:∀z:ℂ,0<z.im → mobRead a b c d (z+t)=mobRead a b c d z+u) :
    u=t ∧ c=0 ∧ ∃v:ℝ,∀z:ℂ,mobRead a b c d z=z+v := by
  have hu:u≠0 := sg.elim (fun h => h ▸ ht) (fun h => h ▸ neg_ne_zero.mpr ht)
  let A:ℂ:=a;let B:ℂ:=b;let C:ℂ:=c;let D:ℂ:=d;let T:ℂ:=t;let U:ℂ:=u
  have den (z:ℂ) (hz:0<z.im) : C*z+D≠0 := by
    intro he
    have H:=congrArg Complex.im he
    change ((c:ℂ)*z+d).im=0 at H
    simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,zero_mul,
      add_zero] at H
    have hc: c=0 := (mul_eq_zero.mp H).resolve_right hz.ne'
    have hD:d=0 := by simpa [C,D,hc] using he
    simp [hc,hD] at det
  have E := half_plane_quadratic (U*C^2) (U*(C^2*T+2*C*D))
    (U*D*(C*T+D)-T*(A*D-B*C)) (by
      intro z hz
      have eq:=h z hz
      change (A*(z+T)+B)/(C*(z+T)+D)=(A*z+B)/(C*z+D)+U at eq
      have hz':0<(z+T).im := by simpa [T] using hz
      let p := A*(z+T)+B
      let q := C*(z+T)+D
      let k := A*z+B
      let l := C*z+D
      have q0 : q≠0 := den _ hz'
      have l0 : l≠0 := den _ hz
      have ee : p/q = k/l+U := eq
      rw [div_add' _ _ _ l0,div_eq_div_iff q0 l0] at ee
      dsimp [p,q,k,l] at ee
      linear_combination -ee)
  have hc':C=0 := by
    have hcz: C^2=0 := (mul_eq_zero.mp E.1).resolve_left (Complex.ofReal_ne_zero.mpr hu)
    by_contra hn
    exact (pow_ne_zero 2 hn) hcz
  have hc:c=0 := Complex.ofReal_injective hc'
  have dd:a*d>0 := by simpa [hc] using det
  have hd:d≠0 := fun he => by simp [he] at dd
  have HV:u*d^2=t*(a*d) := by
    have ee:=E.2.2
    rw [hc'] at ee
    have Q : U*D^2 = T*(A*D) := by linear_combination ee
    dsimp [U,D,T,A] at Q
    exact_mod_cast Q
  have same:u=t := sg.elim id fun opposite => by
    rw [opposite] at HV
    have zero:t*(a*d+d^2)=0 := by linear_combination -HV
    exact False.elim ((ne_of_gt (by positivity : 0<a*d+d^2)) ((mul_eq_zero.mp zero).resolve_left ht))
  have ad:a=d := by
    rw [same] at HV
    have da:d*(a-d)=0 := by
      have Z:d^2=a*d := mul_left_cancel₀ ht HV
      linear_combination -Z
    exact sub_eq_zero.mp ((mul_eq_zero.mp da).resolve_left hd)
  refine ⟨same,hc,b/d,fun z => ?_⟩
  unfold mobRead
  simp only [hc,Complex.ofReal_zero,zero_mul,zero_add,ad,Complex.ofReal_div]
  field_simp [Complex.ofReal_ne_zero.mpr hd]

/-- Every hyperbolic generator normalizer is either a positive dilation or a
reciprocal dilation; in the latter case its square is precisely the identity.
No action on the boundary of the quotient surface is assumed. -/
theorem hyperbolic_normalizer_shapes (a b c d ρ σ:ℝ) (det:0<a*d-b*c) (hr:0<ρ) (hs:σ≠1)
    (h:∀z:ℂ,0<z.im → mobRead a b c d (ρ*z)=σ*mobRead a b c d z) :
    (∃v:ℝ,0<v ∧ ∀z:ℂ,mobRead a b c d z=v*z) ∨
    (∃v:ℝ,v<0 ∧ ∀z:ℂ,mobRead a b c d z=v/z) := by
  let A:ℂ:=a;let B:ℂ:=b;let C:ℂ:=c;let D:ℂ:=d;let R:ℂ:=ρ;let S:ℂ:=σ
  have den (z:ℂ) (hz:0<z.im) : C*z+D≠0 := by
    intro he
    have H:=congrArg Complex.im he
    change ((c:ℂ)*z+d).im=0 at H
    simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,zero_mul,
      add_zero] at H
    have hc: c=0 := (mul_eq_zero.mp H).resolve_right hz.ne'
    have hD:d=0 := by simpa [C,D,hc] using he
    simp [hc,hD] at det
  have E:=half_plane_quadratic ((1-S)*A*C*R) ((R-S)*A*D+(1-S*R)*B*C) ((1-S)*B*D) (by
    intro z hz
    have eq:=h z hz
    change (A*(R*z)+B)/(C*(R*z)+D)=S*((A*z+B)/(C*z+D)) at eq
    have hz':0<(R*z).im := by simpa [R] using mul_pos hr hz
    let p := A*(R*z)+B
    let q := C*(R*z)+D
    let k := A*z+B
    let l := C*z+D
    have q0 : q≠0 := den _ hz'
    have l0 : l≠0 := den _ hz
    have ee : p/q = S*(k/l) := eq
    rw [← mul_div_assoc,div_eq_div_iff q0 l0] at ee
    dsimp [p,q,k,l] at ee
    linear_combination ee)
  have f1 : (1:ℂ)-S≠0 := sub_ne_zero.mpr (Complex.ofReal_ne_one.mpr hs).symm
  have rr : R≠0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have ac:a*c=0 := by
    have e:((1:ℂ)-S)*(A*C)=0 := by
      have := (mul_eq_zero.mp E.1).resolve_right rr
      linear_combination this
    have HH := (mul_eq_zero.mp e).resolve_left f1
    dsimp [A,C] at HH
    exact_mod_cast HH
  have bd:b*d=0 := by
    have e:((1:ℂ)-S)*(B*D)=0 := by linear_combination E.2.2
    have HH := (mul_eq_zero.mp e).resolve_left f1
    dsimp [B,D] at HH
    exact_mod_cast HH
  rcases mul_eq_zero.mp ac with ha|hc
  · have hb:b≠0 := by intro hb;simp [ha,hb] at det
    have hd := (mul_eq_zero.mp bd).resolve_left hb
    have neg:b*c<0 := by linarith [show 0<0-b*c by simpa [ha] using det]
    have hn:c≠0 := fun h => by simp [h] at neg
    right
    refine ⟨b/c,(div_neg_iff.mpr ((mul_neg_iff.mp neg))),fun z => ?_⟩
    simp only [mobRead,ha,hd,Complex.ofReal_zero,zero_mul,add_zero,zero_add,Complex.ofReal_div,
      div_div, mul_comm (c:ℂ) z]
  · have hd:d≠0 := by intro hd;simp [hc,hd] at det
    have hb := (mul_eq_zero.mp bd).resolve_right hd
    have pos:a*d>0 := by simpa [hc] using det
    left
    refine ⟨a/d,(div_pos_iff.mpr (mul_pos_iff.mp pos)),fun z => ?_⟩
    simp only [mobRead,hc,hb,Complex.ofReal_zero,zero_mul,add_zero,zero_add,Complex.ofReal_div]
    ring

#print axioms parabolic_normalizer_is_translation
#print axioms hyperbolic_normalizer_shapes
end
end KiwiLean.R405
