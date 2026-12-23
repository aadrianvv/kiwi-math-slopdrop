import KiwiLean.S0002.StereographicFrame
import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.LinearCombination

/-! Coordinate frame comparison: any two orthonormal frames of the same
plane differ by a genuine two-dimensional orthogonal map. -/
namespace KiwiLean.S0002.StereographicFrame

def cross (a b : Vec) : Vec := ![a 1*b 2-a 2*b 1, a 2*b 0-a 0*b 2, a 0*b 1-a 1*b 0]

lemma dot_comm (a b : Vec) : dot a b=dot b a := by unfold dot; ring
lemma cross_anti (a b : Vec) : cross a b = -cross b a := by
  ext i; fin_cases i <;> simp [cross] <;> ring
lemma cross_right_smul (a b : Vec) (k : ℝ) : cross a (k • b) = k • cross a b := by
  ext i; fin_cases i <;> simp [cross] <;> ring
lemma cross_right_sub (a b c : Vec) : cross a (b-c) = cross a b-cross a c := by
  ext i; fin_cases i <;> simp [cross] <;> ring
lemma cross_triple (a b c : Vec) : cross a (cross b c) = dot a c • b - dot a b • c := by
  ext i; fin_cases i <;> simp [cross,dot] <;> ring
lemma cross_orth_left (a b : Vec) : dot a (cross a b)=0 := by simp [dot,cross]; ring
lemma cross_orth_right (a b : Vec) : dot b (cross a b)=0 := by simp [dot,cross]; ring
lemma cross_sq (a b : Vec) : dot (cross a b) (cross a b)=dot a a*dot b b-(dot a b)^2 := by
  simp [dot,cross]; ring

lemma dot_self_zero {v : Vec} (h : dot v v = 0) : v=0 := by
  have h' : (v 0)^2+(v 1)^2+(v 2)^2=0 := by unfold dot at h; nlinarith [h]
  ext i
  fin_cases i
  · have hs : (v 0)^2=0 := by nlinarith [sq_nonneg (v 0),sq_nonneg (v 1),sq_nonneg (v 2)]
    simpa using hs
  · have hs : (v 1)^2=0 := by nlinarith [sq_nonneg (v 0),sq_nonneg (v 1),sq_nonneg (v 2)]
    simpa using hs
  · have hs : (v 2)^2=0 := by nlinarith [sq_nonneg (v 0),sq_nonneg (v 1),sq_nonneg (v 2)]
    simpa using hs

/-- Two unit vectors with zero cross product are equal up to sign. -/
lemma cross_zero_parallel (a b : Vec) (ha : dot a a=1) (hb : dot b b=1)
    (hc : cross a b=0) : a=b ∨ a= -b := by
  have hh := cross_sq a b
  rw [hc,ha,hb,show dot (0:Vec) 0=0 by simp [dot],one_mul] at hh
  have hprod : (dot a b-1)*(dot a b+1)=0 := by nlinarith [hh]
  rcases mul_eq_zero.mp hprod with hp|hp
  · left
    apply sub_eq_zero.mp
    apply dot_self_zero
    unfold dot at *
    simp
    nlinarith [ha,hb,hp]
  · right
    apply eq_neg_iff_add_eq_zero.mpr
    apply dot_self_zero
    unfold dot at *
    simp
    nlinarith [ha,hb,hp]

/-- The two vectors in a unit frame span the plane perpendicular to n.
No chosen phase or orientation is assumed. -/
theorem plane_coordinates (e g n v : Vec) (he : dot e e=1) (hg : dot g g=1)
    (hn : dot n n=1) (heg : dot e g=0) (hen : dot e n=0) (hgn : dot g n=0)
    (hvn : dot v n=0) : v = dot v e • e + dot v g • g := by
  let c := cross e g
  have hc : dot c c=1 := by dsimp [c]; rw [cross_sq,he,hg,heg]; norm_num
  have hne : dot n e=0 := by rw [dot_comm,hen]
  have hng : dot n g=0 := by rw [dot_comm,hgn]
  have hnc : cross n c=0 := by dsimp [c]; rw [cross_triple,hne,hng]; simp
  have hc0 : c=n ∨ c= -n := cross_zero_parallel c n hc hn (by rw [cross_anti,hnc,neg_zero])
  have hcv : dot c v=0 := by
    rcases hc0 with h|h <;> rw [h] <;> simp [dot] at hvn ⊢ <;> linarith
  have hcg : cross c g= -e := by
    rw [cross_anti]; dsimp [c]; rw [cross_triple,dot_comm g e,heg,hg]; simp
  have hce : cross c e=g := by
    rw [cross_anti]; dsimp [c]; rw [cross_triple,he,heg]; simp
  have h1 : cross c v=dot v e • g - dot v g • e := by
    rw [cross_anti]; dsimp [c]; rw [cross_triple]
    ext i; simp
  have h2 : cross c (cross c v)= -v := by rw [cross_triple,hcv,hc]; simp
  rw [h1,cross_right_sub,cross_right_smul,cross_right_smul,hcg,hce] at h2
  ext i
  have hi := congrFun h2 i
  simp at hi ⊢
  linarith

end KiwiLean.S0002.StereographicFrame

namespace KiwiLean.S0002.StereographicFrame

lemma dot_comb (e g : Vec) (a b c d : ℝ) :
    dot (a • e + b • g) (c • e + d • g) =
      a*c*dot e e + a*d*dot e g + b*c*dot g e + b*d*dot g g := by
  simp [dot]
  ring

/-- An orthonormal pair in the same plane is related by a unit phase and
an optional orientation reversal. This is the coordinate input for the
phase-invariance of squared Laurent Fourier coefficients. -/
theorem plane_phase (e g n E G : Vec) (he : dot e e=1) (hg : dot g g=1)
    (hn : dot n n=1) (heg : dot e g=0) (hen : dot e n=0) (hgn : dot g n=0)
    (hE : dot E E=1) (hG : dot G G=1) (hEG : dot E G=0)
    (hEn : dot E n=0) (hGn : dot G n=0) :
    ∃ a b s : ℝ, a^2+b^2=1 ∧ (s=1 ∨ s= -1) ∧
      E=a•e+b•g ∧ G=(-s*b)•e+(s*a)•g := by
  let a := dot E e
  let b := dot E g
  let c := dot G e
  let d := dot G g
  have hEc : E=a•e+b•g := plane_coordinates e g n E he hg hn heg hen hgn hEn
  have hGc : G=c•e+d•g := plane_coordinates e g n G he hg hn heg hen hgn hGn
  have hge : dot g e=0 := by rw [dot_comm,heg]
  have h1 : a^2+b^2=1 := by
    rw [hEc,dot_comb,he,hg,heg,hge] at hE
    nlinarith [hE]
  have h2 : c^2+d^2=1 := by
    rw [hGc,dot_comb,he,hg,heg,hge] at hG
    nlinarith [hG]
  have h3 : a*c+b*d=0 := by
    rw [hEc,hGc,dot_comb,he,hg,heg,hge] at hEG
    nlinarith [hEG]
  let s := a*d-b*c
  have hs : s^2=1 := by
    have H : s^2=(a^2+b^2)*(c^2+d^2)-(a*c+b*d)^2 := by dsimp [s]; ring
    rw [H,h1,h2,h3]; norm_num
  have hsign : s=1 ∨ s= -1 := by
    have h : (s-1)*(s+1)=0 := by nlinarith [hs]
    rcases mul_eq_zero.mp h with h|h
    · left; linarith
    · right; linarith
  have hc : c= -s*b := by
    dsimp [s]
    linear_combination a*h3-c*h1
  have hd : d=s*a := by
    dsimp [s]
    linear_combination b*h3-d*h1
  exact ⟨a,b,s,h1,hsign,hEc,by rw [hGc,hc,hd]⟩

end KiwiLean.S0002.StereographicFrame

#print axioms KiwiLean.S0002.StereographicFrame.plane_phase
