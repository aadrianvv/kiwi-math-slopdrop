import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Data.ZMod.Basic

/-! Kagey's right triangular prism question, Wave 52.8. After translating
one vertex to the origin the six vertices are 0,u,v,w,u+w,v+w. The Gram
conditions express an equilateral base, perpendicular height and squared
height/side ratio T. -/
namespace KiwiLean.Wave52_8
open Finset
def dot {n : ℕ} (u v : Fin n → ℚ) := ∑ i, u i * v i

def Prism (n : ℕ) (T : ℚ) := ∃ u v w : Fin n → ℚ,
  0 < dot u u ∧ dot v v = dot u u ∧ 2*dot u v = dot u u ∧
  dot u w = 0 ∧ dot v w = 0 ∧ dot w w = T * dot u u

-- Left multiplication by the conjugate of u, in rational quaternion coordinates.
private def product (u x : Fin 4 → ℚ) : Fin 4 → ℚ :=
  ![dot u x, u 0*x 1-u 1*x 0-u 2*x 3+u 3*x 2,
    u 0*x 2+u 1*x 3-u 2*x 0-u 3*x 1, u 0*x 3-u 1*x 2+u 2*x 1-u 3*x 0]

private theorem similarity (u x y : Fin 4 → ℚ) :
    dot (product u x) (product u y) = dot u u * dot x y := by
  simp [product,dot,Fin.sum_univ_succ]
  ring

private theorem normalize {T : ℚ} (h : Prism 4 T) :
    ∃ z t : Fin 3 → ℚ, dot z z = 3 ∧ dot z t = 0 ∧ dot t t = T := by
  obtain ⟨u,v,w,hm,hv,huv,huw,hvw,hw⟩ := h
  let m := dot u u
  let p := product u v
  let q := product u w
  have hp : dot p p = m*m := by rw [similarity,hv]
  have hq : dot q q = m*(T*m) := by rw [similarity,hw]
  have hpq : dot p q = 0 := by rw [similarity,hvw,mul_zero]
  have p0 : 2*p 0 = m := huv
  have q0 : q 0 = 0 := huw
  have nz : m ≠ 0 := ne_of_gt hm
  refine ⟨fun i => 2*p i.succ/m, fun i => q i.succ/m, ?_, ?_, ?_⟩
  all_goals simp [dot,Fin.sum_univ_succ] at hp hq hpq ⊢
  all_goals rw [q0] at hq hpq
  all_goals field_simp [nz]
  all_goals nlinarith [congrArg (fun x : ℚ => x*x) p0]

-- A rational reflection takes z to (1,1,1). Its image of t lies in the
-- coordinate-sum-zero plane, whose squared norms give the binary form.
private theorem to_plane {z t : Fin 3 → ℚ} (hz : dot z z = 3) (ht : dot z t = 0) :
    ∃ x y : ℚ, dot t t = x^2+y^2+(x+y)^2 := by
  let d : Fin 3 → ℚ := fun i => z i-1
  let D := dot d d
  by_cases hD : D = 0
  · have H : (z 0-1)^2+(z 1-1)^2+(z 2-1)^2 = 0 := by
      simpa [D,d,dot,Fin.sum_univ_succ,pow_two,add_assoc] using hD
    have e (i : Fin 3) : z i = 1 := by
      apply sub_eq_zero.mp
      apply sq_eq_zero_iff.mp
      have hi : i = 0 ∨ i = 1 ∨ i = 2 := (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) i
      rcases hi with rfl | rfl | rfl <;> nlinarith only [H,sq_nonneg (z 0-1),sq_nonneg (z 1-1),sq_nonneg (z 2-1)]
    simp [dot,Fin.sum_univ_succ,e] at ht
    refine ⟨t 0,t 1,?_⟩
    simp [dot,Fin.sum_univ_succ]
    nlinarith [congrArg (fun x : ℚ => x*x) (show t 2 = -(t 0+t 1) by linarith)]
  · let c := 2*dot d t / D
    let a : Fin 3 → ℚ := fun i => t i-c*d i
    have hc : c*D = 2*dot d t := by dsimp [c]; field_simp
    have hd : 2*(d 0+d 1+d 2) = -D := by
      simp [D,d,dot,Fin.sum_univ_succ] at hz ⊢
      linarith only [hz]
    have hs : a 0+a 1+a 2 = 0 := by
      have hh := congrArg (fun x : ℚ => c*x) hd
      simp [a,d,dot,Fin.sum_univ_succ] at hc ht hh ⊢
      linarith only [hc,ht,hh]
    have norm : dot a a = dot t t := by
      have hh := congrArg (fun x : ℚ => c*x) hc
      simp [a,D,dot,Fin.sum_univ_succ] at hh ⊢
      rcases hh with hh | hh
      · linarith only [congrArg (fun x : ℚ => c*x) hh]
      · simp [hh]
    refine ⟨a 0,a 1,?_⟩
    rw [← norm]
    simp [dot,Fin.sum_univ_succ]
    nlinarith [congrArg (fun x : ℚ => x*x) (show a 2 = -(a 0+a 1) by linarith)]

theorem norm_necessary {T : ℚ} (h : Prism 4 T) : ∃ s r : ℚ, 2*T = s^2+3*r^2 := by
  obtain ⟨z,t,hz,ht,hT⟩ := normalize h
  obtain ⟨x,y,hxy⟩ := to_plane hz ht
  exact ⟨2*x+y,y,by rw [← hT,hxy]; ring⟩

theorem norm_sufficient {T : ℚ} (pos : 0 < T) (h : ∃ s r : ℚ, 2*T = s^2+3*r^2) :
    Prism 3 T := by
  obtain ⟨s,r,hr⟩ := h
  let a := -3*r-s
  let b := 2*s
  refine ⟨![a,b,-a-b],![-b,a+b,-a],![2*T,2*T,2*T],?_,?_,?_,?_,?_,?_⟩
  all_goals simp [a,b,dot,Fin.sum_univ_succ]
  all_goals nlinarith [congrArg (fun x : ℚ => T*x) hr]

private theorem pad {n : ℕ} {T : ℚ} (h : Prism n T) : Prism (n+1) T := by
  obtain ⟨u,v,w,h⟩ := h
  let f (x : Fin n → ℚ) : Fin (n+1) → ℚ := Fin.cons 0 x
  have dd (x y : Fin n → ℚ) : dot (f x) (f y) = dot x y := by simp [dot,f,Fin.sum_univ_succ]
  exact ⟨f u,f v,f w,by simpa only [dd] using h⟩

theorem ratio_classification {T : ℚ} (hT : 0 < T) :
    (Prism 4 T ↔ Prism 3 T) ∧ (Prism 4 T ↔ ∃ s r : ℚ, 2*T = s^2+3*r^2) :=
  ⟨⟨fun h => norm_sufficient hT (norm_necessary h),pad⟩,
   ⟨norm_necessary,fun h => pad (norm_sufficient hT h)⟩⟩

private theorem descent (d : ℕ) (hd : 0 < d) (x y : ℤ) :
    x^2+3*y^2 ≠ 2*(d:ℤ)^2 := by
  induction d using Nat.strong_induction_on generalizing x y with
  | h d ih =>
    intro he
    have modEq := congrArg (fun z : ℤ => (z : ZMod 3)) he
    push_cast at modEq
    have zero3 : (3 : ZMod 3) = 0 := by decide
    rw [zero3,zero_mul,add_zero] at modEq
    have both : ∀ a b : ZMod 3, a^2 = 2*b^2 → a=0 ∧ b=0 := by decide
    obtain ⟨hx,hd'⟩ := both _ _ modEq
    obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x 3).mp hx
    obtain ⟨b,hb⟩ := (ZMod.natCast_eq_zero_iff d 3).mp hd'
    have hb' : (d : ℤ) = 3*b := by exact_mod_cast hb
    norm_num at ha
    rw [ha,hb'] at he
    have eqy : y^2 = 3*(2*(b:ℤ)^2-a^2) := by linarith only [he]
    have my := congrArg (fun z : ℤ => (z : ZMod 3)) eqy
    push_cast at my
    rw [zero3,zero_mul] at my
    obtain ⟨c,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd y 3).mp ((by decide : ∀ a : ZMod 3, a^2=0 → a=0) _ my)
    norm_num at hc
    rw [hc] at he
    exact ih b (by omega) (by omega) a c (by linarith only [he])

private theorem no_norm_two (s r : ℚ) : 2 ≠ s^2+3*r^2 := by
  intro h
  have hs := Rat.num_div_den s
  have hr := Rat.num_div_den r
  rw [← hs,← hr] at h
  field_simp at h
  apply descent (s.den*r.den) (Nat.mul_pos s.den_pos r.den_pos)
    (s.num*r.den) (r.num*s.den)
  push_cast
  exact_mod_cast (show ((s.num:ℚ)*r.den)^2 + 3*((r.num:ℚ)*s.den)^2 =
    2*((s.den:ℚ)*r.den)^2 by linarith only [h])

theorem uniform_four_impossible : ¬ Prism 4 1 := by
  intro h
  obtain ⟨s,r,e⟩ := norm_necessary h
  exact no_norm_two s r (by simpa using e)

/-- Integer coordinates, using the same dot product after inclusion in ℚ. -/
def LatticePrism (n : ℕ) (T : ℚ) := ∃ u v w : Fin n → ℤ,
  let U := fun i => (u i : ℚ)
  let V := fun i => (v i : ℚ)
  let W := fun i => (w i : ℚ)
  0 < dot U U ∧ dot V V = dot U U ∧ 2*dot U V = dot U U ∧
  dot U W = 0 ∧ dot V W = 0 ∧ dot W W = T * dot U U

theorem clear_denominators {n : ℕ} {T : ℚ} : LatticePrism n T ↔ Prism n T := by
  constructor
  · rintro ⟨u,v,w,h⟩
    exact ⟨fun i => (u i : ℚ),fun i => (v i : ℚ),fun i => (w i : ℚ),h⟩
  · rintro ⟨u,v,w,hm,hv,huv,huw,hvw,hw⟩
    let A := univ.image u ∪ univ.image v ∪ univ.image w
    let D := A.prod Rat.den
    have pos : 0 < D := Finset.prod_pos fun q _ => q.den_pos
    have clear (q : ℚ) (hq : q ∈ A) : ∃ a : ℤ, (a : ℚ) = D*q := by
      obtain ⟨k,hk⟩ := Finset.dvd_prod_of_mem Rat.den hq
      refine ⟨q.num * (k : ℤ),?_⟩
      change (_ : ℚ) = (A.prod Rat.den : ℕ)*q
      rw [hk]
      push_cast
      rw [← Rat.mul_den_eq_num]
      ring
    choose a ha using fun i => clear (u i) (by simp [A])
    choose b hb using fun i => clear (v i) (by simp [A])
    choose c hc using fun i => clear (w i) (by simp [A])
    have scale (x y : Fin n → ℚ) :
        dot (fun i => D*x i) (fun i => D*y i) = (D:ℚ)^2*dot x y := by
      unfold dot
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    refine ⟨a,b,c,?_⟩
    dsimp only
    simp only [ha,hb,hc,scale,hv,huw,hvw,hw,mul_zero]
    have hpos : (0:ℚ) < D := by exact_mod_cast pos
    refine ⟨?_,by trivial,?_,by trivial,by trivial,?_⟩
    · positivity
    · linarith only [congrArg (fun z : ℚ => (D:ℚ)^2*z) huv]
    · ring

theorem lattice_ratio_classification {T : ℚ} (hT : 0 < T) :
    (LatticePrism 4 T ↔ LatticePrism 3 T) ∧
    (LatticePrism 4 T ↔ ∃ s r : ℚ, 2*T = s^2+3*r^2) := by
  simpa only [clear_denominators] using ratio_classification hT

theorem uniform_dimension (n : ℕ) : LatticePrism n 1 ↔ 5 ≤ n := by
  rw [clear_denominators]
  have extend {a b : ℕ} (h : a ≤ b) (p : Prism a 1) : Prism b 1 := by
    induction h with
    | refl => exact p
    | step _ ih => exact pad ih
  constructor
  · intro h
    by_contra! hn
    exact uniform_four_impossible (extend (by omega) h)
  · intro hn
    apply extend hn
    refine ⟨![1,-1,0,0,0],![1,0,-1,0,0],![0,0,0,1,1],?_⟩
    norm_num [dot,Fin.sum_univ_succ]

#print axioms lattice_ratio_classification
#print axioms uniform_dimension
end KiwiLean.Wave52_8
