import KiwiLean.R398.PeelLocalChart

/-! # Bounded physical access to a prescribed chart arc

A radial segment deep inside the chart has uniformly bounded image
when the conformal radius is bounded. A short crosscut attaches its
outer end to the boundary inside any prescribed angular tolerance. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Set Filter Metric Real KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Topology

def accessDepth (h : ℝ) := Crosscut.factor 1 * h
def accessBound (M h : ℝ) := M * (exp (-1024 * log (accessDepth h)) + 1)

theorem accessDepth_pos {h : ℝ} (p : 0 < h) : 0 < accessDepth h :=
  mul_pos (Crosscut.factor_pos _) p

theorem accessDepth_le {h : ℝ} (p : 0 < h) : accessDepth h ≤ h/8 := by
  unfold accessDepth
  linarith only [mul_le_mul_of_nonneg_right (Crosscut.factor_le 1) p.le]

variable {V : Set Site} (D : DiskMap V)

include D in
theorem clearance_zero : clearance V 0 ≤ radius V := by
  have p := D.clearance_pos D.origin
  have cap := Complex.norm_deriv_le_div_of_mapsTo_ball
    (D.back.1.mono (clearance_ball V 0))
    (show MapsTo D.project (ball 0 (clearance V 0)) (closedBall (D.project 0) 1) by
      rw [D.back_zero]
      exact fun _ hx => ball_subset_closedBall (D.onto (clearance_ball V 0 hx))) p
  rw [D.deriv_project,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos D.pos,
    inv_eq_one_div,one_div_le_one_div D.pos p] at cap
  exact cap

theorem accessBound_pos {M h : ℝ} (mp : 0 < M) : 0 < accessBound M h :=
  mul_pos mp (add_pos (exp_pos _) zero_lt_one)

theorem bounded_interior {M h : ℝ} (top : radius V ≤ M) (hp : 0 < h)
    {z : ℂ} (depth : ‖z‖ ≤ 1 - accessDepth h) : ‖D.map z‖ ≤ accessBound M h := by
  obtain ⟨b,hb,eq⟩ := D.nearest_outside 0
  have low := accessDepth_pos hp
  have lt : ‖z‖ < 1 := by linarith only [depth,low]
  obtain ⟨L⟩ := Distortion.lift (b := b) zero_lt_one D.regular.1
    (D.left.injOn.mono ball_subset_closedBall)
    (fun w hw eq => hb (eq ▸ D.into hw))
  have norm : dist (D.map z) b ≤ dist (D.map 0) b * exp (-1024 * log (accessDepth h)) := by
    have hz : z ∈ ball (0:ℂ) 1 := by rwa [mem_ball,dist_zero_right]
    rw [dist_eq_norm,dist_eq_norm,← L.value _ hz,← L.value _ (mem_ball_self zero_lt_one),
      Complex.norm_exp,Complex.norm_exp,← exp_add,exp_le_exp]
    have cmp := (Complex.re_le_norm _).trans (L.change lt)
    rw [Complex.sub_re] at cmp
    linarith only [cmp,log_le_log low (by linarith only [depth] : accessDepth h ≤ 1-‖z‖)]
  have start : dist (D.map 0) b ≤ M := by
    rw [D.zero,← eq]
    exact (clearance_zero D).trans top
  have tri := dist_triangle (D.map z) b 0
  rw [dist_zero_right,dist_comm b 0] at tri
  rw [D.zero] at norm start
  unfold accessBound
  linarith only [tri,norm,start,mul_le_mul_of_nonneg_right start (exp_pos (-1024*log (accessDepth h))).le]

open Crosscut

def ray (b : ℂ) (l : ℝ) := ((1-l:ℝ):ℂ)*b

theorem ray_norm {b : ℂ} (unit : ‖b‖ = 1) {l : ℝ} (small : l ≤ 1) :
    ‖ray b l‖ = 1-l := by
  rw [ray,norm_mul,unit,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]

theorem ray_dist {b : ℂ} (unit : ‖b‖ = 1) {l : ℝ} (lp : 0 < l) :
    dist (ray b l) b = l := by
  rw [dist_comm,dist_eq_norm,ray,Complex.ofReal_sub,Complex.ofReal_one,sub_mul,one_mul,
    sub_sub_cancel,norm_mul,unit,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos lp]

theorem cut_arc {b : ℂ} (unit : ‖b‖ = 1) {l : ℝ} (lp : 0 < l) (le : l ≤ 1) :
    ∃ K : Set ℂ, IsPreconnected K ∧ ray b l ∈ K ∧ (∃ z ∈ K, ‖z‖ = 1) ∧
      K ⊆ closure {z : ℂ | z ∈ ball (0:ℂ) 1 ∧ dist z b = l} := by
  let f := fun t => polar b (point (log l) t)
  have c : Continuous f := by
    have eq (t : ℝ) : point (log l) t = (log l:ℂ) + (t:ℂ)*Complex.I := by
      apply Complex.ext <;> simp [point]
    simp only [f,polar,eq]
    fun_prop
  let a := arccos (l/2)
  have p : 0 < a := arccos_pos.mpr (by linarith)
  have cs : cos a = l/2 := cos_arccos (by linarith) (by linarith)
  have size (t : ℝ) : ‖f t‖^2 = 1 + l^2 - 2*l*cos t := by
    unfold f polar
    rw [norm_mul,unit,one_mul,polar_sq,exp_log lp]
  refine ⟨f '' Icc 0 a,(isPreconnected_Icc.image _ c.continuousOn),?_,
    ⟨f a,mem_image_of_mem f (right_mem_Icc.mpr p.le),?_⟩,?_⟩
  · have eq : point (log l) 0 = (log l:ℂ) := by apply Complex.ext <;> simp [point]
    refine ⟨0,left_mem_Icc.mpr p.le,?_⟩
    unfold f polar
    rw [eq,← Complex.ofReal_exp,exp_log lp,ray,Complex.ofReal_sub,Complex.ofReal_one,mul_comm]
  · nlinarith only [norm_nonneg (f a),size a,congrArg (fun x => 2*l*x) cs]
  rw [← closure_Ico p.ne]
  apply (image_closure_subset_closure_image c).trans
  apply closure_mono
  rintro _ ⟨t,ht,rfl⟩
  constructor
  · rw [mem_ball,dist_zero_right,← sq_lt_sq₀ (norm_nonneg _) zero_le_one,size]
    have gt := cos_lt_cos_of_nonneg_of_le_pi ht.1 (arccos_le_pi _) ht.2
    rw [cs] at gt
    nlinarith only [gt,lp]
  rw [dist_comm,dist_eq_norm]
  unfold f polar
  rw [mul_sub,mul_one,sub_sub_cancel,norm_mul,unit,one_mul,Complex.norm_exp]
  exact exp_log lp

theorem short_access {M h : ℝ} (top : radius V ≤ M) (hp : 0 < h) (hs : h ≤ 1)
    {b : ℂ} (unit : ‖b‖ = 1) :
    ∃ l ∈ Ioo (accessDepth h) (h/8), ∃ K : Set ℂ, IsPreconnected K ∧
      ray b l ∈ K ∧ (∃ z ∈ K, ‖z‖ = 1) ∧
      ∀ z ∈ K, ‖z‖ ≤ 1 ∧ dist z b = l ∧ ‖D.map z‖ ≤ 2*accessBound M h := by
  let B := accessBound M h
  have bp : 0 < B := accessBound_pos (D.pos.trans_le top)
  obtain ⟨l,hl,short⟩ := D.narrow_crosscut unit 0 bp hp zero_lt_one le_rfl
  change l ∈ Ioo (accessDepth h) (h/8) at hl
  have lp := (accessDepth_pos hp).trans hl.1
  have le : l ≤ 1 := by linarith only [hs,hl.2]
  obtain ⟨K,connected,start,hit,cl⟩ := cut_arc unit lp le
  have sn := ray_norm unit le
  have inside : ray b l ∈ ball (0:ℂ) 1 := by rw [mem_ball,dist_zero_right,sn];linarith
  have anchor : ‖D.map (ray b l)‖ ≤ B :=
    bounded_interior D top hp (by rw [sn];linarith only [hl.1])
  have cut := short _ (D.into inside)
    (by rw [D.left (ball_subset_closedBall inside),ray_dist unit lp])
    (by rw [dist_zero_right];linarith only [anchor,bp])
  let S := {z : ℂ | z ∈ ball (0:ℂ) 1 ∧ dist z b = l}
  have sub : S ⊆ ball (0:ℂ) 1 := fun _ hz => hz.1
  have cap : MapsTo D.map S (closedBall (0:ℂ) (2*B)) := by
    intro w hw
    have d := cut _ (D.into hw.1) (by rw [D.left (ball_subset_closedBall hw.1),hw.2])
    rw [mem_closedBall]
    refine (dist_triangle _ (D.map (ray b l)) _).trans ?_
    rw [dist_zero_right]
    linarith only [d,anchor]
  have cont := cap.closure_of_continuousOn (D.regular.2.mono (closure_mono sub))
  rw [isClosed_closedBall.closure_eq] at cont
  have closed : closure S ⊆ closedBall (0:ℂ) 1 := by
    rw [← closure_ball _ one_ne_zero];exact closure_mono sub
  have level : closure S ⊆ {z | dist z b = l} :=
    closure_minimal (fun _ hz => hz.2) (isClosed_eq (by fun_prop) continuous_const)
  refine ⟨l,hl,K,connected,start,hit,?_⟩
  intro z hz
  have d := mem_closedBall.mp (cont (cl hz))
  have s := mem_closedBall.mp (closed (cl hz))
  rw [dist_zero_right] at d s
  exact ⟨s,level (cl hz),d⟩

#print axioms short_access
end KiwiLean.R404.Triangular.PivotalAngle
