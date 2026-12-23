import KiwiLean.S0002.EuclideanOrbit
import KiwiLean.S0002.FramePlane

/-! A true Euclidean orthonormal pair determines a physical unit normal.
Every displacement and every displacement velocity has exact co-moving
coordinates, including its out-of-plane component. -/
namespace KiwiLean.S0002.PhysicalFourier
noncomputable section
open Real StereographicFrame
open scoped InnerProductSpace

theorem inner_as_dot (x y : E) : ⟪x,y⟫_ℝ=StereographicFrame.dot (xyz x) (xyz y) := by
  simp [PiLp.inner_apply,Fin.sum_univ_succ,StereographicFrame.dot,xyz];ring

private theorem dot_sub (a b c : Vec) : dot (a-b) c=dot a c-dot b c := by simp [dot];ring
private theorem dot_smul (t : ℝ) (a b : Vec) : dot (t•a) b=t*dot a b := by simp [dot];ring

theorem all_coordinates (e g n w : Vec) (he : dot e e=1) (hg : dot g g=1) (hn : dot n n=1)
    (heg : dot e g=0) (hen : dot e n=0) (hgn : dot g n=0) :
    w=dot w e • e+dot w g • g+dot w n • n := by
  let h := w-dot w n • n
  have N : dot h n=0 := by simp [h,dot_sub,dot_smul,hn]
  have E0 : dot h e=dot w e := by simp [h,dot_sub,dot_smul,(dot_comm n e).trans hen]
  have G0 : dot h g=dot w g := by simp [h,dot_sub,dot_smul,(dot_comm n g).trans hgn]
  have P := plane_coordinates e g n h he hg hn heg hen hgn N
  rw [E0,G0] at P
  exact (sub_eq_iff_eq_add).mp P

structure Triple where
  e : E
  g : E
  n : E
  e_unit : ‖e‖=1
  g_unit : ‖g‖=1
  n_unit : ‖n‖=1
  eg : ⟪e,g⟫_ℝ=0
  en : ⟪e,n⟫_ℝ=0
  gn : ⟪g,n⟫_ℝ=0

private theorem unit_dot {x : E} (h : ‖x‖=1) : dot (xyz x) (xyz x)=1 := by
  rw [←inner_as_dot,real_inner_self_eq_norm_sq,h,one_pow]

def orientedTriple (e g : E) (he : ‖e‖=1) (hg : ‖g‖=1) (ho : ⟪e,g⟫_ℝ=0) : Triple := by
  let z := cross (xyz e) (xyz g)
  let n := xyz.symm z
  have eq : xyz n=z := xyz.apply_symm_apply _
  have E0 := unit_dot he
  have G0 := unit_dot hg
  have P : dot (xyz e) (xyz g)=0 := (inner_as_dot e g).symm.trans ho
  have N : dot z z=1 := by unfold z;rw [cross_sq,E0,G0,P];norm_num
  have n1 : ‖n‖=1 := by
    have H := inner_as_dot n n;rw [eq,N,real_inner_self_eq_norm_sq] at H
    nlinarith only [H,norm_nonneg n]
  exact ⟨e,g,n,he,hg,n1,ho,(inner_as_dot e n).trans (by rw [eq];exact cross_orth_left _ _),
    (inner_as_dot g n).trans (by rw [eq];exact cross_orth_right _ _)⟩

theorem Triple.decompose (T : Triple) (w : E) :
    w=⟪w,T.e⟫_ℝ•T.e+⟪w,T.g⟫_ℝ•T.g+⟪w,T.n⟫_ℝ•T.n := by
  apply xyz.injective
  simp only [map_add,map_smul,inner_as_dot]
  exact all_coordinates _ _ _ _ (unit_dot T.e_unit) (unit_dot T.g_unit) (unit_dot T.n_unit)
    ((inner_as_dot ..).symm.trans T.eg) ((inner_as_dot ..).symm.trans T.en) ((inner_as_dot ..).symm.trans T.gn)

theorem Triple.norm_sq (T : Triple) (w : E) :
    ‖w‖^2=⟪w,T.e⟫_ℝ^2+⟪w,T.g⟫_ℝ^2+⟪w,T.n⟫_ℝ^2 := by
  calc
    _ = ⟪w,w⟫_ℝ := real_inner_self_eq_norm_sq w |>.symm
    _ = ⟪w,⟪w,T.e⟫_ℝ•T.e+⟪w,T.g⟫_ℝ•T.g+⟪w,T.n⟫_ℝ•T.n⟫_ℝ :=
      congrArg (fun y ↦ ⟪w,y⟫_ℝ) (T.decompose w)
    _ = _ := by simp only [inner_add_right,real_inner_smul_right];ring

def Triple.rotated (T : Triple) (t : ℝ) : Triple := by
  refine ⟨orbitPoint T.e T.g t,orbitVelocity T.e T.g t,T.n,
    (orbit_unit _ _ T.e_unit T.g_unit T.eg t).1,(orbit_unit _ _ T.e_unit T.g_unit T.eg t).2,T.n_unit,?_,?_,?_⟩
  · have ge : ⟪T.g,T.e⟫_ℝ=0 := (real_inner_comm ..).trans T.eg
    simp [orbitPoint,orbitVelocity,inner_add_right,inner_add_left,real_inner_smul_left,real_inner_smul_right,
      T.e_unit,T.g_unit,T.eg,ge];ring
  · simp [orbitPoint,inner_add_left,real_inner_smul_left,T.en,T.gn]
  · simp [orbitVelocity,inner_add_left,real_inner_smul_left,T.en,T.gn]

theorem Triple.displacement_derivative (T : Triple) (u : ℝ→E) (v : E) (t : ℝ) (hu : HasDerivAt u v t) :
    let e := orbitPoint T.e T.g
    let g := orbitVelocity T.e T.g
    let a (s : ℝ) := ⟪u s-e s,e s⟫_ℝ
    let b (s : ℝ) := ⟪u s-e s,g s⟫_ℝ
    let c (s : ℝ) := ⟪u s-e s,T.n⟫_ℝ
    v-g t=(deriv a t-b t)•e t+(a t+deriv b t)•g t+deriv c t•T.n := by
  dsimp only
  have U := hu.sub (deriv_point T.e T.g t)
  have DA := (U.inner ℝ (deriv_point T.e T.g t)).deriv
  have DB := (U.inner ℝ (deriv_velocity T.e T.g t)).deriv
  have DC := (U.inner ℝ (hasDerivAt_const t T.n)).deriv
  simp only [inner_neg_right,inner_zero_right,zero_add] at DB DC
  have W := (T.rotated t).decompose (v-orbitVelocity T.e T.g t)
  change v-orbitVelocity T.e T.g t=⟪_,orbitPoint T.e T.g t⟫_ℝ•_+⟪_,orbitVelocity T.e T.g t⟫_ℝ•_+⟪_,T.n⟫_ℝ•T.n at W
  simp only [Pi.sub_apply] at DA DB DC
  rw [DA,DB,DC]
  simpa only [add_sub_cancel_left,add_neg_cancel_left,Triple.rotated] using W

#print axioms orientedTriple
#print axioms Triple.decompose
#print axioms Triple.displacement_derivative
end
end KiwiLean.S0002.PhysicalFourier
