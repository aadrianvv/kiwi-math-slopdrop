import KiwiLean.R404.Dec23FisherWindowModel
import KiwiLean.R404.Dec23OrdinaryStripGeometry
import KiwiLean.R404.Dec23FisherShellModel

/-! The integer strip mesh from the all-parameter compact-aperture estimate
simultaneously supplies every physical Fisher trial up to the actual bound 4s≤R. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical ENNReal Topology
namespace KiwiLean.R404.Triangular
open Pivotal RectPivotal KiwiLean.R398.Arm

theorem JointFisherGeometry.fisher {a q k U Λ:ℝ} (G:JointFisherGeometry Λ 1 a q k U)
    {p:ℝ→Icc (0:ℝ) 1} (near:∀ᶠ R:ℝ in atTop, |(p R:ℝ)-(critical:ℝ)|≤Λ*R^(-(3/4:ℝ))) : FisherGeometry p:=by
  let J:=max 100 ⌈4/a⌉₊
  let A:=q^(2*J+1)
  have ap:=G.mesh
  have A0:0<A:=pow_pos G.strip_pos _
  have A1:A≤1:=pow_le_one₀ G.strip_pos.le G.strip_le_one
  have Ja:4≤(J:ℝ)*a:=(div_le_iff₀ ap).mp ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 100 ⌈4/a⌉₊)))
  have decay:Tendsto (fun R:ℝ=>Λ*R^(-(3/4:ℝ))) atTop (𝓝 0):=by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/4)).const_mul Λ
  have tall:∀ᶠ R:ℝ in atTop,2≤a*R:=((tendsto_const_mul_atTop_of_pos ap).mpr tendsto_id).eventually (eventually_ge_atTop _)
  refine ⟨U,k,A^4,A,A^4,A^4,A,1/4,G.upper_pos.le,G.lower_pos,by positivity,A0,A1,by positivity,by positivity,A0,by norm_num,?_⟩
  filter_upwards [near,G.laws,decay.eventually (eventually_lt_nhds (show (0:ℝ)<1/4 by norm_num)),tall,eventually_gt_atTop (0:ℝ)] with R nr H tiny height Rp
  obtain ⟨red,black,arms⟩:=H (p R) nr
  have bound:=abs_le.mp (nr.trans tiny.le)
  have ce:(critical:ℝ)=1/2:=rfl
  refine ⟨by linarith only [bound.1,ce],by linarith only [bound.2,ce],?_⟩
  intro s sp room
  let m:=⌊a*R⌋₊
  have m1:1≤m:=Nat.le_floor (by norm_num;linarith only [height])
  have m2:a*R/2≤(m:ℝ):=by linarith only [Nat.lt_floor_add_one (a*R),height]
  have size:6*s≤J*m:=by
    have big:=mul_le_mul_of_nonneg_right Ja Rp.le
    have h:=mul_le_mul_of_nonneg_left m2 (Nat.cast_nonneg J)
    push_cast at room
    exact_mod_cast (show 6*(s:ℝ)≤(J:ℝ)*(m:ℝ) by nlinarith only [room,big,h,Rp])
  have allL (L:ℕ) (lp:0<L) (ls:L≤4*s):k*(L:ℝ)^(-armExponent) ≤ (siteLaw (p R)).real {ω | (L:ℝ≥0∞)≤clusterRadius ω} ∧
      (siteLaw (p R)).real {ω | (L:ℝ≥0∞)≤clusterRadius ω}≤U*(L:ℝ)^(-armExponent):=by
    rw [←origin_fullPlaneArm_eq_radius lp]
    apply arms 0 L lp
    rw [one_mul]
    exact (by exact_mod_cast ls : (L:ℝ)≤((4*s:ℕ):ℝ)).trans room
  exact fisher_from_true_strips (fun L lp ls=>(allL L lp ls).2) (fun L lp ls=>(allL L lp ls).1) red black sp m1
    (le_max_left _ _) (by decide) size


#print axioms JointFisherGeometry.fisher
end KiwiLean.R404.Triangular
