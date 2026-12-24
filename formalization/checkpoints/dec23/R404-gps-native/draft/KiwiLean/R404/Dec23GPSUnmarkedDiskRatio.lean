import KiwiLean.R404.Dec23GPSMarkedDyadic
import KiwiLean.R404.Dec23GPSContinuousScales
import KiwiLean.R404.Dec23PhysicalArmWindows

/-! The static prior in the GPS marked four-arm recurrence can be taken
to be the *ordinary unmarked DGLZ P4* with fixed inner scale (1.6) and
the usual lower gluing / quasi-multiplicativity. No prior convergence
or comparability for perturbed colors, and no new amplitude for a
specific rhombus or wildcard completion, is requested. -/
noncomputable section
open Real Set Function Finset Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Classical
namespace KiwiLean.R404.Triangular.GPSLocal
open GPSMarks PolyClip GPSScale

abbrev diskFour (D : ℝ→Set Site) (u v : ℝ) := PhysicalArm.weight D half 4 u v

/-- Only one fixed inner radius and cofinal scale ranges from the papers.
The three probability factors in the gluing estimate are the same P4
definition on ordinary critical configurations. -/
structure UnmarkedDiskPrior (D : ℝ→Set Site) (N : ℕ) (l h G : ℝ) : Prop where
  start : 1≤N
  lower_pos : 0<l
  upper_nn : 0≤h
  glue_nn : 0≤G
  calibrated : ∀u:ℝ,(N:ℝ)≤u→l≤diskFour D 1 u*u^(5/4:ℝ) ∧ diskFour D 1 u*u^(5/4:ℝ)≤h
  glued : ∀u v:ℝ,(N:ℝ)≤u → 2*u≤v → diskFour D 1 u*diskFour D u v≤G*diskFour D 1 v

theorem disk_four_ratio {D : ℝ→Set Site} {N : ℕ} {l h G : ℝ} (P : UnmarkedDiskPrior D N l h G)
    {u v : ℝ} (large : (N:ℝ)≤u) (wide : 2*u≤v) :
    diskFour D u v≤(G*h/l)*(u/v)^(5/4:ℝ) := by
  have up : 0<u := (show (0:ℝ)<N by exact_mod_cast P.start).trans_le large
  have vp : 0<v := by linarith
  have lo:=(P.calibrated u large).1
  have hi:=(P.calibrated v (large.trans (by linarith))).2
  have join:=P.glued u v large wide
  have a:=mul_le_mul_of_nonneg_right lo (mul_nonneg (show 0≤diskFour D u v from measureReal_nonneg)
    (Real.rpow_nonneg vp.le (5/4:ℝ)))
  have b:=mul_le_mul_of_nonneg_right join (mul_nonneg
    (Real.rpow_nonneg up.le (5/4:ℝ)) (Real.rpow_nonneg vp.le (5/4:ℝ)))
  have c:=mul_le_mul_of_nonneg_left hi (mul_nonneg P.glue_nn (Real.rpow_nonneg up.le (5/4:ℝ)))
  rw [Real.div_rpow up.le vp.le]
  have hpos : 0<v^(5/4:ℝ):=Real.rpow_pos_of_pos vp _
  field_simp [P.lower_pos,hpos]
  nlinarith only [a,b,c]

theorem unmarked_static_power {D : ℝ→Set Site} {B : ℝ} {N : ℕ} {l h G : ℝ}
    (disks : PhysicalArm.DiskMasks D B) (P : UnmarkedDiskPrior D N l h G) :
    ∃C:ℝ,0≤C ∧ ∀s t:ℕ,1≤s → s<t →
      (siteLaw half).real (staticEvent s t)≤C*((s:ℝ)/(t:ℝ))^(5/4:ℝ) := by
  let k:=padding B
  let L:=4*(N:ℝ)*k
  have k8 : 8≤k:=padding_ge_eight disks.error_nonneg
  have kp : 0<k := by linarith only [k8]
  have N1 : 1≤(N:ℝ) := by exact_mod_cast P.start
  have L1 : 1≤L := by dsimp [L];nlinarith only [mul_le_mul N1 k8 (by norm_num) (by linarith only [N1])]
  let M:=G*h/l
  refine ⟨max 1 M*(2*L^2)^(5/4:ℝ),by positivity,?_⟩
  intro s t s1 st
  have sz : (1:ℝ)≤s := by exact_mod_cast s1
  have sp : 0<(s:ℝ) := zero_lt_one.trans_le sz
  have tp : 0<(t:ℝ) := by exact_mod_cast (show 0<t by omega)
  apply six_cost L1 (by norm_num) sp tp measureReal_le_one
  intro large
  let S:=2*N*s
  have sub : s+1≤S := by dsimp [S];nlinarith only [Nat.mul_le_mul_right s P.start,s1]
  have Sval : (S:ℝ)=2*N*s := by dsimp [S];push_cast;rfl
  have inside : (N:ℝ)≤k*(S:ℝ) := by rw [Sval];nlinarith only [mul_le_mul k8 sz (by norm_num) kp.le,N1,
    mul_le_mul_of_nonneg_right (show 1≤k*(s:ℝ) by nlinarith only [mul_le_mul k8 sz (by norm_num) kp.le]) (by positivity : 0≤(N:ℝ))]
  have J : ((t-1:ℕ):ℝ)=(t:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1≤t),Nat.cast_one]
  have scale : 2*k^2*(S:ℝ)≤((t-1:ℕ):ℝ) := by
    rw [J,Sval];dsimp [L] at large
    have HN:=mul_nonneg (sub_nonneg.mpr N1) (show 0≤(N:ℝ)*k^2*s by positivity)
    have HS:=mul_le_mul (show 1≤(N:ℝ)*k^2 by nlinarith only [mul_le_mul N1 (show 1≤k^2 by nlinarith only [k8,sq_nonneg (k-1)]) (by norm_num) (by linarith only [N1])]) sz (by norm_num) (by positivity)
    nlinarith only [large,HN,HS]
  have sep : 2*(k*(S:ℝ))≤((t-1:ℕ):ℝ)/k := (le_div_iff₀ kp).mpr (by nlinarith only [scale])
  have incl : staticEvent s t⊆PhysicalArm.event D 4 (k*(S:ℝ)) (((t-1:ℕ):ℝ)/k) :=
    fun w ⟨σ,hit⟩=>Nolin.relaxed_to_disk disks σ sub scale hit
  apply (measureReal_mono (μ:=siteLaw half) incl).trans ((disk_four_ratio P inside sep).trans ?_)
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (mul_nonneg P.glue_nn P.upper_nn) P.lower_pos.le)
  apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
  have Lp : 0<L := zero_lt_one.trans_le L1
  have h2 : (2:ℝ)≤t := by exact_mod_cast (show 2≤t by omega)
  have rr : 2*k≤L := by dsimp [L];nlinarith only [mul_le_mul_of_nonneg_right N1 kp.le]
  apply div_le_div₀ (by positivity) _ (div_pos tp Lp) _
  · rw [Sval];dsimp [L];nlinarith only [mul_nonneg (show 0≤(N:ℝ)*k by positivity) sp.le]
  · rw [J,div_le_div_iff₀ Lp kp]
    nlinarith only [mul_le_mul_of_nonneg_right rr (show 0≤(t:ℝ)-1 by linarith),mul_le_mul_of_nonneg_right h2 kp.le]

#print axioms disk_four_ratio
#print axioms unmarked_static_power
end KiwiLean.R404.Triangular.GPSLocal
