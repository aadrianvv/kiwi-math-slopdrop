import KiwiLean.R404.Dec23RealSignedStatesFromIntegerDisk
/-! Pairing two arbitrary moving true Bernoulli thresholds, on the same
uniform labels, at arbitrary real Euclidean mesh sizes. Their scaled
biases may converge to ANY two signed times. Neither threshold is
required to follow the exact affine Stauffer path or be critical. -/
noncomputable section
namespace KiwiLean.R404.Triangular.DiskThreshold
open Set Filter Real MeasureTheory Metric GPSMarks GPSPlane KiwiLean.R398.Arm
open scoped ENNReal Topology
variable {a:ℕ→ℝ}{T:Type*}[PseudoMetricSpace T][MeasurableSpace T][OpensMeasurableSpace T]
theorem moving_disk_time {d t:ℝ}(sharp:Tendsto (fun n:ℕ=>a n*(n:ℝ)^(5/4:ℝ)) atTop (𝓝 d))
    (R:ℕ→ℝ) (rp:∀i,0<R i) (big:Tendsto R atTop atTop) (p:ℕ→Bias)
    (time:Tendsto (fun i=>((p i:ℝ)-1/2)*(R i)^(3/4:ℝ)) atTop (𝓝 t)):
    Tendsto (fun i=>linearTime a (p i) (integerRadius (R i))) atTop (𝓝 (t*d)):=by
  have one:Tendsto (fun i=>((integerRadius (R i):ℝ)/R i)^(3/4:ℝ)) atTop (𝓝 1):=by
    simpa only [Function.comp_apply,Real.one_rpow] using (integerRadius_ratio.comp big).rpow_const (p:=(3/4:ℝ)) (Or.inl one_ne_zero)
  have both:=time.mul ((sharp.comp (integerRadius_diverges.comp big)).mul one)
  rw [mul_one] at both
  apply both.congr
  intro i
  let n:ℝ:=integerRadius (R i)
  have np:0<n:=integerRadius_pos _
  have power:n^(5/4:ℝ)*n^(3/4:ℝ)=n^2:=by rw [←Real.rpow_add np];norm_num
  change (((p i:ℝ)-1/2)*(R i)^(3/4:ℝ))*(a (integerRadius (R i))*n^(5/4:ℝ)*(n/R i)^(3/4:ℝ))=
    ((p i:ℝ)-1/2)*n^2*a (integerRadius (R i))
  rw [Real.div_rpow np.le (rp i).le,←power]
  have nz: (R i)^(3/4:ℝ)≠0:=(Real.rpow_pos_of_pos (rp i) _).ne'
  field_simp [nz]

theorem real_moving_pair (J:IntegerPathPrior a T){d s t:ℝ}(dp:0<d)
    (sharp:Tendsto (fun n:ℕ=>a n*(n:ℝ)^(5/4:ℝ)) atTop (𝓝 d))
    (R:ℕ→ℝ) (rp:∀i,0<R i) (big:Tendsto R atTop atTop) (p q:ℕ→Bias)
    (first:Tendsto (fun i=>((p i:ℝ)-1/2)*(R i)^(3/4:ℝ)) atTop (𝓝 s))
    (last:Tendsto (fun i=>((q i:ℝ)-1/2)*(R i)^(3/4:ℝ)) atTop (𝓝 t)):
    Tendsto (fun i=>pairOfStates (R i) (rp i) (p i) (q i)) atTop
      (𝓝 (J.limit.map (fun x=>(J.eval x (s*d),J.eval x (t*d))))):=by
  have pos:=positive_of_sharp dp sharp
  have H:=(J.asCofinal pos).ordinary_joint_times R rp big
    (moving_disk_time sharp R rp big p first) (moving_disk_time sharp R rp big q last)
  let cs:=fun i:ℕ=>(⟨(integerRadius (R i):ℝ)/R i,div_pos (integerRadius_pos _) (rp i)⟩:Factor)
  have sc:Tendsto cs atTop (𝓝 ⟨1,zero_lt_one⟩):=tendsto_subtype_rng.mpr (integerRadius_ratio.comp big)
  apply rounding_two_observations R rp cs sc (fun i=>markPair (p i) (q i))
  apply H.congr'
  filter_upwards [(integerRadius_diverges.comp big).eventually pos] with i hi
  refine (mesh_pair_read J (R i) (p i) (q i) hi.ne').trans ?_
  have sz:(cs i).val*R i=integerRadius (R i):=div_mul_cancel₀ _ (rp i).ne'
  let law:=markPair (p i) (q i)
  have same {u v:ℝ}(eq:u=v) (hu:0<u) (hv:0<v):law.map (encodeTwo u hu)=law.map (encodeTwo v hv):=by cases eq;rfl
  exact same sz.symm _ _

theorem critical_moving_state_at_disk_mask {U:ℝ→Set Site}{C d t:ℝ}
    (J:IntegerPathPrior (fun n=>Clock.weight (U n)) T) (ds:Clock.DiskInput U C d)
    (R:ℕ→ℝ) (rp:∀i,0<R i) (big:Tendsto R atTop atTop) (q:ℕ→Bias)
    (last:Tendsto (fun i=>((q i:ℝ)-1/2)*(R i)^(3/4:ℝ)) atTop (𝓝 t)):
    Tendsto (fun i=>pairOfStates (R i) (rp i) critical (q i)) atTop (𝓝 (J.jointLaw (t*d))):=by
  have zero:Tendsto (fun i:ℕ=>((critical:ℝ)-1/2)*(R i)^(3/4:ℝ)) atTop (𝓝 0):=by simp [critical]
  simpa only [zero_mul,IntegerPathPrior.jointLaw] using real_moving_pair J ds.positive
    (ds.asymptotic.comp tendsto_natCast_atTop_atTop) R rp big (fun _=>critical) q zero last
#print axioms moving_disk_time
#print axioms real_moving_pair
#print axioms critical_moving_state_at_disk_mask
end KiwiLean.R404.Triangular.DiskThreshold