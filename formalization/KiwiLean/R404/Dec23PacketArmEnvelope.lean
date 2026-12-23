import KiwiLean.R404.Dec23CCKCalibration
import KiwiLean.R404.TriangularArmTranslation
/-! Correct microscopic-to-site comparison, at the probability level.
A bounded *packet* of possible starting hexagons is not identified with a
single hexagon. The upper bound is paid exactly once per possible start. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal Topology Classical BigOperators

def packetLink (A:Finset Site) (O:Set Site):Set Config:=
  {ω|∃x∈A,∃y∈O,Walk (openSites ω) x y}

theorem packetLink_disk_upper (A:Finset Site) (O:Set Site) (b d:ℝ)
    (inner:∀ x∈A,euclideanRadius x≤d) (outer:∀y∈O,b≤euclideanRadius y):
    (siteLaw critical).real (packetLink A O) ≤ (A.card:ℝ)*diskProb (b-d):=by
  let T:=fun x:Site=>shiftConfig x ⁻¹' {ω:Config|EuclideanArm (b-d) ω}
  have sub:packetLink A O⊆⋃x∈A,T x:=by
    rintro ω ⟨x,hx,y,hy,w⟩
    refine mem_iUnion₂.mpr ⟨x,hx,-x+y,mem_originCluster_iff_walk.mpr ?_,?_⟩
    · have h:=w.add_left (-x) (V:=openSites (shiftConfig x ω)) (fun s hs=>by
        change ω (x+(-x+s))=true
        simpa only [←add_assoc,add_neg_cancel,zero_add] using (show ω s=true from hs))
      simpa only [neg_add_cancel] using h
    · have e:euclideanRadius y≤euclideanRadius x+euclideanRadius (-x+y):=by
        have S:=norm_add_le (equilateral x) (equilateral (-x+y))
        rw [←equilateral_add,←add_assoc,add_neg_cancel,zero_add] at S
        exact S
      linarith only [e,inner x hx,outer y hy]
  calc _ ≤ (siteLaw critical).real (⋃x∈A,T x):=measureReal_mono sub (measure_ne_top _ _)
       _ ≤ ∑x∈A,(siteLaw critical).real (T x):=measureReal_biUnion_finset_le A T
       _ = _:=by
         have eq (x:Site):(siteLaw critical).real (T x)=diskProb (b-d):=
           (measurePreserving_shiftConfig critical x).measureReal_preimage (measurableSet_euclideanArm _).nullMeasurableSet
         simp only [eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

/-- Works equally with boundary conventions that cost a bounded number
of cells. Only the displayed path inclusions must be identified with the
chosen square-annulus convention; no amplitude or ratio for it is assumed. -/
theorem critical_packet_normalization_envelope {c:ℝ} (hc:0<c)
    (disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    {R:ℕ→ℝ} (large:Tendsto R atTop atTop) (A:Finset Site) {d:ℝ} (inside:∀x∈A,euclideanRadius x≤d)
    (E:ℕ→Set Config) {a b:ℝ} (ap:0<a) (bp:0<b)
    (lo:∀ᶠ n in atTop,{ω|EuclideanArm (a*R n) ω}⊆E n)
    (hi:∀ᶠ n in atTop,E n⊆packetLink A {y|b*R n≤euclideanRadius y}):
    ∃ k K:ℝ,0<k ∧ 0<K ∧ ∀ᶠ n in atTop,
      k≤(R n)^armExponent*(siteLaw critical).real (E n) ∧
      (R n)^armExponent*(siteLaw critical).real (E n)≤K:=by
  let v:=b/2
  have vp:0<v:=half_pos bp
  have scale (u:ℝ) (up:0<u):Tendsto (fun n=>(R n)^armExponent*diskProb (u*R n)) atTop (𝓝 (u^(-armExponent)*c)):=by
    have H:=(disk.comp (large.const_mul_atTop up)).const_mul (u^(-armExponent))
    apply H.congr'
    filter_upwards [large.eventually_gt_atTop (0:ℝ)] with n rp
    change u^(-armExponent)*((u*R n)^armExponent*diskProb (u*R n))=_
    rw [Real.mul_rpow up.le rp.le,Real.rpow_neg up.le]
    field_simp [(Real.rpow_pos_of_pos up armExponent).ne']
  let k:=a^(-armExponent)*c/2
  let H:=v^(-armExponent)*c+1
  let K:=1+(A.card:ℝ)*H
  have kp:0<k:=half_pos (mul_pos (Real.rpow_pos_of_pos ap _) hc)
  have Hp:0<H:=add_pos (mul_pos (Real.rpow_pos_of_pos vp _) hc) zero_lt_one
  have Kp:0<K:=add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (Nat.cast_nonneg _) Hp.le)
  refine ⟨k,K,kp,Kp,?_⟩
  have lo':k<a^(-armExponent)*c:=half_lt_self (mul_pos (Real.rpow_pos_of_pos ap _) hc)
  have hi':v^(-armExponent)*c<H:=lt_add_one _
  filter_upwards [lo,hi,large.eventually_gt_atTop (0:ℝ),(large.const_mul_atTop vp).eventually_ge_atTop d,
    (scale a ap).eventually (eventually_gt_nhds lo'),(scale v vp).eventually (eventually_lt_nhds hi')] with n L U rp big l h
  have P0:=Real.rpow_nonneg rp.le armExponent
  refine ⟨l.le.trans (mul_le_mul_of_nonneg_left (measureReal_mono L (measure_ne_top _ _)) P0),?_⟩
  have use:v*R n≤b*R n-d:=by dsimp only [v] at big ⊢;linarith
  have sub:{ω|EuclideanArm (b*R n-d) ω}⊆{ω|EuclideanArm (v*R n) ω}:=by
    rintro ω ⟨y,hy,Y⟩;exact ⟨y,hy,use.trans Y⟩
  have packet:=(measureReal_mono U (measure_ne_top _ _)).trans (packetLink_disk_upper A _ (b*R n) d inside (fun _ m=>m))
  calc _ ≤ (R n)^armExponent*((A.card:ℝ)*diskProb (v*R n)):=mul_le_mul_of_nonneg_left
          (packet.trans (mul_le_mul_of_nonneg_left (measureReal_mono sub (measure_ne_top _ _)) (Nat.cast_nonneg _))) P0
       _ = (A.card:ℝ)*((R n)^armExponent*diskProb (v*R n)):=by ring
       _ ≤ _:=by dsimp only [K];linarith only [mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg A.card)]

#print axioms packetLink_disk_upper
#print axioms critical_packet_normalization_envelope
end KiwiLean.R404.Triangular.RecordCross
end
