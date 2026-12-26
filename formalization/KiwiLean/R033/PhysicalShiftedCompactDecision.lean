import KiwiLean.R033.PhysicalShiftedTail
import KiwiLean.R033.PhysicalShiftedNegativeContact
import KiwiLean.R033.EndsPrefixMass
import KiwiLean.R033.ExactPrefixDirection
/-! Actual shifted compact sign decision under the two negative-channel walls. On
every annulus inside the unit disk, the probability of *any disagreement*
between the literal degree-n test and its m-term original iid prefix tends
uniformly to zero whenever 2 floor(n/4) ≥ m. This allows discrete laws. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal Topology

theorem shifted_actual_compact_decision (F:FBM.{0} (1/2))(ν:Measure ℝ)[IsProbabilityMeasure ν]
    (H:MemLp (fun x:ℝ=>x) 2 ν)(H0:(∫x,x ∂ν)=0)(H2:(∫x,x^2 ∂ν)=1)
    (W:Measure (DyadicWorld F))[IsProbabilityMeasure W]
    (raw:MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _:ℕ=>ν)))
    (blk:iIndepFun (fun (i:ℕ)(v:DyadicWorld F)=>v i) W)
    (no:∀i:ℕ,MeasurePreserving (fun w:DyadicWorld F=>(w i).1) W (F.μ.prod F.μ))
    (μ:ℝ)(I:Set ℝ)(ci:IsCompact I){d r:ℝ}(d0:0<d)(dr:d≤r)(r1:r<1)
    (rad:∀x∈I,d≤|x| ∧ |x|≤r){ε:ℝ}(ep:0<ε):
    ∀ᶠ m:ℕ in atTop,∀n:ℕ,2≤2*(n/4)→m≤2*(n/4)→
    ∀S:Set ℝ,S.Nonempty→IsCompact S→(∀t∈S,2≤exp t ∧ exp t≤((2*(n/4):ℕ):ℝ)+2)→
    ∀k:Fin 2→ℝ→ℝ,(∀i,Continuous (k i))→(∀i,∀t∈S,0≤k i t)→∀v:Bool,
    let h:=2*(n/4)
    let A:=physicalSecondSign F h S (k 0)
    let B:=physicalSecondSign F h S (k 1)
    let E:=endsEvent A B
    let V:=Measure.pi fun _:Fin 3=>W
    let bad:={z:Fin 3→DyadicWorld F|¬((∀x∈I,0<(kac (n+1) (fun i=>μ+orderedDegree F n v z i)).eval x)↔
            ∀x∈I,0<(kac m (fun i=>μ+orderedDegree F n v z i)).eval x)}
    V.real (E∩bad)/V.real E<ε:=by
  obtain ⟨s,rs,s1⟩:=exists_between r1
  have r0:=d0.le.trans dr
  have s0:=r0.trans_lt rs
  obtain ⟨C,c0,U⟩:=negative_original_compact_truncation F ν H H2
  have rate:Tendsto (fun m:ℕ=>(2*C/(1-r))*(r/s)^m) atTop (𝓝 0):=by
    simpa only [mul_zero] using (tendsto_const_nhds (x:=2*C/(1-r))).mul
       (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg r0 s0.le) ((div_lt_one s0).2 rs))
  have p:=shifted_negative_contact F ν H0 H2 W raw blk no μ I ci d0 dr r1 rad s0.le s1 (ε/2) (by linarith)
  have driftRate:Tendsto (fun m:ℕ=>(|μ|/(1-r))*(r/s)^m) atTop (𝓝 0):=by
    simpa only [mul_zero] using (tendsto_const_nhds (x:=|μ|/(1-r))).mul
       (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg r0 s0.le) ((div_lt_one s0).2 rs))
  filter_upwards [p,rate.eventually_lt_const (show 0<ε/2 by linarith),
    driftRate.eventually_lt_const (show (0:ℝ)<1/2 by norm_num)] with m close tail drift
  intro n wh mh S ne sc band k ck hk v
  let h:=2*(n/4)
  let A:=physicalSecondSign F h S (k 0)
  let B:=physicalSecondSign F h S (k 1)
  let E:=endsEvent A B
  let V:=Measure.pi fun _:Fin 3=>W
  let u:=fun (z:Fin 3→DyadicWorld F)=>orderedDegree F n v z
  let R:=fun z=>compactRemainder (u z) m (n+1) r
  let G:=(fun (y:DyadicWorld F)(j:Fin m)=>μ+ordinaryPhysicalStream F y j.val) ⁻¹' kacNear m I (s^m)
  let g:=orderedReplica F v
  let δ:=s^m
  have dp:0<δ:=pow_pos s0 _
  have md:m≤n+1:=by omega
  have ma:MeasurableSet A:=physical_second_sign_meas F h S sc ne (ck 0)
  have mb:MeasurableSet B:=physical_second_sign_meas F h S sc ne (ck 1)
  have me:MeasurableSet E:=by
    change MeasurableSet ((fun z:Fin 3→DyadicWorld F=>z 0) ⁻¹' A∩(fun z:Fin 3→DyadicWorld F=>z 1) ⁻¹' B)
    exact (ma.preimage (measurable_pi_apply (0:Fin 3))).inter (mb.preimage (measurable_pi_apply (1:Fin 3)))
  have Dg:=degreeAssembly_law n ν W raw
  have integ(i:ℕ)(hi:i<n+1):Integrable (fun z=>u z i) V:=by
    let j:Fin (n+1):=⟨if v then n-i else i,by split <;>omega⟩
    exact ((measurePreserving_eval (fun _:Fin (n+1)=>ν) j).comp Dg).hasLaw.integrable_comp (H.integrable (by norm_num))
  have tr:=U W raw blk no n wh S ne sc band (k 0) (k 1) (ck 0) (ck 1) (hk 0) (hk 1) r r0 r1 m md v
  have gR:V.real (E∩{z|δ/2≤R z})/V.real E≤(2*C/(1-r))*(r/s)^m:=by
    have Q:=conditional_markov_real V me (f:=R) (fun z=>sum_nonneg (fun _ _=>mul_nonneg (abs_nonneg _) (pow_nonneg r0 _)))
       (compact_remainder_integrable V (fun i z=>u z i) r m (n+1) integ) (by linarith : 0<δ/2)
    apply Q.trans ((div_le_div_of_nonneg_right tr (by linarith : 0≤δ/2)).trans_eq ?_)
    dsimp only [δ];rw [div_pow];ring
  have gG:V.real (E∩g ⁻¹' G)/V.real E<ε/2:=by
    have Q:=ends_one_prefix W A B G v
    apply Q.trans_lt
    cases v with
    | false=>exact close h wh mh S ne sc band _ (ck 0) (hk 0)
    | true=>exact close h wh mh S ne sc band _ (ck 1) (hk 1)
  let bad:={z:Fin 3→DyadicWorld F|¬((∀x∈I,0<(kac (n+1) (fun i=>μ+u z i)).eval x)↔∀x∈I,0<(kac m (fun i=>μ+u z i)).eval x)}
  have sub:E∩bad⊆(E∩{z|δ/2≤R z})∪(E∩g ⁻¹' G):=by
    rintro z ⟨ez,bz⟩
    rcases changed_compact_sign md (fun i=>μ+u z i) I dp (fun x hx=>(rad x hx).2) bz with b|b
    · left;refine ⟨ez,?_⟩
      have L:=shifted_compact_remainder (u z) m (n+1) r0 r1 (μ:=μ)
      have neg:|μ| * r^m/(1-r)≤δ/2:=by
        have D:=mul_le_mul_of_nonneg_right drift.le (pow_nonneg s0.le m)
        have Q:s^m ≠ 0:=pow_ne_zero _ (ne_of_gt s0)
        have eq:(|μ|/(1-r))*(r/s)^m*s^m=|μ| * r^m/(1-r):=by
          rw [div_pow]
          field_simp [Q,ne_of_gt (sub_pos.mpr r1)]
        rw [eq] at D
        dsimp only [δ];linarith only [D]
      change δ/2≤compactRemainder (u z) m (n+1) r
      linarith only [b,L,neg]
    · right;refine ⟨ez,?_⟩
      change (fun j:Fin m=>μ+ordinaryPhysicalStream F (g z) j.val)∈kacNear m I δ
      have eq:=congrArg (fun a:Fin m→ℝ=>fun j=>μ+a j) (orderedDegree_prefix z mh v)
      rw [←eq];exact b
  have cp:(V.real (E∩bad))/V.real E≤V.real (E∩{z|δ/2≤R z})/V.real E+V.real (E∩g ⁻¹' G)/V.real E:=by
    rw [←add_div]
    exact div_le_div_of_nonneg_right ((measureReal_mono sub).trans (measureReal_union_le _ _)) measureReal_nonneg
  exact cp.trans_lt (lt_of_lt_of_le (add_lt_add (gR.trans_lt tail) gG) (by linarith))
#print axioms shifted_actual_compact_decision
end KiwiLean.R033
