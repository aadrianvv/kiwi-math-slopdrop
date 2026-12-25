import KiwiLean.R033.PhysicalShiftedTail
import KiwiLean.R033.PhysicalShiftedNegativeContact
import KiwiLean.R033.EndsPrefixMass
import KiwiLean.R033.ExactPrefixDirection
import KiwiLean.R033.OriginDecision
/-! Genuine strict origin sign for the *finite non-Gaussian Kac polynomial*
under the two rare negative Gaussian windows. A zero constant is correctly tested
as failure on both sides. The exceptional probability tends uniformly to
zero with radius, for both orderings. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal Topology

theorem shifted_actual_origin_decision (F:FBM.{0} (1/2))(ν:Measure ℝ)[IsProbabilityMeasure ν]
    (H:MemLp (fun x:ℝ=>x) 2 ν)(H2:(∫x,x^2 ∂ν)=1)
    (W:Measure (DyadicWorld F))[IsProbabilityMeasure W]
    (raw:MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _:ℕ=>ν)))
    (blk:iIndepFun (fun (i:ℕ)(v:DyadicWorld F)=>v i) W)
    (no:∀i:ℕ,MeasurePreserving (fun w:DyadicWorld F=>(w i).1) W (F.μ.prod F.μ))
    (μ:ℝ){ε:ℝ}(ep:0<ε):
    ∃r:ℝ,0<r ∧ r<1 ∧ ∀q:ℝ,0≤q→q≤r→∀n:ℕ,2≤2*(n/4)→
    ∀S:Set ℝ,S.Nonempty→IsCompact S→(∀t∈S,2≤exp t ∧ exp t≤((2*(n/4):ℕ):ℝ)+2)→
    ∀k:Fin 2→ℝ→ℝ,(∀i,Continuous (k i))→(∀i,∀t∈S,0≤k i t)→∀v:Bool,
    let h:=2*(n/4)
    let E:=endsEvent (physicalSecondSign F h S (k 0))
                     (physicalSecondSign F h S (k 1))
    let V:=Measure.pi fun _:Fin 3=>W
    let bad:={z:Fin 3→DyadicWorld F|¬((∀x:ℝ,|x|≤q→0<(kac (n+1) (fun i=>μ+orderedDegree F n v z i)).eval x)↔
            0<μ+orderedDegree F n v z 0)}
    V.real (E∩bad)/V.real E<ε:=by
  obtain ⟨C,c0,U⟩:=negative_original_compact_truncation F ν H H2
  obtain ⟨δ,dp,D⟩:=shifted_negative_origin_price F ν W raw blk no μ (show 0<ε/2 by linarith)
  let r:=min (1/4:ℝ) (min (ε*δ/(16*C)) (δ/(4*(|μ| + 1))))
  have rp:0<r:=lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have r4:r≤1/4:=min_le_left _ _
  refine ⟨r,rp,by linarith,?_⟩
  intro q q0 qr n wh S ne sc band k ck hk v
  let h:=2*(n/4)
  let A:=physicalSecondSign F h S (k 0)
  let B:=physicalSecondSign F h S (k 1)
  let E:=endsEvent A B
  let V:=Measure.pi (fun _:Fin 3=>W)
  let u:=fun (z:Fin 3→DyadicWorld F)=>orderedDegree F n v z
  let R:=fun z=>compactRemainder (u z) 1 (n+1) q
  let G:={y:DyadicWorld F|μ+ordinaryPhysicalStream F y 0∈Ioc 0 δ}
  let g:=orderedReplica F v
  have ma:MeasurableSet A:=physical_second_sign_meas F h S sc ne (ck 0)
  have mb:MeasurableSet B:=physical_second_sign_meas F h S sc ne (ck 1)
  have me:MeasurableSet E:=by
    change MeasurableSet ((fun z:Fin 3→DyadicWorld F=>z 0) ⁻¹' A∩(fun z:Fin 3→DyadicWorld F=>z 1) ⁻¹' B)
    exact (ma.preimage (measurable_pi_apply (0:Fin 3))).inter (mb.preimage (measurable_pi_apply (1:Fin 3)))
  have Dg:=degreeAssembly_law n ν W raw
  have integ(i:ℕ)(hi:i<n+1):Integrable (fun z=>u z i) V:=by
    let j:Fin (n+1):=⟨if v then n-i else i,by split <;>omega⟩
    exact ((measurePreserving_eval (fun _:Fin (n+1)=>ν) j).comp Dg).hasLaw.integrable_comp (H.integrable (by norm_num))
  have q1:q<1:=by linarith
  have tr:=U W raw blk no n wh S ne sc band (k 0) (k 1) (ck 0) (ck 1) (hk 0) (hk 1) q q0 q1 1 (by omega) v
  have gr:V.real (E∩{z|δ/2≤R z})/V.real E<ε/2:=by
    have Q:=conditional_markov_real V me (f:=R) (fun z=>sum_nonneg (fun _ _=>mul_nonneg (abs_nonneg _) (pow_nonneg q0 _)))
       (compact_remainder_integrable V (fun i z=>u z i) q 1 (n+1) integ) (by linarith : 0<δ/2)
    apply (Q.trans (div_le_div_of_nonneg_right tr (by linarith : 0≤δ/2))).trans_lt
    rw [pow_one]
    apply (div_lt_iff₀ (by linarith : 0<δ/2)).2
    apply (div_lt_iff₀ (sub_pos.mpr q1)).2
    have h1:16*C*q≤ε*δ:=by have M:=(le_div_iff₀ (show 0<16*C by positivity)).mp
                                           (qr.trans ((min_le_right (1/4:ℝ) (min (ε*δ/(16*C)) (δ/(4*(|μ| + 1))))).trans (min_le_left _ _)))
                           linarith only [M]
    have h2:0≤ε*δ*(1/2-q):=mul_nonneg (mul_nonneg ep.le dp.le) (by linarith)
    nlinarith only [h1,h2,mul_pos ep dp]
  have gg:V.real (E∩g ⁻¹' G)/V.real E<ε/2:=by
    apply (ends_one_prefix W A B G v).trans_lt
    cases v with
    | false=>exact D h wh S ne sc band _ (ck 0) (hk 0)
    | true=>exact D h wh S ne sc band _ (ck 1) (hk 1)
  let bad:={z:Fin 3→DyadicWorld F|¬((∀x:ℝ,|x|≤q→0<(kac (n+1) (fun i=>μ+u z i)).eval x)↔0<μ+u z 0)}
  have sub:E∩bad⊆(E∩{z|δ/2≤R z})∪(E∩g ⁻¹' G):=by
    rintro z ⟨ez,bz⟩
    rcases origin_only_exception (fun i=>μ+u z i) n q0 dp bz with large|small
    · left;refine ⟨ez,?_⟩
      have L:=shifted_compact_remainder (u z) 1 (n+1) q0 q1 (μ:=μ)
      have qb:q≤δ/(4*(|μ| + 1)):=qr.trans ((min_le_right (1/4:ℝ) (min (ε*δ/(16*C)) (δ/(4*(|μ| + 1))))).trans (min_le_right _ _))
      have K: q*(4*(|μ| + 1))≤δ:=(le_div_iff₀ (by positivity)).mp qb
      have B:|μ| * q/(1-q)≤δ/2:=by
        apply (div_le_iff₀ (sub_pos.mpr q1)).2
        nlinarith only [K, q0, mul_nonneg dp.le (show 0≤1/4-q by linarith [qr.trans r4]), dp]
      rw [pow_one] at L
      change δ/2≤compactRemainder (u z) 1 (n+1) q
      linarith only [L,B,large]
    · right;refine ⟨ez,?_⟩
      have eq:=congrFun (orderedDegree_prefix (n:=n) (m:=1) z (by omega) v) (0:Fin 1)
      change μ+ordinaryPhysicalStream F (g z) 0∈Ioc 0 δ
      simp only [Fin.val_zero] at eq
      rw [←eq];exact small
  have cp:(V.real (E∩bad))/V.real E≤V.real (E∩{z|δ/2≤R z})/V.real E+V.real (E∩g ⁻¹' G)/V.real E:=by
    rw [←add_div]
    exact div_le_div_of_nonneg_right ((measureReal_mono sub).trans (measureReal_union_le _ _)) measureReal_nonneg
  exact cp.trans_lt ((add_lt_add gr gg).trans_le (by linarith))
#print axioms shifted_actual_origin_decision
end KiwiLean.R033
