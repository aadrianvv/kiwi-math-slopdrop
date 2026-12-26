import KiwiLean.R033.OriginalCompactTail
import KiwiLean.R033.PhysicalDriftSecondSign
/-! True original coefficient and shifted compact-tail prices while
retaining only the two actual negative-argument Gaussian reference walls. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal Topology

theorem negative_point_coefficient_posterior (F:FBM.{0} (1/2)):
    ∃C:ℝ,0<C ∧ ∀(W:Measure (DyadicWorld F))[IsProbabilityMeasure W],
    ∀(ν:Measure ℝ)[IsProbabilityMeasure ν],MemLp (fun x:ℝ=>x) 2 ν→(∫x,x^2 ∂ν)=1→
    MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _:ℕ=>ν))→
    iIndepFun (fun (i:ℕ)(v:DyadicWorld F)=>v i) W→
    (∀i:ℕ,MeasurePreserving (fun w:DyadicWorld F=>(w i).1) W (F.μ.prod F.μ))→
    ∀h:ℕ,2≤h→∀j:ℕ,j<h→∀S:Set ℝ,S.Nonempty→IsCompact S→
    (∀t∈S,2≤exp t ∧ exp t≤(h:ℝ)+2)→
    ∀b:ℝ→ℝ,Continuous b→(∀t∈S,0≤b t)→
    let A:=physicalSecondSign F h S b
    (∫z in A,|ordinaryPhysicalStream F z j| ∂W)/W.real A≤C:=by
  obtain ⟨C,c0,T⟩:=point_coefficient_posterior F
  refine ⟨C,c0,?_⟩
  intro W wp ν vp H H2 raw blk no h wh j jh S ne sc band b cb hb
  let f:=fun z:DyadicWorld F=>|ordinaryPhysicalStream F z j|
  have law:MeasurePreserving (fun z=>ordinaryPhysicalStream F z j) W ν:=
    (measurePreserving_eval_infinitePi (fun _:ℕ=>ν) j).comp raw
  have I:Integrable f W:=law.hasLaw.integrable_comp (H.integrable (by norm_num)).abs
  have p(n:ℕ):((∫z in physicalSignedEvent F h S (fun _=>n) b,f z ∂W)/W.real (physicalSignedEvent F h S (fun _=>n) b))^2≤C^2:=by
    apply pow_le_pow_left₀ (div_nonneg (integral_nonneg (fun _=>abs_nonneg _)) measureReal_nonneg) _ 2
    exact T W ν H H2 raw blk no h wh j jh S ne band (fun _=>n) b continuous_const cb (fun _ _=>Nat.cast_nonneg n) hb
  have B:=physical_second_square F W h S sc ne cb f I (sq_nonneg C) p
  exact (Real.le_sqrt_of_sq_le B).trans_eq (Real.sqrt_sq c0.le)

theorem negative_original_compact_truncation (F:FBM.{0} (1/2))(ν:Measure ℝ)[IsProbabilityMeasure ν]
    (H:MemLp (fun x:ℝ=>x) 2 ν)(H2:(∫x,x^2 ∂ν)=1):
    ∃C:ℝ,0<C ∧ ∀(W:Measure (DyadicWorld F))[IsProbabilityMeasure W],
    MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _:ℕ=>ν))→
    iIndepFun (fun (i:ℕ)(v:DyadicWorld F)=>v i) W→
    (∀i:ℕ,MeasurePreserving (fun w:DyadicWorld F=>(w i).1) W (F.μ.prod F.μ))→
    ∀n:ℕ,2≤2*(n/4)→∀S:Set ℝ,S.Nonempty→IsCompact S→
    (∀t∈S,2≤exp t ∧ exp t≤((2*(n/4):ℕ):ℝ)+2)→
    ∀k l:ℝ→ℝ,Continuous k→Continuous l→(∀t∈S,0≤k t)→(∀t∈S,0≤l t)→
    ∀r:ℝ,0≤r → r < 1 → ∀m:ℕ,m≤n+1→∀rev:Bool,
    let h:=2*(n/4)
    let A:=physicalSecondSign F h S k
    let B:=physicalSecondSign F h S l
    let V:=Measure.pi fun _:Fin 3=>W
    let u:=fun (z:Fin 3→DyadicWorld F)(i:ℕ)=>degreeAssembly F n z (if rev then n-i else i)
    ((∫z in endsEvent A B,compactRemainder (u z) m (n+1) r ∂V)/V.real (endsEvent A B)≤C*r^m/(1-r)) :=by
  obtain ⟨K,kp,T⟩:=negative_point_coefficient_posterior F
  let D:ℝ:=∫x,|x| ∂ν
  let C:=max K D
  have c0:0<C:=kp.trans_le (le_max_left _ _)
  refine ⟨C,c0,?_⟩
  intro W wp raw ind noise n wh S ne sc band k l ck cl hk hl r r0 r1 m md rev
  let a:=ordinaryPhysicalStream F
  let h:=2*(n/4)
  let A:=physicalSecondSign F h S k
  let B:=physicalSecondSign F h S l
  let u:=fun (i:ℕ)(z:Fin 3→DyadicWorld F)=>degreeAssembly F n z (if rev then n-i else i)
  have PP:=T W ν H H2 raw ind noise h wh
  have L(j:ℕ)(jh:j<h):(∫y in A,|a y j| ∂W)/W.real A≤K:=
    PP j jh S ne sc band _ ck hk
  have R(j:ℕ)(jh:j<h):(∫y in B,|a y j| ∂W)/W.real B≤K:=
    PP j jh S ne sc band _ cl hl
  have eq(i:ℕ)(im:i<n+1):∃j:Fin (n+1),∀z,u i z=wholeEndRead a n h z j:=by
    let j:Fin (n+1):=⟨if rev then n-i else i,by split <;>omega⟩
    exact ⟨j,fun z=>degreeAssembly_at_site F n z j⟩
  exact three_end_compact W ν H a raw (physical_second_sign_meas F h S sc ne ck)
    (physical_second_sign_meas F h S sc ne cl) h n kp.le L R u eq r0 r1 m

theorem shifted_compact_remainder (u:ℕ→ℝ)(m n:ℕ){r μ:ℝ}(r0:0≤r)(r1:r<1):
    compactRemainder (fun i=>μ+u i) m n r≤compactRemainder u m n r+|μ| * r^m/(1-r):=by
  unfold compactRemainder
  have B:(∑j∈range (n-m),|μ+u (m+j)| * r^(m+j))≤∑j∈range (n-m),(|u (m+j)| * r^(m+j)+|μ| * r^(m+j)):=by
    apply sum_le_sum;intro j _
    rw [←add_mul,add_comm |u (m+j)|]
    exact mul_le_mul_of_nonneg_right (abs_add_le ..) (pow_nonneg r0 _)
  apply B.trans
  rw [sum_add_distrib]
  have E:(∑j∈range (n-m),|μ| * r^(m+j))=(|μ| * r^m)*(∑j∈range (n-m),r^j):=by
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    rw [pow_add,mul_assoc]
  rw [E]
  have G:(∑j∈range (n-m),r^j)≤1/(1-r):=by
    apply (le_div_iff₀ (sub_pos.mpr r1)).mpr
    rw [geom_sum_mul_neg];linarith only [pow_nonneg r0 (n-m)]
  have K:=(mul_le_mul_of_nonneg_left G (mul_nonneg (abs_nonneg μ) (pow_nonneg r0 m))).trans_eq (show (|μ| * r^m)*(1/(1-r))=|μ| * r^m/(1-r) by ring)
  linarith only [K]

#print axioms negative_original_compact_truncation
#print axioms shifted_compact_remainder
end KiwiLean.R033
