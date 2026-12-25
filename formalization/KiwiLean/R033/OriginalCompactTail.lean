import KiwiLean.R033.PointCoefficientPosterior
import KiwiLean.R033.ThreeEndCompact
import KiwiLean.R033.DegreeAssemblySite
import KiwiLean.R033.PhysicalEventRegular
/-! Genuine finite Kac polynomial on a compact disk under FOUR rare signs.
Every orientation uses the very same polynomial and conditioning event.
In particular, its conditional truncation error is uniformly geometric. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal

theorem original_compact_truncation (F:FBM.{0} (1/2))(ν:Measure ℝ)[IsProbabilityMeasure ν]
    (H:MemLp (fun x:ℝ=>x) 2 ν)(H2:(∫x,x^2 ∂ν)=1):
    ∃C:ℝ,0<C ∧ ∀(W:Measure (DyadicWorld F))[IsProbabilityMeasure W],
    MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _:ℕ=>ν))→
    iIndepFun (fun (i:ℕ)(v:DyadicWorld F)=>v i) W→
    (∀i:ℕ,MeasurePreserving (fun w:DyadicWorld F=>(w i).1) W (F.μ.prod F.μ))→
    ∀n:ℕ,2≤2*(n/4)→∀S:Set ℝ,S.Nonempty→
    (∀t∈S,2≤exp t ∧ exp t≤((2*(n/4):ℕ):ℝ)+2)→
    ∀k:Fin 4→ℝ→ℝ,(∀i,Continuous (k i))→(∀i,∀t∈S,0≤k i t)→
    ∀r:ℝ,0≤r → r < 1 → ∀m:ℕ,m≤n+1→∀rev:Bool,
    let h:=2*(n/4)
    let A:=physicalSignedEvent F h S (k 0) (k 1)
    let B:=physicalSignedEvent F h S (k 2) (k 3)
    let V:=Measure.pi fun _:Fin 3=>W
    let u:=fun (z:Fin 3→DyadicWorld F)(i:ℕ)=>degreeAssembly F n z (if rev then n-i else i)
    ((∫z in endsEvent A B,compactRemainder (u z) m (n+1) r ∂V)/V.real (endsEvent A B)≤C*r^m/(1-r)) ∧
    ∀z,∀x:ℝ,|x|≤r→|(kac (n+1) (u z)).eval x-(kac m (u z)).eval x|≤compactRemainder (u z) m (n+1) r:=by
  obtain ⟨K,kp,T⟩:=point_coefficient_posterior F
  let D:ℝ:=∫x,|x| ∂ν
  have d0:0≤D:=integral_nonneg (fun _=>abs_nonneg _)
  let C:=max K D
  have c0:0<C:=kp.trans_le (le_max_left _ _)
  refine ⟨C,c0,?_⟩
  intro W wp raw ind noise n wh S ne band k ck hk r r0 r1 m md rev
  let a:=ordinaryPhysicalStream F
  let h:=2*(n/4)
  let A:=physicalSignedEvent F h S (k 0) (k 1)
  let B:=physicalSignedEvent F h S (k 2) (k 3)
  let u:=fun (i:ℕ)(z:Fin 3→DyadicWorld F)=>degreeAssembly F n z (if rev then n-i else i)
  have PP:=T W ν H H2 raw ind noise h wh
  have L(j:ℕ)(jh:j<h):(∫y in A,|a y j| ∂W)/W.real A≤K:=
    PP j jh S ne band _ _ (ck 0) (ck 1) (hk 0) (hk 1)
  have R(j:ℕ)(jh:j<h):(∫y in B,|a y j| ∂W)/W.real B≤K:=
    PP j jh S ne band _ _ (ck 2) (ck 3) (hk 2) (hk 3)
  have eq(i:ℕ)(im:i<n+1):∃j:Fin (n+1),∀z,u i z=wholeEndRead a n h z j:=by
    let j:Fin (n+1):=⟨if rev then n-i else i,by split <;>omega⟩
    exact ⟨j,fun z=>degreeAssembly_at_site F n z j⟩
  exact ⟨three_end_compact W ν H a raw (physical_signed_meas F h S ne (ck 0) (ck 1))
     (physical_signed_meas F h S ne (ck 2) (ck 3)) h n kp.le L R u eq r0 r1 m,
     fun z _ hx=>compact_remainder_osc (fun j=>u j z) md hx⟩
#print axioms original_compact_truncation
end KiwiLean.R033
