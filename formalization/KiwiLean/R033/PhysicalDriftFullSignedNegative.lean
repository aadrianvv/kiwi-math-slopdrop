import KiwiLean.R033.PhysicalDriftRowPosterior
import KiwiLean.R033.PhysicalDriftWholeSignRelative
import KiwiLean.R033.OrdinaryPhysicalKac
/-! True original finite iid polynomial, all positive-argument near-edge in either raw sign orientation
points in both orientations, under only the two actual negative-argument
Gaussian survival events. The assembly preserves the entire iid law and
uses no independence of coefficients after conditioning. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal

theorem physical_whole_signed_drift_under_negative (F:FBM.{0} (1/2))(ν:Measure ℝ)[IsProbabilityMeasure ν]
    (H:MemLp (fun x:ℝ=>x) 2 ν)(H0:(∫x,x ∂ν)=0)(H2:(∫x,x^2 ∂ν)=1)
    (W:Measure (DyadicWorld F))[IsProbabilityMeasure W]
    (raw:MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _:ℕ=>ν)))
    (blk:iIndepFun (fun (i:ℕ)(v:DyadicWorld F)=>v i) W)
    (no:∀i:ℕ,MeasurePreserving (fun w:DyadicWorld F=>(w i).1) W (F.μ.prod F.μ)):
    ∃C:ℝ,0<C ∧
       ∀(n:ℕ),Even n→4≤n→
       let h:=2*(n/4)
       let R:ℝ:=(h:ℝ)+2
       ∀S T:Set ℝ,S.Nonempty→T.Nonempty→IsCompact S→IsCompact T→
       (∀t∈S,2≤exp t ∧ exp t≤R)→(∀t∈T,2≤exp t ∧ exp t≤R)→
       ∀l r:ℝ→ℝ,Continuous l→Continuous r→(∀t∈S,0≤l t)→(∀t∈T,0≤r t)→
       ∀J:ℕ,J≤prefixCover h→2^J≤h→∀μ:ℝ,0<μ→∀s:ℝ,s^2=1→
       let E:=endsEvent (physicalSecondSign F h S l) (physicalSecondSign F h T r)
       let V:=Measure.pi fun _:Fin 3=>W
       let w:=fun (z:Fin 3→DyadicWorld F)(i:ℕ)=>wholeDriftWord n h (ordinaryPhysicalStream F (z 0))
             (ordinaryPhysicalStream F (z 1)) (ordinaryPhysicalStream F (z 2)) i
       V.real (E∩{z|∃x∈Icc (exp (-1/(Nat.cast (2^J:ℕ):ℝ))) 1,
         (kac (n+1) (fun i=>μ+s*w z i)).eval x≤0 ∨ (kac (n+1) (fun i=>μ+s*w z (n-i))).eval x≤0})/V.real E≤
       (C*((sqrt 2)⁻¹)^J+3*(∫x,|x| ∂ν)/(h:ℝ))/(μ/8):=by
  obtain ⟨D,d0,T⟩:=physical_single_row_posterior F
  let C:=4*(sqrt D*sqrt 2/(sqrt 2-1)+sqrt D*sqrt 2/(1-(sqrt 2)⁻¹))
  have s0:0<sqrt 2-1:=sub_pos.mpr Real.one_lt_sqrt_two
  have t0:0<1-(sqrt 2)⁻¹:=sub_pos.mpr (inv_lt_one_of_one_lt₀ Real.one_lt_sqrt_two)
  have Cp:0<C:=by dsimp only [C];positivity
  refine ⟨C,Cp,?_⟩
  intro n even n4 h R S A Sn An Sc Ac Sb Ab l r lc rc ln rn J Jc Jh μ mp s sg
  have wh:2≤h:=by dsimp only [h];omega
  let u:=ordinaryPhysicalStream F
  have L(i:ℕ)(hi:i<prefixCover h):=T W ν H H0 H2 raw blk no h wh ⟨i,hi⟩ S Sn Sc Sb l lc ln
  have Q(i:ℕ)(hi:i<prefixCover h):=T W ν H H0 H2 raw blk no h wh ⟨i,hi⟩ A An Ac Ab r rc rn
  have ml:=physical_second_sign_meas F h S Sc Sn lc
  have mr:=physical_second_sign_meas F h A Ac An rc
  apply whole_signed_drift_relative_from_rows W ν u raw H n even n4 J sg d0.le mp Jc Jh ml mr
    (fun i hi=>(L i hi).1.integrable (by norm_num))
    (fun i hi=>by simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm (2:ℝ)] using (L i hi).2)
    (fun i hi=>by simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm (2:ℝ)] using (Q i hi).2)

theorem genuine_whole_signed_drift_under_negative (F:FBM.{0} (1/2))(ν:Measure ℝ)[IsProbabilityMeasure ν]
    (H:MemLp (fun x:ℝ=>x) 2 ν)(H0:(∫x,x ∂ν)=0)(H2:(∫x,x^2 ∂ν)=1)
    {γ:ℝ}(hg:0<γ)(mom:Integrable (momentLoad (fun x:ℝ=>x) γ) ν):
    ∃C:ℝ,0<C ∧ ∃W:Measure (DyadicWorld F),IsProbabilityMeasure W ∧
       (∀n h:ℕ,MeasurePreserving (wholeEndRead (ordinaryPhysicalStream F) n h)
          (Measure.pi (fun _:Fin 3=>W)) (Measure.pi (fun _:Fin (n+1)=>ν))) ∧
       ∀(n:ℕ),Even n→4≤n→
       let h:=2*(n/4)
       let R:ℝ:=(h:ℝ)+2
       ∀S T:Set ℝ,S.Nonempty→T.Nonempty→IsCompact S→IsCompact T→
       (∀t∈S,2≤exp t ∧ exp t≤R)→(∀t∈T,2≤exp t ∧ exp t≤R)→
       ∀l r:ℝ→ℝ,Continuous l→Continuous r→(∀t∈S,0≤l t)→(∀t∈T,0≤r t)→
       ∀J:ℕ,J≤prefixCover h→2^J≤h→∀μ:ℝ,0<μ→∀s:ℝ,s^2=1→
       let E:=endsEvent (physicalSecondSign F h S l) (physicalSecondSign F h T r)
       let V:=Measure.pi fun _:Fin 3=>W
       let w:=fun (z:Fin 3→DyadicWorld F)(i:ℕ)=>wholeDriftWord n h (ordinaryPhysicalStream F (z 0))
             (ordinaryPhysicalStream F (z 1)) (ordinaryPhysicalStream F (z 2)) i
       V.real (E∩{z|∃x∈Icc (exp (-1/(Nat.cast (2^J:ℕ):ℝ))) 1,
         (kac (n+1) (fun i=>μ+s*w z i)).eval x≤0 ∨ (kac (n+1) (fun i=>μ+s*w z (n-i))).eval x≤0})/V.real E≤
       (C*((sqrt 2)⁻¹)^J+3*(∫x,|x| ∂ν)/(h:ℝ))/(μ/8):=by
  obtain ⟨_,_,W,wp,blk,raw,ord,no,_,_⟩:=raw_physical_Kac_family F ν H H0 H2 hg mom
  let _ :IsProbabilityMeasure W:=wp
  obtain ⟨C,cp,P⟩:=physical_whole_signed_drift_under_negative F ν H H0 H2 W raw blk no
  exact ⟨C,cp,W,wp,ord,P⟩

#print axioms physical_whole_signed_drift_under_negative
#print axioms genuine_whole_signed_drift_under_negative
end KiwiLean.R033
