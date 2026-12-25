import KiwiLean.R033.ObservedJointSquares
import KiwiLean.R033.RawPrefixCost
import KiwiLean.R033.RawPrefixObservables
/-! All admissible realizations, not just one existential realization, obey
the finite-prefix posterior bound for original Kac coefficients. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal
theorem coupled_original_prefix_price (F:FBM.{0} (1/2)):
    ∃k:ℕ,∀(W:Measure (DyadicWorld F))[IsProbabilityMeasure W],
    iIndepFun (fun (i:ℕ)(v:DyadicWorld F)=>v i) W→
    (∀i:ℕ,MeasurePreserving (fun w:DyadicWorld F=>(w i).1) W (F.μ.prod F.μ))→
       ∀h:ℕ,2≤h→∀m:ℕ,0<m→m≤h→∀(S:Set ℝ),S.Nonempty→
       (∀x∈S,2≤exp x ∧ exp x≤(h:ℝ)+2)→
       ∀(a b:ℝ→ℝ),Continuous a→Continuous b→(∀x∈S,0≤a x)→(∀x∈S,0≤b x)→
       ∀E:Set (Fin m→ℝ),MeasurableSet E→
       let A:=observedPairEvent F h (fun i z=>(z i).1) S a b
       let g:=fun (z:DyadicWorld F)(j:Fin m)=>ordinaryPhysicalStream F z j.val
       (W.real (A∩g ⁻¹' E)/W.real A)^2≤3^k*(m:ℝ)^k*W.real (g ⁻¹' E):=by
  obtain ⟨C,c0,Sq⟩:=observed_joint_squares F
  obtain ⟨k,K⟩:=raw_prefix_cost c0
  refine ⟨k,?_⟩
  intro W wp blk no h wh m mp mh S ne ran a b ca cb ha hb E me
  let d:=fun i:Fin (prefixCover h)=>prefixCover m ≤ i.val
  let e:=fun (i:ℕ)(z:DyadicWorld F)=>(z i).1
  let f:=fun (i:ℕ)(z:DyadicWorld F)=>rawRowObs F i (z i)
  have mf(i:ℕ):Measurable (f i):=(rawRowObs_meas F i).comp (measurable_pi_apply i)
  have ind:iIndepFun (fun (i:ℕ)(z:DyadicWorld F)=>(e i z,f i z)) W:=
    blk.comp (fun (i:ℕ)(z:SignBlock F (2^i))=>(z.1,rawRowObs F i z)) (fun i=>measurable_fst.prodMk (rawRowObs_meas F i))
  have T:=Sq W e f no mf ind h wh d S ne ran a b ca cb ha hb (rowSiteRead mh ⁻¹' E) (rowSiteRead_meas mh me)
  let g:=fun (z:DyadicWorld F)(j:Fin m)=>ordinaryPhysicalStream F z j.val
  have eq:(fun (z:DyadicWorld F)(i:{j//¬d j})=>f i.val.val z) ⁻¹' (rowSiteRead mh ⁻¹' E)=g ⁻¹' E:=by
    ext z;change rowSiteRead mh (fun i=>rawRowObs F i.val.val (z i.val.val))∈E ↔ g z∈E
    rw [rowSiteRead_actual]
  dsimp only at T ⊢
  rw [eq] at T
  exact T.trans ((mul_le_mul_of_nonneg_left (K m h mp) measureReal_nonneg).trans_eq (mul_comm ..))

#print axioms coupled_original_prefix_price
end KiwiLean.R033
