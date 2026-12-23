import KiwiLean.R404.Dec23HeavyRimEscape
/-! Multiplicative whole-plane cutoff for any compactly supported test of
the finite cardinality. The true infinite cluster contributes zero, not
its visible component. Factorization uses disjoint annuli of the original
infinite product and preserves the microscopic root one-arm prefactor. -/
noncomputable section
namespace KiwiLean.R404.Triangular.HeavyRim
open Set MeasureTheory Pivotal RecordCross KiwiLean.R398.Arm
open scoped ENNReal Classical BigOperators

theorem finite_crop_probability {K k:ℝ}(K0:0≤K)(kp:0<k)
    (arms:∀x:Site,∀r:ℕ,0<r→ k*(r:ℝ)^(-armExponent)≤(siteLaw critical).real (fullPlaneArm x r) ∧
       (siteLaw critical).real (fullPlaneArm x r)≤K*(r:ℝ)^(-armExponent)):
    ∃q:ℝ,0<q ∧ q≤1 ∧ ∀p:Icc (0:ℝ) 1,∀ t n N s:ℕ,20≤t→s≤32*t→640*stride t n≤N→
      ∀ f:ℕ→ℝ,(∀a:ℕ,reservoirCoreThreshold k (8*t)≤a→f a=0)→
      (siteLaw p).real {w|fullStatistic f w≠boxStatistic f N w}≤(siteLaw p).real (fullPlaneArm 0 s)*(1-q)^n:=by
  obtain ⟨q,qp,q1,safe⟩:=safe_probability K0 kp arms
  refine ⟨q,qp,q1,?_⟩
  intro p t n N s tw small room f upper
  let scale:=fun i:Fin n=>stride t i.val
  let u:=fun i:Fin n=>reservoirCoreThreshold k (8*scale i)
  let core:=fun i:Fin n=>safeRing (scale i) (u i)
  let U:=fun i:Fin n=>band (scale i)
  let B:=⋃i:Fin n,U i
  let miss:=⋂i:Fin n,(core i)ᶜ
  have minS (i:Fin n):t≤scale i:=Nat.le_mul_of_pos_right _ (by positivity)
  have read (i:Fin n):ReadsColors (U i) ((core i)ᶜ):=(safe_reads (by have a:=minS i;omega:0<scale i) (u i)).compl
  have dis (i j:Fin n)(ne:i≠j):Disjoint (U i) (U j):=bands_apart t (by omega) (fun e=>ne (Fin.ext e))
  have cutRead:Pivotal.ReadsSites B miss:=by
    intro w v eq
    have test (i:Fin n):w∈(core i)ᶜ ↔ v∈(core i)ᶜ:=read i (fun x hx=>eq x (mem_iUnion.mpr ⟨i,hx⟩))
    simp only [miss,mem_iInter,test]
  have early:Disjoint (boxAround 0 s) B:=by
    apply Set.disjoint_left.mpr
    intro x h b
    obtain ⟨i,hi⟩:=mem_iUnion.mp b
    have lo:¬latticeDist 0 x≤32*scale i:=hi.1
    have hx:latticeDist 0 x≤s:=h
    have si:=minS i
    omega
  have last:t≤stride t n:=Nat.le_mul_of_pos_right _ (by positivity)
  have inc:=crop_disagreement tw room (by omega:s≤N) u f (by
    intro i a ua
    apply upper a
    apply le_trans _ ua
    unfold reservoirCoreThreshold u
    apply Nat.ceil_mono
    apply mul_le_mul_of_nonneg_left _ (half_pos (coreFirstConstant_pos kp)).le
    apply Real.rpow_le_rpow (Nat.cast_nonneg _)
    · exact_mod_cast Nat.mul_le_mul_left 8 (minS i)
    · norm_num [volumeExponent])
  have prodEq:(siteLaw p).real miss=∏i:Fin n,(siteLaw p).real (core i)ᶜ:=
    siteLaw_iInter_eq_prod_of_disjoint_support p U dis (fun i=>finite_band _) _ read
  have cost:(siteLaw p).real miss≤(1-q)^n:=by
    rw [prodEq]
    calc _≤∏_i:Fin n,(1-q):=by
           apply Finset.prod_le_prod₀ (fun _ _=>measureReal_nonneg)
           intro i _
           have price:=safe _ (tw.trans (minS i)) p
           rw [measureReal_compl ((safe_reads (by have a:=minS i;omega:0<scale i) (u i)).measurableSet (finite_band _)),probReal_univ]
           linarith only [price]
         _=_:=by simp
  have indep: (siteLaw p).real (fullPlaneArm 0 s∩miss)=(siteLaw p).real (fullPlaneArm 0 s)*(siteLaw p).real miss:=
    measureReal_inter_of_reads p (finite_boxAround _ _) (Set.finite_iUnion (fun i=>finite_band (scale i))) early (reads_fullPlaneArm _ _) cutRead
  exact ((measureReal_mono inc (measure_ne_top _ _)).trans_eq indep).trans (mul_le_mul_of_nonneg_left cost measureReal_nonneg)

#print axioms finite_crop_probability
end KiwiLean.R404.Triangular.HeavyRim
