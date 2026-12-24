import KiwiLean.R033.SignMeshes
import KiwiLean.R033.SignedBlockTransform
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal Topology

theorem four_price_amplitudes (a b c d:ℝ):(a+b+4*(c+d))^2≤4*(a^2+b^2+16*(c^2+d^2)):=by
  nlinarith only [sq_nonneg (a-b),sq_nonneg (a-4*c),sq_nonneg (a-4*d),
      sq_nonneg (b-4*c),sq_nonneg (b-4*d),sq_nonneg (4*c-4*d)]

theorem zeroExtend_difference {n:ℕ}(x y:Fin n→ℝ):
    (fun j=>zeroExtend x j-zeroExtend y j)=zeroExtend (fun i=>x i-y i):=by
  funext j;by_cases h:j<n
  · simp only [zeroExtend,dite_eq_left h]
  · simp only [zeroExtend,dite_eq_right h,sub_self]

theorem mesh_actual_read (F:FBM (1/2)){n:ℕ}(z:SignBlock F n)(match0:exactEvenCells F z):
    ∀m:ℕ,0<m→m≤n→∀q:ℝ,∀b:Bool,∀t:ℝ,
        let s:ℝ:=if b then -1 else 1
        let w:=if b then z.1.2 else z.1.1
        |(∑j:Fin m⊕Fin m,pulse t (signPosition m q j)*signLetter m (zeroExtend z.2.1.1) (zeroExtend z.2.2.1) s j)-
          brownianPulse F (a:=q) (b:=q+2*(m:ℝ)) (le_add_of_nonneg_right (by positivity)) t w|≤pulse t q*sqrt (signBlockPrice F n z):=by
  obtain ⟨i0,j0,plus,minus⟩:=match0
  intro m mp mn q b t
  have bound:=coupled_block_transform F z.1.1 z.1.2 (zeroExtend z.2.1.1) (zeroExtend z.2.2.1)
     (zeroExtend z.2.1.2) (zeroExtend z.2.2.2) mp mn q i0 j0 plus minus b t
  dsimp only at bound ⊢
  apply bound.trans
  apply mul_le_mul_of_nonneg_left _ (pulse_nonneg _ _)
  rw [zeroExtend_difference,zeroExtend_difference]
  exact Real.le_sqrt_of_sq_le (by
    have V:=four_price_amplitudes (runAbs (zeroExtend (fun j=>z.2.1.1 j-z.2.1.2 j)) n)
      (runAbs (zeroExtend (fun j=>z.2.2.1 j-z.2.2.2 j)) n) (cellRadius F (2*n) z.1.1) (cellRadius F (2*n) z.1.2)
    simpa only [cellRadius,Real.sq_sqrt (sqrt_nonneg _),signBlockPrice,brownPrice,pathLoss,finiteGap,cellEnvelopeSq] using V)
#print axioms mesh_actual_read
end KiwiLean.R033
