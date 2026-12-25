import KiwiLean.R033.PhysicalRightFrequency
import KiwiLean.R033.MeshPrimitive
import KiwiLean.R033.PhysicalOrderDefs
/-! Genuine physical two-sign endpoint read on both original and reciprocal
orders, allowing an arbitrary cutter through the block. The price is uniform
for the whole compact set of right frequencies, includes w=0 literally,
and uses the original (including atomic) coefficient realization. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal
def rightAtom (F:FBM (1/2)){n:ℕ}(z:SignBlock F n) (b rev:Bool)(w R J q r:ℝ):ℝ:=
  ∑j:Fin n⊕Fin n, if signPosition n q j<r then rightWeight rev w R J (signPosition n q j)*
      signLetter n (zeroExtend z.2.1.1) (zeroExtend z.2.2.1) (if b then -1 else 1) j else 0
def rightBrown (F:FBM (1/2))(z:F.Ω) (rev:Bool)(w R J q r:ℝ):ℝ:=
  endpointIntegral q r (rightWeight rev w R J) (fun y=>rightSlope rev w R*rightWeight rev w R J y)
    (fun y=>F.B (y-q) z)
theorem true_right_block (F:FBM (1/2)){n:ℕ}(hn:0<n)(z:SignBlock F n)
    (good:fullPrimitiveMatch F n z) (sg rev:Bool){w R J r:ℝ}(w0:0≤w)(R0:0<R)
    (qr:2*(n:ℝ)≤r)(clip:r≤2*(n:ℝ)+2*(n:ℝ))(width:r-2*(n:ℝ)≤R)(cap:r≤J):
    let q:=2*(n:ℝ)
    |rightAtom F z sg rev w R J q r-rightBrown F (if sg then z.1.2 else z.1.1) rev w R J q r|≤
      (1+w)*(sqrt q*physicalMark F n z):=by
  let q:=2*(n:ℝ)
  let x:=signPosition n q
  let u:=signLetter n (zeroExtend z.2.1.1) (zeroExtend z.2.2.1) (if sg then -1 else 1)
  let U:=if sg then z.1.2 else z.1.1
  dsimp only
  rw [physicalMark_times_root F hn]
  have ax(j:Fin n⊕Fin n):q≤x j:=by
    cases j with
    | inl j=>change q≤q+2*(j.val:ℝ);linarith only [Nat.cast_nonneg (α:=ℝ) j.val]
    | inr j=>change q≤q+2*(j.val:ℝ)+1;linarith only [Nat.cast_nonneg (α:=ℝ) j.val]
  exact rightFrequency_block_gap (show 0≤2*(n:ℝ) by positivity) qr cap R0 width w0
    rev x u ax (fun y=>F.B (y-q) U) ((F.paths U).comp (continuous_id.sub continuous_const))
    (fun y hy=>good q sg false y ⟨hy.1,hy.2.trans clip⟩)
#print axioms true_right_block
end KiwiLean.R033
