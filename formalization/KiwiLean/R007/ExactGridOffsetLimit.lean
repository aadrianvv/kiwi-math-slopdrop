import KiwiLean.R007.ExactScoreMeshProbe
/-! Genuine deterministic offsets of the two comparison channels at
the original saddle. Side shifts are computed internally from Gibbs
cell means; no side-drift hypothesis. The hypotheses on the low
cut tolerance and area contrasts are precisely continuous functions
of the two observed low triples. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set
open scoped ENNReal Topology
def limitGridOffset {I:Type*}(t:I→ℝ)(tr tc er ec u v:ℝ)(j:Bool×Option I):ℝ:=
  if j.1 then markOffset t tc ec (2*(v-u)) j.2 else markOffset t tr er (2*(u-v)) j.2

theorem genuine_grid_offset_limit {I:Type*}(t:I→ℝ)(M:ℕ→ℝ)(P:∀n,0<M n)(large:Tendsto M atTop atTop)
    (L w v:ℕ→ℕ)(lp:∀n,0<L n)(x y:∀n,ArrayPair (L n))
    {u z tr tc er ec:ℝ}
    (sa:Tendsto (fun n=>SideCLT.loc (M n) (L n+w n)) atTop (𝓝 u))
    (sb:Tendsto (fun n=>SideCLT.loc (M n) (L n+v n)) atTop (𝓝 z))
    (t1:Tendsto (fun n=>cutTolerance (lp n) (contrastRow ((x n).1,(y n).1))/sqrt (M n)) atTop (𝓝 tr))
    (t2:Tendsto (fun n=>cutTolerance (lp n) (contrastRow ((y n).2,(x n).2))/sqrt (M n)) atTop (𝓝 tc))
    (e1:Tendsto (fun n=>(earlyEnd (x n).1 (y n).1:ℝ)/(M n*sqrt (M n))) atTop (𝓝 er))
    (e2:Tendsto (fun n=>(earlyEnd (y n).2 (x n).2:ℝ)/(M n*sqrt (M n))) atTop (𝓝 ec)):
    Tendsto (fun n=>trueGridOffset t (M n) (boltzTilt (M n) (P n)) (w n) (v n) (lp n) (x n) (y n))
       atTop (𝓝 (limitGridOffset t tr tc er ec u z)):=by
  have d1:=SideCLT.unequal_side_count_drift M P large _ _ sa sb
  have d2:=SideCLT.unequal_side_count_drift M P large _ _ sb sa
  apply tendsto_pi_nhds.mpr;rintro ⟨s,j⟩;cases s <;> cases j with
  | none=>first | exact t1.add d1 | exact t2.add d2
  | some i=>first | exact e1.add (d1.const_mul (t i)) | exact e2.add (d2.const_mul (t i))
#print axioms genuine_grid_offset_limit
end KiwiLean.R007.BlockFourier.MacroBridge

