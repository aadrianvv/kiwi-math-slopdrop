import KiwiLean.R404.Dec23OppositeSnapshot
/-! All nonzero real Stauffer tilts from one negative ordinary integer
anchor. Positive states are not independent copies of negative fields:
the opposite-colour Borel graph and exact finite bias reversal identify
their laws. Includes all moving, not just fixed, parameters. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane
open Set Filter Real MeasureTheory Metric GPSMarks
open scoped ENNReal Topology
def MovingState (t:ℝ) (v:ProbabilityMeasure State):Prop:=
  ∀(R:ℕ→ℝ) (rp:∀i,0<R i),Tendsto R atTop atTop→∀p:ℕ→Bias,
    Tendsto (fun i=>((p i:ℝ)-1/2)*(R i)^(3/4:ℝ)) atTop (𝓝 t)→
    Tendsto (fun i=>meshStateLaw (⟨R i,rp i⟩,p i)) atTop (𝓝 v)
theorem moving_opposite {t:ℝ}{v:ProbabilityMeasure State}(orig:MovingState t v):
    MovingState (-t) (v.map colourMate):=by
  intro R rp big p bias
  let q:=fun n=>unitInterval.symm (p n)
  have re:Tendsto (fun n=>((q n:ℝ)-1/2)*(R n)^(3/4:ℝ)) atTop (𝓝 t):=by
    have H:=bias.neg
    rw [neg_neg] at H
    apply H.congr
    intro n
    change -(((p n:ℝ)-1/2)*(R n)^(3/4:ℝ))=(1-(p n:ℝ)-1/2)*(R n)^(3/4:ℝ)
    ring
  let mu:=fun n:ℕ=>(⟨siteLaw (q n),inferInstance⟩:ProbabilityMeasure Config)
  have opp:=physical_opposite_limit R rp big mu v (orig R rp big q re)
  apply opp.congr
  intro i
  change ProbabilityMeasure.map (⟨siteLaw (q i),inferInstance⟩:ProbabilityMeasure Config)
    (fun w=>encode (R i) (rp i) (KiwiLean.R398.flipColors w))=_
  rw [flip_mesh_law]
  simp only [q,unitInterval.symm_symm]
#print axioms moving_opposite
end KiwiLean.R404.Triangular.GPSPlane