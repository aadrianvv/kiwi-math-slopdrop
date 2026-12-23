import KiwiLean.R404.Dec23NegativeShellPivots
import KiwiLean.R404.Dec23NegativeQueryWindow
import KiwiLean.R404.Dec23WallGatePrices
/-! Read back the microscopic certificate in the original, unreflected field.
Global white/black arm budgets remain those of the original event, not of a
weaker balanced event. Only the local cost uses the reversed balanced pivotal. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set MeasureTheory Real Pivotal RectPivotal GPSLocal ArmScaleCost KiwiLean.R398 KiwiLean.R398.Arm
open scoped ENNReal Classical BigOperators

def balancedQuery (Q:ShellQuery):ShellQuery:={Q with whites:=2,kind:=Or.inl rfl}

def negativePrice (Q:ShellQuery)(p:Icc (0:ℝ) 1)(x:Site):ℝ:=
  (siteLaw (unitInterval.symm p)).real (negShellFlag Q.whites Q.center Q.inner Q.outer x)

def ReverseLocalSupply (Q:ShellQuery)(p:Icc (0:ℝ) 1)(K B:ℝ):Prop:=
  ∀v:Board Q.center Q.outer,∀{d h:ℕ}(G:DepthGrids d h),MeetsBoard Q v G→
  ∃L:Set Config, negShellFlag Q.whites Q.center Q.inner Q.outer v.val⊆L ∧
    Pivotal.ReadsSites (boxAround v.val (geomGrid (geomGrid 3 G.N) G.M)) L ∧
    (siteLaw (unitInterval.symm p)).real L≤gradedPrice K B*((1+(d:ℝ))^(-(31/32:ℝ))*(1+(h:ℝ))^(-(9/32:ℝ)))

theorem reverse_local_supply {Q:ShellQuery}{K B:ℝ}(K1:1≤K){p:Icc (0:ℝ) 1}(cp:(critical:ℝ)≤p)
    (lower:WeightedLowerQueries (balancedQuery Q) p K anchorWeight) (tri:ThreePrices (balancedQuery Q) p B):
    ReverseLocalSupply Q p K B:=by
  intro v d h G fits
  have fit:MeetsBoard (balancedQuery Q) v G:=⟨fits.small,fits.room,fits.apart,fits.ports,fits.far⟩
  obtain ⟨L,sub,reads,pay⟩:=depth_witness_on_board K1 cp lower tri v G fit
  have two:2≤Q.whites:=by rcases Q.kind with k|k <;> omega
  refine ⟨KiwiLean.R398.flipColors ⁻¹' L,?_,polarity_reads reads,?_⟩
  · intro w neg
    exact sub (negative_flag_is_reflected_balanced two _ _ neg)
  · rw [polarity_law (finite_boxAround _ _) reads,dual_dual]
    exact pay

theorem reverse_gate_inside {Q:ShellQuery} {K:ℝ}{p:Icc (0:ℝ) 1}(cp:(critical:ℝ)≤p)
    (lower:MirrorLower Q p K anchorWeight) {u:ℕ}(lo:Q.inner≤u) (lt:u<Q.outer):
    phaseCost (unitInterval.symm p) Q.whites Q.center Q.inner u≤K*((Q.inner:ℝ)/u)^(phaseExponent Q.whites Q.inner):=by
  let A:ShellQuery:=⟨Q.center,Q.whites,Q.inner,u,Q.kind,Q.pos,lo⟩
  exact lower A (lower_outer_rank A Q lt) p cp le_rfl

theorem reverse_gate_outside {Q:ShellQuery} {K:ℝ}{p:Icc (0:ℝ) 1}(cp:(critical:ℝ)≤p)
    (lower:MirrorLower Q p K anchorWeight) {s:ℕ}(gt:Q.inner<s) (large:3<s) (le:s≤Q.outer):
    phaseCost (unitInterval.symm p) Q.whites Q.center s Q.outer≤K*((s:ℝ)/Q.outer)^(freeExponent Q.whites):=by
  let A:ShellQuery:=⟨Q.center,Q.whites,s,Q.outer,Q.kind,Q.pos.trans gt,le⟩
  have cap:=lower A (larger_inner_rank (A:=A) (B:=Q) rfl gt) p cp le_rfl
  change phaseCost (unitInterval.symm p) Q.whites Q.center s Q.outer≤K*((s:ℝ)/Q.outer)^(phaseExponent Q.whites s) at cap
  have same:phaseExponent Q.whites s=freeExponent Q.whites:=by simp [phaseExponent,freeExponent,not_le.mpr large]
  rwa [same] at cap

theorem neg_empty_before_source {c x:Site}{r T k:ℕ}(off:latticeDist c x<r):negShellFlag k c r T x=∅:=by
  apply eq_empty_iff_forall_notMem.mpr
  intro w flagged
  apply flagged.2
  apply (shell_reads k c r T (Function.update w x false) (Function.update w x true) ?_).mp flagged.1
  intro z hz
  have ne:z≠x:=by intro eq;subst z;apply hz.2;change latticeDist c x≤r-1;omega
  simp only [Function.update_of_ne ne]

#print axioms reverse_local_supply
#print axioms reverse_gate_outside
#print axioms neg_empty_before_source
end KiwiLean.R404.Triangular.ArmMenger
