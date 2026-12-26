import KiwiLean.R404.Dec26CleanWhiteSimulator
/-! One finite sample of original, nondegenerate, all-open segment paths
recovers an entire mixed vector, not just its individual marginals.
The probability is paid BEFORE choosing how to use the vector. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set RimRead MeasureTheory Filter GPSPlane.Cutoff.Moment.Corridor
open scoped Classical Topology BigOperators
noncomputable section

structure WhitePanelSimulator {I:Type} (μ:Measure Config)(F:I→ℕ→Set Config)(ε:ℝ) where
  k:ℕ
  denominator:0<k
  Slot:Type
  finite:Fintype Slot
  pattern:Slot→WhitePattern
  accept:I→(Slot→Prop)→Prop
  mismatch:∀ᶠ n:ℕ in atTop,μ.real {ω|∃ i,¬(ω∈F i (k*n)↔accept i (fun j=>ω∈(pattern j).event n))}≤ε

theorem finite_simulator_vector {I:Type}[Fintype I](μ:Measure Config)[IsFiniteMeasure μ]
    (F:I→ℕ→Set Config){ε:ℝ}(ep:0<ε)
    (supply:∀i δ,0<δ→Nonempty (WhiteApproximant μ (F i) δ)):
    Nonempty (WhitePanelSimulator μ F ε):=by
  classical
  let δ:=ε/(4*((Fintype.card I:ℝ)+1))
  have dp:0<δ:=by unfold δ;positivity
  let A:=fun i=>Classical.choice (clean_white_simulator (Classical.choice (supply i δ dp)) dp)
  let _ (i:I):Fintype (A i).Slot:=(A i).finite
  obtain ⟨K,kp,s,sp,mag⟩:=finite_common_multiple (fun i=>(A i).k) (fun i=>(A i).denominator)
  let W:=fun p:Σi,(A i).Slot=>((A p.1).pattern p.2).atScale (sp p.1)
  let vote:=fun (i:I)(T:(Σi,(A i).Slot)→Prop)=>(A i).accept (fun j=>T ⟨i,j⟩)
  let wrong:=fun (n:ℕ)(i:I)=>{ω:Config|¬(ω∈F i (K*n) ↔ vote i (fun j=>ω∈(W j).event n))}
  have priced (i:I):∀ᶠ n:ℕ in atTop,μ.real (wrong n i)≤δ+δ:=by
    obtain ⟨N,ok⟩:=eventually_atTop.mp (A i).cost
    filter_upwards [eventually_ge_atTop N] with n big
    have old:=ok (s i*n) (big.trans (Nat.le_mul_of_pos_left n (sp i)))
    change μ.real {ω|¬(ω∈F i ((A i).k*(s i*n)) ↔ (A i).accept (fun j=>ω∈((A i).pattern j).event (s i*n)))}≤δ+δ at old
    have eq:wrong n i={ω|¬(ω∈F i ((A i).k*(s i*n)) ↔ (A i).accept (fun j=>ω∈((A i).pattern j).event (s i*n)))}:=by
      ext ω
      simp only [wrong,vote,W,WhitePattern.event_atScale,←Nat.mul_assoc,mag]
    rwa [eq]
  refine ⟨{
    k:=K
    denominator:=kp
    Slot:=Σi,(A i).Slot
    finite:=inferInstance
    pattern:=W
    accept:=vote
    mismatch:=?_}⟩
  filter_upwards [eventually_all.mpr priced] with n near
  have eq:{ω:Config|∃i,¬(ω∈F i (K*n)↔vote i (fun j=>ω∈(W j).event n))}=⋃i,wrong n i:=by ext;simp [wrong]
  rw [eq]
  have small:(Fintype.card I:ℝ)*(δ+δ)≤ε:=by
    have cl:0≤(Fintype.card I:ℝ):=by positivity
    have h:4*((Fintype.card I:ℝ)+1)*δ=ε:=by dsimp only [δ];field_simp
    nlinarith
  exact (measureReal_iUnion_fintype_le ..).trans ((Finset.sum_le_sum (s:=Finset.univ) (fun i _=>near i)).trans
    (by simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using small))

/-- The same error envelope controls all (possibly sample-dependent)
acceptance rules. Once the full vector is right the decision is right. -/
theorem WhitePanelSimulator.any_decision {I:Type}{μ:Measure Config}[IsFiniteMeasure μ]
    {F:I→ℕ→Set Config}{ε:ℝ}(S:WhitePanelSimulator μ F ε)
    (test:ℕ→Config→(I→Prop)→Prop):
    ∀ᶠ n:ℕ in atTop,μ.real {ω|¬(test n ω (fun i=>ω∈F i (S.k*n))↔
      test n ω (fun i=>S.accept i (fun j=>ω∈(S.pattern j).event n)))}≤ε:=by
  filter_upwards [S.mismatch] with n big
  apply (measureReal_mono (μ:=μ) _).trans big
  intro ω h
  by_contra same
  change ¬ ∃ i, ¬ (ω∈F i (S.k*n) ↔ S.accept i (fun j=>ω∈(S.pattern j).event n)) at same
  have eq:(fun i=>ω∈F i (S.k*n))=(fun i=>S.accept i (fun j=>ω∈(S.pattern j).event n)):=funext (fun i=>propext (not_not.mp (fun h=>same ⟨i,h⟩)))
  exact h (iff_of_eq (congrArg (test n ω) eq))

#print axioms finite_simulator_vector
#print axioms WhitePanelSimulator.any_decision
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
