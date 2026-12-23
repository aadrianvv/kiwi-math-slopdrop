import KiwiLean.R404.Dec23GPSCircuitTerminals
import KiwiLean.R404.Dec23GPSProtectedTerminalRisk
import KiwiLean.R404.TriangularAnnularTrialsHarris

/-! A single spatial bill for the entire signed, original, common-uniform
percolation trajectory, of any finite number of tagged macroscopic boxes.
High and low events retain a buffer between the observation frames, the
apertures and the next arm scale. The displayed circuit-failure event is
at the LOWEST signed bias, and the bound uses genuine independent annuli. -/
noncomputable section
open Real Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Classical
namespace KiwiLean.R404.Triangular.GPSPlane
open GPSLocal GPSNetwork.Overlap GPSMarks

def apertureFailure {n:ℕ} (W:Finset Site) (D:Set Site) (c:Fin n→Site) (s b:ℕ) (u v:Config):Prop:=
  common (openSites v∩(W:Set Site)) (fun i=>boxAround (c i) s) ∧
  ¬common (openSites u∩D) (fun i=>boxAround (c i) b)

def apertureAlarm {n:ℕ} (W:Finset Site) (D:Set Site) (c:Fin n→Site) (s b:ℕ)
    (T rate:ℝ) (hr:0≤rate) (keep:Config→Set Site):Set Marks:=
  {m|∃t∈Icc (-T) T,
    let a:=process rate hr m t
    let d:=signedCut rate hr keep m t
    apertureFailure W D c s b a d ∨ apertureFailure W D c s b d a}

theorem least_open {r T:ℝ} (hr:0≤r) (hT:0≤T) (keep:Config→Set Site) (m:Marks) {t:ℝ}
    (ht:-T≤t):openSites (process r hr m (-T))⊆openSites (process r hr m t)∩openSites (signedCut r hr keep m t):=by
  intro x hx
  have a:=process_monotone hr m ht x hx
  have b:=process_monotone hr m (neg_nonpos.mpr hT) x hx
  rw [process,biasAt_zero] at b
  refine ⟨a,?_⟩
  change (if x∈keep (splitField m).1 then process r hr m t x else (splitField m).1 x)=true
  split_ifs
  · exact a
  · exact b

theorem protected_box_bill {n:ℕ} (i0:Fin n) (W:Finset Site) (D:Set Site) (c:Fin n→Site)
    (a b t N:ℕ) (ht:2≤t) (frame:∀z∈W,boxAround z (t+1)⊆D) (wd:(W:Set Site)⊆D)
    (room:∀i,boxAround (c i) b⊆D)
    (apart:∀i,∃j,b+a/4<latticeDist (c i) (c j))
    (deep:20≤a) (span:4*(t+1)<a/4) (bounded:∀k:Fin N,annularTrialScale a k.val≤b)
    {T rate β:ℝ} (hr:0≤rate) (hT:0≤T) (β1:β≤1)
    (keep:Config→Set Site) (meas:∀i,MeasurableSet {w|i∈keep w})
    (rsw:∀i (k:Fin N),β≤(siteLaw (biasAt rate hr (-T))).real (openSurroundingCircuit (c i) (annularTrialScale a k))):
    let q:=activatedBias rate T hr hT
    markLaw.real (apertureAlarm W D c (a/4) b T rate hr keep)≤
      q.val*∑z:W,((siteLaw half).prod (siteLaw q)).real (angularRisk z t keep)+n*(1-β)^N:=by
  let q:=activatedBias rate T hr hT
  let f:=process rate hr · (-T)
  let absent:=fun i:Fin n=>f ⁻¹' (anyAnnularTrial (c i) a N)ᶜ
  have sub:apertureAlarm W D c (a/4) b T rate hr keep⊆terminalAlarm W D t T rate hr keep ∪ ⋃i,absent i:=by
    rintro m ⟨v,hv,alarm⟩
    by_cases missing:m∈⋃i,absent i
    · exact Or.inr missing
    have trials (i:Fin n):∃k:Fin N,∃C:AnnularCandidate (c i) (annularTrialScale a k.val),C.boundary⊆openSites (f m):=by
      have ok:f m∈anyAnnularTrial (c i) a N:=by by_contra h;exact missing (mem_iUnion.mpr ⟨i,h⟩)
      simpa only [anyAnnularTrial,mem_iUnion,openSurroundingCircuit,mem_setOf_eq] using ok
    choose k C op using trials
    have base(i:Fin n):a≤annularTrialScale a (k i):=by
      have H:=annularTrialScale_mono a (Nat.zero_le (k i).val);simpa [annularTrialScale] using H
    have within(i:Fin n):boxAround (c i) (a/4)⊆(C i).inside:=
      fun z hz=>(C i).inner_box_inside (deep.trans (base i)) (show latticeDist (c i) z≤_ from le_trans hz (Nat.div_le_div_right (base i)))
    have rims(i:Fin n):(C i).boundary⊆boxAround (c i) b:=fun _ hz=>((C i).boundary_subset_box hz).trans (bounded _)
    have dis(i:Fin n):∃j,Disjoint (boxAround (c j) (a/4)) (C i).inside:=by
      obtain ⟨j,hj⟩:=apart i;refine ⟨j,disjoint_left.mpr ?_⟩
      intro z hz zz
      have h:latticeDist (c i) z≤b:=((C i).inside_subset_box zz).trans (bounded _)
      have h':latticeDist z (c j)≤a/4:=by rw [latticeDist_comm];exact hz
      exact hj.not_ge ((latticeDist_triangle _ z _).trans (Nat.add_le_add h h'))
    have protect (x y:Config) (both:openSites (f m)⊆openSites x∩openSites y)
        (bad:apertureFailure W D c (a/4) b x y):protectedFailure W D t x y:=by
      refine ⟨n,i0,fun i=>(C i).boundary,fun i=>(C i).wide (deep.trans (base i)) (span.trans_le (Nat.div_le_div_right (base i))),?_,
        anchors C within dis bad.1,fun H=>bad.2 (looser_targets rims H)⟩
      intro i u hu w hw
      exact ((C i).val.walk_vertices hu hw).mono (fun z hz=>⟨both (op i hz),room i (rims i hz)⟩)
    have both:=least_open hr hT keep m hv.1
    exact Or.inl ⟨v,hv,alarm.elim (fun h=>Or.inl (protect _ _ both h))
      (fun h=>Or.inr (protect _ _ (fun z hz=>⟨(both hz).2,(both hz).1⟩) h))⟩
  have fail(i:Fin n):markLaw.real (absent i)≤(1-β)^N:=by
    have me:MeasurableSet (anyAnnularTrial (c i) a N):=(readsColors_anyAnnularTrial _ _ _).measurableSet (finite_allTrialBits _ _ _)
    exact ((measurePreserving_configuration (biasAt rate hr (-T))).measureReal_preimage me.compl.nullMeasurableSet).le.trans
      (measureReal_noAnnularTrial_le _ _ (by omega) β1 (rsw i))
  refine ((measureReal_mono sub).trans (measureReal_union_le _ _)).trans (add_le_add
    (single_terminal_window_bill W D t ht frame wd hr hT keep meas) ((measureReal_iUnion_fintype_le absent).trans ?_))
  exact (Finset.sum_le_sum (fun i _=>fail i)).trans_eq (by simp)

#print axioms least_open
#print axioms protected_box_bill
end KiwiLean.R404.Triangular.GPSPlane
