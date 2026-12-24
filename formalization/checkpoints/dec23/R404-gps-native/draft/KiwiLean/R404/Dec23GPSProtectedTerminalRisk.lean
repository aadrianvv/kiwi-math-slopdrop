import KiwiLean.R404.Dec23GPSProtectedTerminals
import KiwiLean.R404.Dec23GPSAlternatingWindow

/-! Time-uniform arbitrary-k protected fusion events in the original path.
Even the number and geometry of the anchored connected terminal sets may be
selected from the realized configurations. There is a SINGLE union only
over possible changed sites in the finite successful frame, and the same
true unmarked angular-risk event as in the GPS quad cutoff bound. -/
noncomputable section
open Real Set Filter Metric MeasureTheory Function
open scoped ENNReal BigOperators Classical
namespace KiwiLean.R404.Triangular.GPSPlane
open GPSMarks GPSLocal GPSCutoff GPSNetwork.Overlap

def protectedFailure (W:Finset Site) (D:Set Site) (t:ℕ) (x y:Config):Prop:=
  ∃n:ℕ,∃_i:Fin n,∃A:Fin n→Set Site,
    (∀k,∃a∈A k,∃b∈A k,2*(t+1)<latticeDist a b) ∧
    (∀k,∀a∈A k,∀b∈A k,Walk ((openSites x∩openSites y)∩D) a b) ∧
    common (openSites y∩(W:Set Site)) A ∧ ¬common (openSites x∩D) A

def terminalAlarm (W:Finset Site) (D:Set Site) (t:ℕ) (T rate:ℝ) (hr:0≤rate) (keep:Config→Set Site):Set Marks:=
  {m|∃s∈Icc (-T) T,
    let a:=process rate hr m s
    let b:=signedCut rate hr keep m s
    protectedFailure W D t a b ∨ protectedFailure W D t b a}

theorem single_terminal_window_bill (W:Finset Site) (D:Set Site) (t:ℕ) (ht:2≤t)
    (room:∀x∈W,boxAround x (t+1)⊆D) (inside:(W:Set Site)⊆D) {T rate:ℝ} (hr:0≤rate) (hT:0≤T)
    (keep:Config→Set Site) (meas:∀i,MeasurableSet {w|i∈keep w}):
    let q:=activatedBias rate T hr hT
    markLaw.real (terminalAlarm W D t T rate hr keep)≤q.val*∑i:W,((siteLaw half).prod (siteLaw q)).real (angularRisk i t keep):=by
  let q:=activatedBias rate T hr hT
  let J (i:W):={p:Config×Config|p.2 i=true}∩angularRisk i t keep
  have mJ (i:W):MeasurableSet (J i):=by
    have k:MeasurableSet {p:Config×Config|p.2 i.val=true}:=by
      change MeasurableSet ((fun p:Config×Config=>p.2 i.val) ⁻¹' ({true}:Set Bool))
      exact ((measurable_pi_apply i.val).comp measurable_snd) (measurableSet_singleton true)
    exact k.inter (meas_angularRisk i.val t meas)
  have covers:terminalAlarm W D t T rate hr keep⊆markFrame q ⁻¹' ⋃i,J i:=by
    rintro m ⟨s,hs,alarm⟩
    let P:=markFrame q m
    let a:=process rate hr m s;let b:=signedCut rate hr keep m s
    obtain ⟨aa,bb,agree⟩:=signed_window_allowed hr hT keep m hs
    have H (x y:Config) (ax:allowed P.1 P.2 x) (ay:allowed P.1 P.2 y) (eq:EqOn x y (keep P.1))
        (failure:protectedFailure W D t x y):P∈⋃i,J i:=by
      obtain ⟨_,i0,A,wide,hold,yes,no⟩:=failure
      obtain ⟨i,ii,ne,w,mix,arms⟩:=protected_terminals i0 D W A ht room wide x y hold yes inside no
      have act:P.2 i=true:=by
        by_cases e:x i=P.1 i
        · exact ay i (fun j=>ne (e.trans j.symm))
        · exact ax i e
      refine mem_iUnion.mpr ⟨⟨i,ii⟩,act,fun k=>ne (eq k),w,fun j _ nd=>?_,arms⟩
      rcases mix j with e|e
      · exact ax j (fun v=>nd (e.trans v))
      · exact ay j (fun v=>nd (e.trans v))
    exact alarm.elim (H a b aa bb agree) (H b a bb aa agree.symm)
  refine (measureReal_mono (μ:=markLaw) covers).trans ?_
  rw [←map_measureReal_apply (frame_preserving q).measurable (MeasurableSet.iUnion mJ),(frame_preserving q).map_eq]
  refine (measureReal_iUnion_fintype_le J).trans_eq ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _=>single_angular_cost i.val t meas q

#print axioms single_terminal_window_bill
end KiwiLean.R404.Triangular.GPSPlane
