import KiwiLean.R007.UnimodularReserve
import KiwiLean.R007.PairedChargeBridge
/-! A reserve selected from the actual physical Durfee letters, not
an auxiliary independent copy. Any injectively selected row sites in
two possibly unequal physical wings split into a signed profile and
a fresh minimum field. The latter is independent of every unused
letter as well as of the signed profile. This may be performed in
both pairs of wings simultaneously. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

abbrev OffSites {r d:ℕ} (e:Fin r ↪ Fin d):={j:Fin d // j∉Set.range e}
def outsideLaw {r d:ℕ} (q:Tilt) (e:Fin r ↪ Fin d):Measure (OffSites e→ℕ):=by
  classical
  exact Measure.pi fun j:OffSites e=>geometricMeasure (geomSuccess q j.val.val)
instance {r d:ℕ} (q:Tilt) (e:Fin r ↪ Fin d):IsProbabilityMeasure (outsideLaw q e):=by
  classical
  unfold outsideLaw
  infer_instance
def insideLaw {r d:ℕ} (q:Tilt) (e:Fin r ↪ Fin d):Measure (Fin r→ℕ):=
  Measure.pi fun i=>geometricMeasure (geomSuccess q (e i).val)
instance {r d:ℕ} (q:Tilt) (e:Fin r ↪ Fin d):IsProbabilityMeasure (insideLaw q e):=by
  unfold insideLaw
  infer_instance

/-- All selected physical sites (in user-specified order) and the
unselected physical configuration have their product laws. -/
theorem restrict_actual_wing {r d:ℕ} (q:Tilt) (e:Fin r ↪ Fin d):
    MeasurePreserving (fun x:Fin d→ℕ=>((fun i:Fin r=>x (e i)),fun j:OffSites e=>x j.val))
      (wingLaw q d) ((insideLaw q e).prod (outsideLaw q e)) := by
  classical
  letI : Fintype (Set.range e):=Subtype.fintype (fun i:Fin d=>i∈Set.range e)
  let en:=Equiv.ofInjective e e.injective
  let μ(i:Fin d):Measure ℕ:=geometricMeasure (geomSuccess q i.val)
  have E:=measurePreserving_piCongrLeft (fun i:Set.range e=>μ i.val) en
  have F:=measurePreserving_piEquivPiSubtypeProd μ (fun j=>j∈Set.range e)
  exact (E.symm.prod (MeasurePreserving.id _)).comp F

def selectedContrastLaw {r d f:ℕ} (q:Tilt) (e:Fin r ↪ Fin d) (b:Fin r ↪ Fin f):Measure (Fin r→ℤ):=
  Measure.pi fun i=>skewLaw (geomSuccess q (e i).val) (geomSuccess q (b i).val)
def selectedMinLaw {r d f:ℕ} (q:Tilt) (e:Fin r ↪ Fin d) (b:Fin r ↪ Fin f):Measure (Fin r→ℕ):=
  Measure.pi fun i=>geometricMeasure (skewSuccess (geomSuccess q (e i).val) (geomSuccess q (b i).val))
instance {r d f:ℕ} (q:Tilt) (e:Fin r ↪ Fin d) (b:Fin r ↪ Fin f):IsProbabilityMeasure (selectedContrastLaw q e b):=by
  have (i:Fin r):IsProbabilityMeasure (skewLaw (geomSuccess q (e i).val) (geomSuccess q (b i).val)):=
    skewLaw_prob (geomSuccess_ne_zero q _) (geomSuccess_ne_zero q _)
  unfold selectedContrastLaw
  infer_instance
instance {r d f:ℕ} (q:Tilt) (e:Fin r ↪ Fin d) (b:Fin r ↪ Fin f):IsProbabilityMeasure (selectedMinLaw q e b):=by
  unfold selectedMinLaw
  infer_instance
def residueLaw {r d f:ℕ} (q:Tilt) (e:Fin r ↪ Fin d) (b:Fin r ↪ Fin f):=
  ((outsideLaw q e).prod (outsideLaw q b)).prod (selectedContrastLaw q e b)
instance {r d f:ℕ} (q:Tilt) (e:Fin r ↪ Fin d) (b:Fin r ↪ Fin f):IsProbabilityMeasure (residueLaw q e b):=by
  unfold residueLaw
  infer_instance

def peelWingPair {r d f:ℕ} (e:Fin r ↪ Fin d) (b:Fin r ↪ Fin f)
    (v:(Fin d→ℕ)×(Fin f→ℕ)):=
   ((((fun i:OffSites e=>v.1 i.val),(fun j:OffSites b=>v.2 j.val)),
     fun i:Fin r=>(v.1 (e i):ℤ)-(v.2 (b i):ℤ)),
     fun i:Fin r=>min (v.1 (e i)) (v.2 (b i)))

theorem independent_physical_minima {r d f:ℕ} (q:Tilt) (e:Fin r ↪ Fin d) (b:Fin r ↪ Fin f):
    MeasurePreserving (peelWingPair e b) ((wingLaw q d).prod (wingLaw q f))
      ((residueLaw q e b).prod (selectedMinLaw q e b)) := by
  classical
  let I:=insideLaw q e;let J:=insideLaw q b
  let O:=(outsideLaw q e).prod (outsideLaw q b)
  let D:=selectedContrastLaw q e b;let L:=selectedMinLaw q e b
  have A:=(restrict_actual_wing q e).prod (restrict_actual_wing q b)
  have B:=regroup_law I (outsideLaw q e) J (outsideLaw q b)
  have C:MeasurePreserving (@splitRows r) (I.prod J) (D.prod L):=
    skew_row_independence _ _ (fun i=>geomSuccess_ne_zero q _) (fun i=>geomSuccess_ne_zero q _)
  have S:MeasurePreserving Prod.swap ((D.prod L).prod O) (O.prod (D.prod L)):=Measure.measurePreserving_swap
  exact (measurePreserving_prodAssoc O D L).symm.comp (S.comp ((C.prod (MeasurePreserving.id O)).comp (B.comp A)))

/-- Both independent lattice reserves are extracted from two genuine
Boltzmann partitions simultaneously. The complete residual still
contains every other physical coordinate, as well as each selection's
signed difference. Thus a test of the residual is not being assumed
independent after either of the two integer sizes is fixed. -/
theorem independent_physical_reserves {r s d f:ℕ} (q:Tilt) (e:Fin r ↪ Fin d) (b:Fin r ↪ Fin f)
    (g:Fin s ↪ Fin d) (h:Fin s ↪ Fin f):
    MeasurePreserving (fun v:ArrayPair d × ArrayPair f=>
        let row:=peelWingPair e b (v.1.1,v.2.1)
        let col:=peelWingPair g h (v.1.2,v.2.2)
        ((row.1,col.1),(row.2,col.2)))
      ((pairLaw q d).prod (pairLaw q f))
      (((residueLaw q e b).prod (residueLaw q g h)).prod
        ((selectedMinLaw q e b).prod (selectedMinLaw q g h))) := by
  have A:=regroup_law (wingLaw q d) (wingLaw q d) (wingLaw q f) (wingLaw q f)
  have B:=(independent_physical_minima q e b).prod (independent_physical_minima q g h)
  exact (regroup_law (residueLaw q e b) (selectedMinLaw q e b)
    (residueLaw q g h) (selectedMinLaw q g h)).comp (B.comp A)

#print axioms independent_physical_minima
#print axioms independent_physical_reserves
end KiwiLean.R007.BlockFourier
