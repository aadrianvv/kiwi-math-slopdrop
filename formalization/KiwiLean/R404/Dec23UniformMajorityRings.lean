import KiwiLean.R404.Dec23ReflectedCircuits
import KiwiLean.R404.Dec23RecordRings
import KiwiLean.R404.TriangularArmGluing
/-! Honest disjoint annular sealing trials on the original lattice,
uniform in EVERY Bernoulli parameter: choose the majority colour, use
critical RSW only for an open ring, and reflect exactly in the other case.
No nearcritical bound, one-arm prior, or infinite-cluster information. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PeriodicPlateau
open Set MeasureTheory Pivotal RectPivotal RecordCross KiwiLean.R398.Arm
open scoped ENNReal Classical BigOperators

def sameColourRim (c:Site)(t:ℕ):Set Config:=openSurroundingCircuit c t∪closedShortcutCircuit c t

theorem same_rim_reads (c:Site)(t:ℕ):ReadsColors (circuitTestBand c t) (sameColourRim c t):=by
  intro w v eq
  have op:=readsColors_openSurroundingCircuit c t eq
  have dual:Set.EqOn (KiwiLean.R398.flipColors w) (KiwiLean.R398.flipColors v) (circuitTestBand c t):=fun _ h=>congrArg Bool.not (eq h)
  have cl:w∈closedShortcutCircuit c t ↔ v∈closedShortcutCircuit c t:=by
    rw [closedCircuit_eq_pullback]
    exact readsColors_openSurroundingCircuit c t dual
  exact or_congr op cl

theorem uniform_ring_mass : ∃q:ℝ,0<q ∧ q≤1 ∧ ∀p:Set.Icc (0:ℝ) 1,∀c:Site,∀t:ℕ,20≤t→q≤(siteLaw p).real (sameColourRim c t):=by
  obtain ⟨q,qp,rsw⟩:=critical_record_rings
  refine ⟨q,qp,(rsw 0 20 le_rfl).trans measureReal_le_one,?_⟩
  intro p c t wide
  have fair:q≤(siteLaw critical).real (openSurroundingCircuit c t):=rsw c t wide
  have read:Pivotal.ReadsSites (circuitTestBand c t) (openSurroundingCircuit c t):=fun _ _ he=>readsColors_openSurroundingCircuit c t (fun x hx=>he x hx)
  have comp(u:Set.Icc (0:ℝ) 1)(hi:(critical:ℝ)≤u):q≤(siteLaw u).real (openSurroundingCircuit c t):=
    fair.trans (read.mono_prob (finite_circuitTestBand c t) (openSurroundingCircuit_increasing c t) hi)
  by_cases yes:(critical:ℝ)≤p
  · exact (comp p yes).trans (measureReal_mono (subset_union_left:(openSurroundingCircuit c t)⊆sameColourRim c t) (measure_ne_top _ _))
  · have other:(critical:ℝ)≤unitInterval.symm p:=by
      change 1/2≤1-(p:ℝ)
      change ¬(1/2:ℝ)≤p at yes
      linarith
    have low:q≤(siteLaw p).real (closedShortcutCircuit c t):=by
      rw [measureReal_closedCircuit];exact comp _ other
    exact low.trans (measureReal_mono (subset_union_right:closedShortcutCircuit c t⊆sameColourRim c t) (measure_ne_top _ _))

def noRing (c:Site)(t n:ℕ):Set Config:=⋂i:Fin n,(sameColourRim c (annularTrialScale t i.val))ᶜ

theorem failure_reads (c:Site)(t n:ℕ):Pivotal.ReadsSites (allTrialBits c t n) (noRing c t n):=by
  intro w v agree
  have one(i:Fin n):w∈(sameColourRim c (annularTrialScale t i.val))ᶜ ↔ v∈(sameColourRim c (annularTrialScale t i.val))ᶜ:=
    (same_rim_reads c _).compl (fun x hx=>agree x (mem_iUnion.mpr ⟨i,hx⟩))
  simp only [noRing,mem_iInter,one]

theorem uniform_many_rings : ∃q:ℝ,0<q ∧ q≤1 ∧ ∀p:Set.Icc (0:ℝ) 1,∀c:Site,∀t n:ℕ,20≤t→
    (siteLaw p).real (noRing c t n)≤(1-q)^n:=by
  obtain ⟨q,qp,q1,mass⟩:=uniform_ring_mass
  refine ⟨q,qp,q1,?_⟩
  intro p c t n wid
  let S(i:Fin n):=circuitTestBand c (annularTrialScale t i.val)
  let rim (i:Fin n):=sameColourRim c (annularTrialScale t i.val)
  have off(i j:Fin n)(ne:i≠j):Disjoint (S i) (S j):=annularTrialBands_disjoint c (by omega:0<t) (fun e=>ne (Fin.ext e))
  have eq: (siteLaw p).real (noRing c t n)=∏i:Fin n,(siteLaw p).real (rim i)ᶜ:=
    siteLaw_iInter_eq_prod_of_disjoint_support p S off (fun _=>finite_circuitTestBand _ _) (fun i=>(rim i)ᶜ) (fun _=>(same_rim_reads _ _).compl)
  rw [eq]
  calc _≤∏_i:Fin n,(1-q):=by
         apply Finset.prod_le_prod₀ (fun _ _=>measureReal_nonneg)
         intro i _hi
         have scaled:t≤annularTrialScale t i.val:=Nat.le_mul_of_pos_right _ (by positivity)
         have price:=mass p c _ (wid.trans scaled)
         rw [measureReal_compl ((same_rim_reads _ _).measurableSet (finite_circuitTestBand _ _)),probReal_univ]
         linarith only [price]
       _=_:=by simp

#print axioms uniform_ring_mass
#print axioms uniform_many_rings
end KiwiLean.R404.Triangular.PeriodicPlateau