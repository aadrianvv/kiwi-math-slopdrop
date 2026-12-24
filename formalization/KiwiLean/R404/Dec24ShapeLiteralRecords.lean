import KiwiLean.R404.Dec24ShapeTupleFourier
import KiwiLean.R404.TriangularTerminalRecords

/-! R404 / K1613, the actual short and terminal shell records.
No new spatial-independence or marked-event price is required: the only
phase inputs are the ordinary wired laws of the original active circuits.
The unmarked record and its original count are identical for every tuple. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Function
open scoped ENNReal Classical ProbabilityTheory BigOperators

namespace KiwiLean.R404.Triangular.ReservoirExploration
variable {M : Type*} {r : ℕ} (X : ReservoirExploration r M)

theorem terminal_tuple_fourier (hr : 0 < r) (p : Set.Icc (0:ℝ) 1) (k : X.TerminalCode)
    {m : ℕ} (x : Fin m → Site) (θ : ℝ) {a : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1)
    (gap : ∀ i ∈ k.2.1, ‖∫ z, latticePhase θ ((X.terminalLayout k).wiredMass i z)
      ∂(X.terminalLayout k).interiorLaw i p‖ ≤ a) :
    ‖∫ ω in X.terminalRecord k ∩ jointOrigin x, latticePhase θ (clusterVolume ω).toNat ∂siteLaw p‖
      ≤ (siteLaw p).real (X.terminalRecord k ∩ jointOrigin x) * a^(k.2.1.card-m) := by
  apply (X.terminalLayout k).marked_tuple_phase_bound p (X.measurable_terminalRecord k)
    (fun _ hw _ he => X.terminalRecord_of_agrees hr hw he) _ _ k.2.1 _
    (fun i _ => X.finite_interior k.1 i) x θ a0 a1 gap
  · intro ω hw
    change (X.layout k.1).BoundariesOpen ω
    rw [← hw.1]
    exact X.opened ω
  · intro ω hw
    exact Set.encard_ne_top_iff.mp ((finite_radius_iff_finite_volume ω).mp hw.2.1.2)
  · intro ω hw i hi
    rw [← hw.2.2.1] at hi
    exact (Finset.mem_filter.mp hi).2

def shortAttached (k : X.Code) : Finset (Fin (X.size k.1)) :=
  Finset.univ.filter ((X.layoutOf k).LocalAttached (2*r) (X.complete k))

theorem record_stable_full {k : X.Code} {ω ω' : Config} (hw : ω ∈ X.record k)
    (he : Set.EqOn ω ω' (X.layoutOf k).exterior) : ω' ∈ X.record k := by
  have h := X.valid_and_agrees_of_mem hw
  change ω' ∈ (if X.Valid k then {ω'' | X.localRead k ω'' = k.2} else ∅)
  rw [ite_eq_left h.1]
  apply X.localRead_eq_iff_agrees.mpr
  intro z hz
  exact (he hz.1).symm.trans (h.2 hz)

theorem short_tuple_fourier (hr : 0 < r) (p : Set.Icc (0:ℝ) 1) (k : X.Code)
    {m : ℕ} (x : Fin m → Site) (θ : ℝ) {a : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1)
    (gap : ∀ i ∈ X.shortAttached k, ‖∫ z, latticePhase θ ((X.layoutOf k).wiredMass i z)
      ∂(X.layoutOf k).interiorLaw i p‖ ≤ a) :
    ‖∫ ω in X.record k ∩ jointOrigin x, latticePhase θ (clusterVolume ω).toNat ∂siteLaw p‖
      ≤ (siteLaw p).real (X.record k ∩ jointOrigin x) * a^((X.shortAttached k).card-m) := by
  apply (X.layoutOf k).marked_tuple_phase_bound p (X.measurable_record k)
    (fun _ hw _ he => X.record_stable_full hw he) _ _ (X.shortAttached k) _
    (fun i _ => X.finite_interior k.1 i) x θ a0 a1 gap
  · intro ω hw
    change (X.layout k.1).BoundariesOpen ω
    rw [← X.select_of_mem hw]
    exact X.opened ω
  · intro ω hw
    exact Set.encard_ne_top_iff.mp ((finite_radius_iff_finite_volume ω).mp
      (ne_top_of_lt ((X.shell_of_mem hr hw).2.trans_le le_top)))
  · intro ω hw i hi
    have hi' : (X.layoutOf k).LocalAttached (2*r) (X.complete k) i :=
      (Finset.mem_filter.mp hi).2
    obtain ⟨z,hz,hwz⟩ := hi'
    have hc := (X.layoutOf k).localExteriorCluster_eq_of_agrees (X.valid_and_agrees_of_mem hw).2
    rw [← hc] at hwz
    exact ⟨z,hz,(show Walk ((X.layoutOf k).localSites (2*r) ω) 0 z from hwz).mono inter_subset_left⟩

#print axioms terminal_tuple_fourier
#print axioms short_tuple_fourier
end KiwiLean.R404.Triangular.ReservoirExploration
