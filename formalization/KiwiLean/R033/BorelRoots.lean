import KiwiLean.R033.DegreeDrop
import Mathlib.Topology.Maps.Proper.Basic
/-! Root avoidance is Borel in the actual finite coefficient vector without
assuming a density. We project the zero set over compact test intervals. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set Finset MeasureTheory Polynomial

def compactRoots (m d : ℕ) : Set (ℕ → ℝ) :=
  {u | ∃ x ∈ Icc (-(m:ℝ)) m, (kac d u).eval x=0}

theorem compactRoots_closed (m d : ℕ) : IsClosed (compactRoots m d) := by
  let I := Icc (-(m:ℝ)) m
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let F : ((ℕ → ℝ) × I) → ℝ := fun z=>∑ i∈range d,z.1 i * ((z.2:ℝ)^i)
  have hc : Continuous F := by dsimp [F];fun_prop
  have E : compactRoots m d = Prod.fst '' (F ⁻¹' ({0}:Set ℝ)) := by
    ext u;constructor
    · rintro ⟨x,hx,zero⟩
      exact ⟨(u,⟨x,hx⟩),by simpa [F,kac_eval] using zero,rfl⟩
    · rintro ⟨⟨w,⟨x,hx⟩⟩,he,rfl⟩
      exact ⟨x,hx,by simpa [F,kac_eval] using he⟩
  rw [E]
  exact isClosedMap_fst_of_compactSpace _ (isClosed_singleton.preimage hc)

theorem avoid_borel (d : ℕ) : MeasurableSet {u : ℕ → ℝ | Avoid (kac d u)} := by
  have e : {u : ℕ → ℝ | Avoid (kac d u)} = (⋃ m:ℕ,compactRoots m d)ᶜ := by
    ext u;constructor
    · intro yes bad
      obtain ⟨m,⟨x,_,hx⟩⟩:=mem_iUnion.mp bad
      exact yes x hx
    · intro outside x zero
      obtain ⟨m,hm⟩:=exists_nat_ge |x|
      exact outside (mem_iUnion.mpr ⟨m,x,abs_le.mp hm,zero⟩)
  rw [e]
  exact (MeasurableSet.iUnion (fun m=>(compactRoots_closed m d).measurableSet)).compl

theorem measurable_avoid {Ω : Type*} [MeasurableSpace Ω] {a : ℕ → Ω → ℝ}
    (ma : ∀ i, Measurable (a i)) (d : ℕ) :
    MeasurableSet {ω | Avoid (kac d (fun i=>a i ω))} :=
  (Measurable.of_eval ma) (avoid_borel d)

#print axioms compactRoots_closed
#print axioms measurable_avoid
end KiwiLean.R033
