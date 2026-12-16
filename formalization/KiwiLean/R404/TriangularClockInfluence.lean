import KiwiLean.R404.FiniteBernoulliSignedRusso
import KiwiLean.R404.TriangularClockBoxes

/-!
# Signed pivotal derivative for the literal two-and-two box test

The four paths need not alternate in cyclic order. This event is not
increasing and hence requires the signed finite Russo identity.
-/

namespace KiwiLean.R404.Triangular.Clock

open KiwiLean.R398.Arm Pivotal MeasureTheory Set Function
open scoped Classical
noncomputable section

def boxEvent (k : ℕ) : Set (boxAround 0 k → Bool) :=
  {a | FourBox (fillBits (boxAround 0 k) a) 0 k}

private def polynomial {α : Type*} [Fintype α] (S : Set (α → Bool)) (u : ℝ) : ℝ :=
  eventWeight (colorWeight u) S

private theorem polynomial_signed {α : Type*} [Fintype α] (S : Set (α → Bool)) (u : ℝ) :
    HasDerivAt (polynomial S)
      (∑ i, (polynomial (creates S i true) u - polynomial (creates S i false) u)) u :=
  hasDerivAt_eventWeight_signed S u

private theorem polynomial_eq {α : Type*} [Fintype α] (S : Set (α → Bool))
    (p : Icc (0:ℝ) 1) : polynomial S p = (finiteColorLaw p).real S :=
  (finiteColorLaw_real_as_weight p S).symm

def profile (k : ℕ) (u : ℝ) : ℝ :=
  letI : Fintype (boxAround 0 k) := (finite_boxAround 0 k).fintype
  polynomial (boxEvent k) u

/-- The site event after forcing the pivot in both directions. -/
def directed (x : Site) (k : ℕ) (b : Bool) : Set Config :=
  {ω | FourBox (update ω x b) 0 k ∧ ¬ FourBox (update ω x (!b)) 0 k}

def directedMass (p : Icc (0:ℝ) 1) (k : ℕ) : ℝ :=
  letI : Fintype (boxAround 0 k) := (finite_boxAround 0 k).fintype
  ∑ x : boxAround 0 k, ((siteLaw p).real (directed x k true) -
    (siteLaw p).real (directed x k false))

variable {k : ℕ} (p : Icc (0:ℝ) 1)

theorem read_boxEvent (ω : Config) :
    readColors (boxAround 0 k) ω ∈ boxEvent k ↔ FourBox ω 0 k := by
  change ω ∈ readColors (boxAround 0 k) ⁻¹' {a | fillBits (boxAround 0 k) a ∈
    {w | FourBox w 0 k}} ↔ _
  rw [← (reads_fourBox 0 k).preimage]
  rfl

theorem read_directed (i : boxAround 0 k) (b : Bool) :
    directed i k b = readColors (boxAround 0 k) ⁻¹' creates (boxEvent k) i b := by
  ext ω
  have up (D : DecidableEq (boxAround 0 k)) (c : Bool) :
      @Function.update _ (fun _ => Bool) D (readColors (boxAround 0 k) ω) i c =
      readColors (boxAround 0 k) (update ω i.val c) := by
    rw [readColors_update_site]
    exact congrArg (fun E => @Function.update _ (fun _ => Bool) E (readColors _ ω) i c)
      (Subsingleton.elim D _)
  simp only [directed,mem_ofPred_eq,mem_preimage,creates,up,read_boxEvent]

private theorem finite_weight (S : Set (boxAround 0 k → Bool)) :
    letI : Fintype (boxAround 0 k) := (finite_boxAround 0 k).fintype
    (siteLaw p).real (readColors (boxAround 0 k) ⁻¹' S) =
      polynomial S p := by
  let _ : Fintype (boxAround 0 k) := (finite_boxAround 0 k).fintype
  rw [polynomial_eq,
    ← map_measureReal_apply (measurePreserving_readColors _ p).measurable
      (Set.to_countable _).measurableSet,(measurePreserving_readColors _ p).map_eq]
  rfl

theorem profile_eq (k : ℕ) : profile k p = boxMass p k := by
  unfold profile boxMass
  rw [(reads_fourBox 0 k).preimage]
  exact (finite_weight p (boxEvent k)).symm

theorem profile_diff (k : ℕ) : Differentiable ℝ (profile k) := by
  let _ : Fintype (boxAround 0 k) := (finite_boxAround 0 k).fintype
  exact fun u => (polynomial_signed (boxEvent k) u).differentiableAt

theorem profile_russo (k : ℕ) : HasDerivAt (profile k) (directedMass p k) (p:ℝ) := by
  let _ : Fintype (boxAround 0 k) := (finite_boxAround 0 k).fintype
  have H := polynomial_signed (boxEvent k) (p:ℝ)
  convert H using 1
  · rfl
  unfold directedMass
  apply Finset.sum_congr rfl
  intro i _
  rw [read_directed,read_directed,finite_weight,finite_weight]

theorem box_reflect (k : ℕ) : boxMass (unitInterval.symm p) k = boxMass p k := by
  refine le_antisymm (four_flip_prob p 0 k) ?_
  have h := four_flip_prob (unitInterval.symm p) 0 k
  rw [dual_dual] at h
  exact h

#print axioms profile_russo
#print axioms box_reflect

end
end KiwiLean.R404.Triangular.Clock
