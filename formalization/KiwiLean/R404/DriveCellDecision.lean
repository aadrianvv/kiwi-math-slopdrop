import KiwiLean.R404.DriveCellLaw

/-! A Boolean decision based on finitely many readings has a limit
whenever the prices of their positive intersections converge. Both
the events and the probability law can vary with the lattice mesh. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Seam
open GPSPlane.Cutoff.Moment.Banks GPSPlane.Cutoff.Moment.Banks.Exact RimRead

namespace Mosaic

local notation "crit" => siteLaw critical

variable {ι : Type} {n : ℕ} {D P Q : Rect} {c x y z : Site} {ω ν : Config} {b : Bool}

namespace Decision

variable {Ω : Type} [MeasurableSpace Ω] {μ : ℕ → Measure Ω}
    [∀ n, IsProbabilityMeasure (μ n)] {E : ℕ → ι → Set Ω}


def positive (E : ℕ → ι → Set Ω) (n : ℕ) (s : Finset ι) :=
  {ω | ∀ i ∈ s, ω ∈ E n i}

def bits (E : ℕ → ι → Set Ω) (n : ℕ) (ω : Ω) : ι → Bool :=
  fun i => decide (ω ∈ E n i)

def matchesOn (E : ℕ → ι → Set Ω) (n : ℕ) (s : Finset ι) (u : ι → Bool) :=
  {ω | ∀ i ∈ s, bits E n ω i = u i}

def Priced (μ : ℕ → Measure Ω) (E : ℕ → ι → Set Ω) :=
  ∀ s : Finset ι, ∃ p, Tendsto (fun n => (μ n).real (positive E n s)) atTop (𝓝 p)

theorem Priced.partial (law : Priced μ E) (me : ∀ n i, MeasurableSet (E n i))
    (u : ι → Bool) (s t : Finset ι) :
    ∃ p, Tendsto (fun n => (μ n).real (positive E n t ∩ matchesOn E n s u)) atTop (𝓝 p) := by
  induction s using Finset.induction_on generalizing t with
  | empty => simpa [matchesOn] using law t
  | @insert i s _ ih =>
    obtain ⟨a,yes⟩ := ih (insert i t)
    let W := fun n => positive E n t ∩ matchesOn E n s u
    have eq (n) : positive E n (insert i t) ∩ matchesOn E n s u = W n ∩ E n i := by
      ext ω
      simp only [W,positive,mem_ofPred_eq,mem_inter_iff,Finset.forall_mem_insert]
      tauto
    cases b : u i
    · obtain ⟨r,old⟩ := ih t
      refine ⟨r-a,(old.sub yes).congr ?_⟩
      intro n
      have sub : positive E n t ∩ matchesOn E n (insert i s) u = W n \ E n i := by
        ext ω
        simp only [W,matchesOn,mem_ofPred_eq,Finset.forall_mem_insert,b,bits,mem_inter_iff,
          decide_eq_false_iff_not,Set.mem_sdiff]
        tauto
      rw [sub,eq]
      exact sub_eq_of_eq_add (measureReal_sdiff_add_inter (μ:=μ n) (s:=W n) (me n i)).symm
    refine ⟨a,yes.congr ?_⟩
    intro n
    rw [eq]
    congr 1
    ext ω
    simp only [W,matchesOn,mem_ofPred_eq,Finset.forall_mem_insert,b,bits,mem_inter_iff,
      decide_eq_true_eq]
    tauto

theorem Priced.atom [Fintype ι] (law : Priced μ E) (me : ∀ n i, MeasurableSet (E n i))
    (u : ι → Bool) :
    ∃ p, Tendsto (fun n => (μ n).real {ω | bits E n ω = u}) atTop (𝓝 p) := by
  obtain ⟨p,h⟩ := law.partial me u Finset.univ ∅
  refine ⟨p,h.congr ?_⟩
  intro n
  congr 1
  ext ω
  simp [positive,matchesOn,funext_iff]

#print axioms Priced.atom

end Decision

end Mosaic

end
end KiwiLean.R404.Triangular.Drive
