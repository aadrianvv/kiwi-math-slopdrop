import Mathlib

/-! P5d. The closed-cell functional on continuous paths.
A witness is a *single* assignment of times to the selected cells,
compared simultaneously at all ordered pairs. Adjacent cells can use
the same boundary time. Strict time inequalities would destroy closedness. -/
namespace KiwiLean.P5d
open Finset
open scoped Classical
noncomputable section

abbrev VectorD (d : ℕ) := Fin d → ℝ
abbrev WalkPath (d : ℕ) := C(↥unitInterval, VectorD d)

/-- Generic finite optimum over a set of indices, for use by both
discrete chains and continuous cell chains. -/
def optimum (s : Finset ℕ) (P : Finset ℕ → Prop) : ℕ :=
  (s.powerset.filter P).sup Finset.card

theorem le_optimum {s a : Finset ℕ} {P : Finset ℕ → Prop}
    (hs : a ⊆ s) (ha : P a) : a.card ≤ optimum s P :=
  Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr hs,ha⟩)

theorem optimum_attained (s : Finset ℕ) (P : Finset ℕ → Prop) (h : P ∅) :
    ∃ a : Finset ℕ, a ⊆ s ∧ P a ∧ a.card = optimum s P := by
  have hn : (s.powerset.filter P).Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),h⟩⟩
  obtain ⟨a,ha,he⟩ := Finset.exists_mem_eq_sup _ hn Finset.card
  exact ⟨a,mem_powerset.mp (mem_filter.mp ha).1,(mem_filter.mp ha).2,he.symm⟩

theorem optimum_le (s : Finset ℕ) (P : Finset ℕ → Prop) : optimum s P ≤ s.card := by
  apply Finset.sup_le_iff.mpr
  exact fun _ ha ↦ card_le_card (mem_powerset.mp (mem_filter.mp ha).1)

def cell (N i : ℕ) : Set (↥unitInterval) :=
  {u | (i:ℝ) ≤ (N:ℝ)*(u:ℝ) ∧ (N:ℝ)*(u:ℝ) ≤ (i:ℝ)+1}

theorem cell_closed (N i : ℕ) : IsClosed (cell N i) := by
  have h : Continuous (fun u : ↥unitInterval ↦ (N:ℝ)*(u:ℝ)) := by fun_prop
  exact (isClosed_le (continuous_const (y := (i:ℝ))) h).inter
    (isClosed_le h (continuous_const (y := (i:ℝ)+1)))

theorem cell_order {N i j : ℕ} {x y : ↥unitInterval} (hN : 0 < N)
    (hx : x ∈ cell N i) (hy : y ∈ cell N j) (hij : i < j) : x ≤ y := by
  have hh : (i:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast (show i+1 ≤ j from hij)
  change (x:ℝ) ≤ (y:ℝ)
  exact le_of_mul_le_mul_left (hx.2.trans (hh.trans hy.1)) (Nat.cast_pos.mpr hN : 0 < (N:ℝ))

variable {d N : ℕ}

/-- The values use product order. On selected cells time order follows
from cell_order; time equality is allowed. -/
def Tracks (N : ℕ) (f : WalkPath d) (s : Finset ℕ) (u : ℕ → ↥unitInterval) : Prop :=
  (∀ i ∈ s, u i ∈ cell N i) ∧
  ∀ i ∈ s, ∀ j ∈ s, i < j → f (u i) ≤ f (u j)

def Hits (N : ℕ) (f : WalkPath d) (s : Finset ℕ) := ∃ u, Tracks N f s u

def count (N : ℕ) (f : WalkPath d) := optimum (range N) (Hits N f)

def dyadic (m : ℕ) (f : WalkPath d) := count (2^m) f

theorem count_attained (N : ℕ) (f : WalkPath d) :
    ∃ s : Finset ℕ, s ⊆ range N ∧ Hits N f s ∧ s.card = count N f := by
  apply optimum_attained
  exact ⟨fun _ ↦ 0,by simp [Tracks]⟩

theorem count_le (N : ℕ) (f : WalkPath d) : count N f ≤ N :=
  (optimum_le _ _).trans_eq (card_range N)

theorem count_pos (hN : 0 < N) (f : WalkPath d) : 0 < count N f := by
  have hs : ({0} : Finset ℕ) ⊆ range N := singleton_subset_iff.mpr (mem_range.mpr hN)
  have hh : Hits N f {0} := ⟨fun _ ↦ 0,by simp [Tracks,cell]⟩
  exact (show 0 < ({0} : Finset ℕ).card by simp).trans_le (le_optimum hs hh)

@[simp] theorem dyadic_zero (f : WalkPath d) : dyadic 0 f = 1 := by
  rw [dyadic,pow_zero]
  exact (count_le 1 f).antisymm (count_pos one_pos f)

private theorem closed_all {X : Type} [TopologicalSpace X] {I : Sort*}
    {P : X → I → Prop} (h : ∀ i, IsClosed {x | P x i}) :
    IsClosed {x | ∀ i, P x i} := by
  rw [show {x | ∀ i, P x i} = ⋂ i, {x | P x i} by ext; simp]
  exact isClosed_iInter h

theorem tracks_closed (N : ℕ) (s : Finset ℕ) :
    IsClosed {p : WalkPath d × (ℕ → ↥unitInterval) | Tracks N p.1 s p.2} := by
  let X := WalkPath d × (ℕ → ↥unitInterval)
  have hu (i : ℕ) : Continuous (fun p : X ↦ p.2 i) :=
    (continuous_apply i).comp continuous_snd
  have hf (i : ℕ) : Continuous (fun p : X ↦ p.1 (p.2 i)) :=
    continuous_fst.eval (hu i)
  change IsClosed ({p : X | ∀ i ∈ s, p.2 i ∈ cell N i} ∩
    {p : X | ∀ i ∈ s, ∀ j ∈ s, i < j → p.1 (p.2 i) ≤ p.1 (p.2 j)})
  apply IsClosed.inter
  · exact closed_all (fun i ↦ closed_all (fun _ ↦ (cell_closed N i).preimage (hu i)))
  · apply closed_all
    intro i
    apply closed_all
    intro _
    apply closed_all
    intro j
    apply closed_all
    intro _
    apply closed_all
    intro _
    exact isClosed_le (hf i) (hf j)

/-- Project one compact witness space, not separate pairwise projections. -/
theorem hits_closed (N : ℕ) (s : Finset ℕ) :
    IsClosed {f : WalkPath d | Hits N f s} := by
  let T := {p : WalkPath d × (ℕ → ↥unitInterval) | Tracks N p.1 s p.2}
  have he : {f : WalkPath d | Hits N f s} = Prod.fst '' T := by
    ext f
    constructor
    · rintro ⟨u,hu⟩
      exact ⟨(f,u),hu,rfl⟩
    · rintro ⟨⟨g,u⟩,hu,rfl⟩
      exact ⟨u,hu⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace T (tracks_closed N s)

theorem count_closed (N r : ℕ) : IsClosed {f : WalkPath d | r ≤ count N f} := by
  let U := (range N).powerset.filter (fun s ↦ r ≤ s.card)
  have he : {f : WalkPath d | r ≤ count N f} =
      ⋃ s ∈ U, {f | Hits N f s} := by
    ext f
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,exists_prop]
    constructor
    · intro hr
      obtain ⟨s,hs,hh,he⟩ := count_attained N f
      exact ⟨s,mem_filter.mpr ⟨mem_powerset.mpr hs,he.symm ▸ hr⟩,hh⟩
    · rintro ⟨s,hs,hh⟩
      obtain ⟨hu,hr⟩ := mem_filter.mp hs
      exact hr.trans (le_optimum (mem_powerset.mp hu) hh)
  rw [he]
  exact isClosed_biUnion_finset (fun s _ ↦ hits_closed N s)

theorem count_usc (N : ℕ) : UpperSemicontinuous (count (d := d) N) :=
  upperSemicontinuous_iff_isClosed_preimage.mpr (fun r ↦ count_closed N r)

theorem count_measurable (N : ℕ) : Measurable (count (d := d) N) :=
  (count_usc N).measurable

#print axioms count_attained
#print axioms count_usc
#print axioms count_measurable
end
end KiwiLean.P5d
