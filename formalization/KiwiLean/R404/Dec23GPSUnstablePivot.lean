import KiwiLean.R404.FiniteBernoulliRusso
import Mathlib.Probability.Independence.InfinitePi

/-! Discrete stability of arbitrary near-critical cutoffs, before using any
arm estimates (the deterministic exposure in GPS orders the omitted sites).
If two configurations agree on all retained sites and can only differ
from a common critical environment on the activated set, discrepancy of
an arbitrary finite event forces an omitted activated site to be pivotal
in an allowed intermediate configuration. Crucially the possible-pivotal
event at i does *not* inspect its own activation bit, permitting the exact
rare-mark factor q. No monotonicity of the event or of the two states is
assumed. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators Classical
namespace KiwiLean.R404.GPSCutoff
variable {I : Type*}

def mixture (T : Finset I) (x y : I → Bool) (i : I) := if i∈T then y i else x i
theorem mixture_insert (T : Finset I) (x y : I → Bool) (i : I) :
    mixture (insert i T) x y = Function.update (mixture T x y) i (y i) := by
  funext j
  by_cases e : j=i
  · subst j;simp [mixture]
  · simp [mixture,e]

theorem intermediate_flip (E : Set (I → Bool)) (T : Finset I) (x y : I → Bool)
    (diff : ¬ (x∈E ↔ mixture T x y∈E)) :
    ∃ i∈T, x i≠y i ∧ ∃ v : I → Bool, (∀ j, v j=x j ∨ v j=y j) ∧ v∈pivotal E i := by
  induction T using Finset.induction_on with
  | empty =>
    have e : mixture ∅ x y=x := by funext j;simp [mixture]
    exact False.elim (diff (by rw [e]))
  | @insert i T hi IH =>
    by_cases first : x∈E ↔ mixture T x y∈E
    · have changed : ¬(mixture T x y∈E ↔ Function.update (mixture T x y) i (y i)∈E) :=
        fun e => diff (by rw [mixture_insert,← e,← first])
      have base : mixture T x y i=x i := ite_eq_right hi
      have neq : x i≠y i := by
        intro e
        apply changed
        rw [← e,← base,Function.update_eq_self]
      have fy : (!mixture T x y i)=y i := by
        rw [base]
        cases hx : x i <;> cases hy : y i <;> simp_all
      refine ⟨i,Finset.mem_insert_self _ _,neq,mixture T x y,?_,?_⟩
      · intro j
        by_cases h : j∈T <;> simp [mixture,h]
      · change ¬(_ ↔ Function.update (mixture T x y) i (!mixture T x y i) ∈ E)
        rwa [fy]
    · obtain ⟨j,hj,ne,y,hy,ys⟩ := IH first
      exact ⟨j,Finset.mem_insert_of_mem hj,ne,y,hy,ys⟩

def allowed (base active v : I → Bool) := ∀ j, v j≠base j → active j=true
def possible (E : Set (I → Bool)) (base : I → Bool) (i : I) (active : I → Bool) :=
  ∃ v : I → Bool, (∀ j, j≠i → v j≠base j → active j=true) ∧ v∈pivotal E i

theorem possible_ignores_own_bit (E : Set (I → Bool)) (base active : I → Bool) (i : I) (b : Bool) :
    possible E base i (Function.update active i b) ↔ possible E base i active := by
  constructor <;> rintro ⟨v,h,p⟩ <;> refine ⟨v,fun j ne dif => ?_,p⟩
  · simpa only [Function.update_of_ne ne] using h j ne dif
  · simpa only [Function.update_of_ne ne] using h j ne dif

def discrepancy (E : Set (I → Bool)) (base : I → Bool) (keep : Set I) (active : I → Bool) :=
  ∃ x y : I → Bool, allowed base active x ∧ allowed base active y ∧
    EqOn x y keep ∧ ¬(x∈E ↔ y∈E)

theorem discrepancy_exposes [Fintype I] (E : Set (I → Bool)) (base active : I → Bool) (keep : Set I)
    (bad : discrepancy E base keep active) :
    ∃ i, i∉keep ∧ active i=true ∧ possible E base i active := by
  obtain ⟨x,y,hx,hy,kept,changed⟩ := bad
  have E' : mixture Finset.univ x y=y := by funext j;simp [mixture]
  obtain ⟨i,_,ne,v,between,p⟩ := intermediate_flip E Finset.univ x y (fun e => changed (E' ▸ e))
  have A (j) (h : x j≠y j) : active j=true := by
    by_cases b : x j=base j
    · exact hy j (fun e => h (b.trans e.symm))
    · exact hx j b
  refine ⟨i,fun ii => ne (kept ii),A i ne,v,fun j _ dif => ?_,p⟩
  rcases between j with a|a
  · exact hx j (fun eq => dif (a.trans eq))
  · exact hy j (fun eq => dif (a.trans eq))

#print axioms discrepancy_exposes
#print axioms possible_ignores_own_bit
end KiwiLean.R404.GPSCutoff
