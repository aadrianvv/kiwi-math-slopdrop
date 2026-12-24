import KiwiLean.P25a.TypeTransport
import Mathlib.ModelTheory.Ultraproducts

/-! R407. Turn invariant pair coding in the actual structure into a
single formula in the original language and one countably infinite
coding table in a model of its theory. The fixed parameters are put
into each left tuple. -/

namespace KiwiLean.P25a
open Finset KiwiLean.R418 FirstOrder FirstOrder.Language Filter
open scoped FirstOrder
set_option autoImplicit false

universe u
variable {α : Type u} {L : Language} [L.Structure α] {σ τ : Type}

def inputs (r : σ → α) (s : τ → α) (z : α) : (σ ⊕ τ) ⊕ Unit → α :=
  Sum.elim (Sum.elim r s) (fun _ => z)

def Squares (φ : L.Formula ((σ ⊕ τ) ⊕ Unit)) (M : Type u) [L.Structure M] (ι : Type) :=
  ∃ (r : ι → σ → M) (s : ι → τ → M) (c : ι × ι → M),
    ∀ i j z, φ.Realize (inputs (r i) (s j) (c z)) ↔ z = (i,j)

theorem formula_coding [Infinite α] [Countable α]
    (oligo : ∀ n, Finite (TupleOrbits (automorphisms L α) α n))
    (bad : ¬NoPairCoding (automorphisms L α) Set.univ) :
    ∃ (σ τ : Type) (_ : Fintype σ) (_ : Fintype τ)
      (φ : L.Formula ((σ ⊕ τ) ⊕ Unit)), ∀ n, Squares φ α (Fin n) := by
  classical
  by_contra no
  apply bad
  intro σ τ _ _ D T inv grids
  let β := Fin (Fintype.card D)
  let e := (Fintype.equivFin D).symm
  let b (i : β) := (e i).val
  let R (v : (σ ⊕ τ) ⊕ Unit → α) :=
    T (fun i => v (.inl (.inl i))) (fun j => v (.inl (.inr j))) (v (.inr ()))
  have ok (x y) (m : MatchOrbit (automorphisms L α) (parameterEntries b) x y) :
      R x ↔ R y := by
    obtain ⟨g,hg,fg,d⟩ := m
    have fix (a) (ha : a ∈ D) : g a = a := by
      have eq := fg _ (mem_image_of_mem b (mem_univ (e.symm ⟨a,ha⟩)))
      simpa only [b,e.apply_symm_apply] using eq
    rw [show y = g ∘ x from (funext d).symm]
    exact (inv ⟨g,hg⟩ fix (fun i => x (.inl (.inl i))) (fun j => x (.inl (.inr j)))
      (x (.inr ()))).symm
  obtain ⟨ψ,read⟩ := SameType.define_test oligo b R ok
  let pack : β ⊕ ((σ ⊕ τ) ⊕ Unit) → ((β ⊕ σ) ⊕ τ) ⊕ Unit :=
    Sum.elim (fun t => .inl (.inl (.inl t))) (Sum.elim
      (Sum.elim (fun i => .inl (.inl (.inr i))) (fun j => .inl (.inr j))) Sum.inr)
  apply no
  refine ⟨β ⊕ σ,τ,inferInstance,inferInstance,ψ.relabel pack,fun n => ?_⟩
  obtain ⟨r,s,c,_,detect⟩ := grids n
  refine ⟨fun i => Sum.elim b (r i),s,c,fun i j z => ?_⟩
  have eq : inputs (Sum.elim b (r i)) (s j) (c z) ∘ pack =
      Sum.elim b (inputs (r i) (s j) (c z)) := by
    funext a
    rcases a with t|((p|q)|v) <;> rfl
  rw [Formula.realize_relabel,eq,read]
  exact detect _ _ _

theorem infinite_coding [Nonempty α] {φ : L.Formula ((σ ⊕ τ) ⊕ Unit)}
    (grids : ∀ n, Squares φ α (Fin n)) :
    ∃ (M : Type u) (_ : L.Structure M) (_ : M ⊨ L.completeTheory α), Squares φ M ℕ := by
  classical
  choose r s c detect using grids
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let M := (U : Filter ℕ).Product (fun _ => α)
  have model : M ⊨ L.completeTheory α := by
    apply Theory.model_iff_subset_completeTheory.mpr
    intro ψ hψ
    exact (Ultraproduct.sentence_realize (M := fun _ => α) (u := U) ψ).mpr
      (Eventually.of_forall (fun _ => hψ))
  let a := Classical.arbitrary α
  let rr (i : ℕ) (k : σ) (n : ℕ) := if hi : i < n then r n ⟨i,hi⟩ k else a
  let ss (j : ℕ) (l : τ) (n : ℕ) := if hj : j < n then s n ⟨j,hj⟩ l else a
  let cc (z : ℕ × ℕ) (n : ℕ) :=
    if hz : z.1 < n ∧ z.2 < n then c n (⟨z.1,hz.1⟩,⟨z.2,hz.2⟩) else a
  refine ⟨M,inferInstance,model,fun i k => (rr i k : M),fun j l => (ss j l : M),
    fun z => (cc z : M),?_⟩
  rintro i j ⟨x,y⟩
  let t := inputs (rr i) (ss j) (cc (x,y))
  have eq : inputs (fun k => (rr i k : M)) (fun l => (ss j l : M)) (cc (x,y) : M) =
      fun k => (t k : M) := by
    funext k
    rcases k with (k|k)|k <;> rfl
  refine (iff_of_eq (congrArg (fun v : (σ ⊕ τ) ⊕ Unit → M => φ.Realize v) eq)).trans ?_
  refine (Ultraproduct.realize_formula_cast (M := fun _ => α) (u := U) φ t).trans ?_
  have ev : ∀ᶠ n in U, φ.Realize (fun k => t k n) ↔ (x,y) = (i,j) := by
    apply Eventually.filter_mono (Ultrafilter.of_le _)
    filter_upwards [eventually_gt_atTop i,eventually_gt_atTop j,
      eventually_gt_atTop x,eventually_gt_atTop y] with n hi hj hx hy
    have atn : (fun k => t k n) = inputs (r n ⟨i,hi⟩) (s n ⟨j,hj⟩)
        (c n (⟨x,hx⟩,⟨y,hy⟩)) := by
      funext k
      rcases k with (k|k)|k <;> simp [t,inputs,rr,ss,cc,hi,hj,hx,hy]
    rw [atn,detect]
    simp only [Prod.mk.injEq,Fin.mk.injEq]
  exact ⟨fun p => ((ev.and p).exists.choose_spec).1.mp ((ev.and p).exists.choose_spec).2,
    fun e => ev.mono (fun _ h => h.mpr e)⟩

#print axioms formula_coding
#print axioms infinite_coding
end KiwiLean.P25a
