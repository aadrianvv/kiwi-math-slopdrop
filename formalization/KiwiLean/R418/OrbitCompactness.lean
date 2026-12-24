import KiwiLean.R418.FiniteInvariantFormulas
import Mathlib.Order.KonigLemma

/-! Oligomorphic compactness *in the original permutation domain*, with
an explicitly named finite parameter tuple. Finitely realizable nested
conditions on finite tuples admit a single actual infinite realization.
No external model-existence, saturation, automorphisms of a monster, or
countability assumption on the original permutation domain is used. -/
namespace KiwiLean.R418
variable {α β : Type*} [Fintype β] {G : Subgroup (Equiv.Perm α)}

def takePrefix {i j : ℕ} (h : i ≤ j) (v : Fin j → α) (a : Fin i) : α := v (a.castLE h)

abbrev NamedStage (G : Subgroup (Equiv.Perm α)) (b : β → α) (n : ℕ) := Quotient (namedTupleSetoid G b (Fin n))

def projectNamed (b : β → α) {i j : ℕ} (h : i ≤ j) : NamedStage G b j → NamedStage G b i :=
  Quotient.map (takePrefix h) (by
    intro x y he
    obtain ⟨g,hg,hb,hm⟩ := he
    exact ⟨g,hg,hb,fun a => hm (a.castLE h)⟩)

private theorem projectNamed_refl (b : β → α) {i : ℕ} (x : NamedStage G b i) : projectNamed b (le_refl i) x=x := by
  induction x using Quotient.inductionOn with | _ v => rfl

private theorem projectNamed_trans (b : β → α) {i j k : ℕ} (ij : i≤j) (jk : j≤k) (x : NamedStage G b k) :
    projectNamed b ij (projectNamed b jk x)=projectNamed b (ij.trans jk) x := by
  induction x using Quotient.inductionOn with | _ v => rfl

/-- Prefix-local constraints may relate all slots and the fixed tuple b.
The finite existence hypothesis may be witnessed by a different tuple
for every n; neither actual infinite coherence nor globally compatible
representatives are supplied. -/
theorem oligomorphic_prefix_compactness [Infinite α] (G : Subgroup (Equiv.Perm α)) (b : β → α)
    (oligo : ∀ n : ℕ, Finite (TupleOrbits G α n)) (P : (n : ℕ) → (Fin n → α) → Prop)
    (invariant : ∀ n v w, MatchOrbit G (parameterEntries b) v w → (P n v ↔ P n w))
    (restrictStage : ∀ i j (h : i ≤ j) v, P j v → P i (takePrefix h v))
    (possible : ∀ n, ∃ v, P n v) : ∃ f : ℕ → α, ∀ n, P n (f ∘ Fin.val) := by
  classical
  let S (n : ℕ) := {o : NamedStage G b n // P n o.out}
  let foo (n : ℕ) : Finite (NamedStage G b n) := finite_named_orbits G b (Fin n) oligo
  let finiteS (n : ℕ) : Finite (S n) := by let : Finite (NamedStage G b n) := foo n; infer_instance
  let nonemptyS (n : ℕ) : Nonempty (S n) := by
    obtain ⟨v,hv⟩ := possible n
    let o : NamedStage G b n := Quotient.mk _ v
    exact ⟨⟨o,(invariant _ _ _ (Quotient.exact (show Quotient.mk (namedTupleSetoid G b (Fin n)) o.out=Quotient.mk _ v from o.out_eq))).mpr hv⟩⟩
  let : ∀ n, Nonempty (S n) := nonemptyS
  let : ∀ n, Finite (S n) := finiteS
  let π {i j : ℕ} (h : i≤j) (x : S j) : S i := by
    let o : NamedStage G b i := projectNamed b h x.val
    have H : Quotient.mk (namedTupleSetoid G b (Fin i)) (takePrefix h x.val.out)=o := congrArg (projectNamed b h) x.val.out_eq
    have eq : Quotient.mk (namedTupleSetoid G b (Fin i)) o.out=Quotient.mk _ (takePrefix h x.val.out) := o.out_eq.trans H.symm
    exact ⟨o,(invariant _ _ _ (Quotient.exact eq)).mpr (restrictStage i j h x.val.out x.property)⟩
  obtain ⟨f,consistent⟩ := exists_seq_forall_proj_of_forall_finite (α := S) (fun {_ _} h x => π h x)
    (fun {_} x => Subtype.ext (projectNamed_refl b x.val)) (fun {_ _ _} ij jk x => Subtype.ext (projectNamed_trans b ij jk x.val)) (fun _ _ => Set.toFinite _)
  let W (n : ℕ) := {v : Fin n→α // Quotient.mk (namedTupleSetoid G b (Fin n)) v=(f n).val}
  have next (n : ℕ) (x : W n) : ∃ y : W (n+1), takePrefix (Nat.le_succ n) y.val=x.val := by
    let o := (f (n+1)).val
    let h := Nat.le_succ n
    have H := congrArg Subtype.val (consistent h)
    have restrict : Quotient.mk (namedTupleSetoid G b (Fin n)) (takePrefix h o.out)=Quotient.mk _ x.val :=
      (congrArg (projectNamed b h) o.out_eq).trans (H.trans x.property.symm)
    obtain ⟨g,hg,hb,hm⟩ := Quotient.exact restrict
    let y : Fin (n+1)→α := g ∘ o.out
    have ey : Quotient.mk (namedTupleSetoid G b (Fin (n+1))) y=o :=
      (Quotient.sound (show MatchOrbit G (parameterEntries b) o.out y from ⟨g,hg,hb,fun _ => rfl⟩)).symm.trans o.out_eq
    exact ⟨⟨y,ey⟩,funext hm⟩
  let w : (n : ℕ) → W n := Nat.rec ⟨(f 0).val.out,(f 0).val.out_eq⟩ (fun n x => (next n x).choose)
  have step (n : ℕ) : takePrefix (Nat.le_succ n) (w (n+1)).val=(w n).val := (next n (w n)).choose_spec
  have all (j i : ℕ) (h : i≤j) : takePrefix h (w j).val=(w i).val := by
    induction j generalizing i with
    | zero =>
      obtain rfl : i=0 := by omega
      rfl
    | succ j ih =>
      by_cases last : i=j+1
      · subst i; rfl
      · have ij : i≤j := by omega
        exact (congrArg (takePrefix ij) (step j)).trans (ih i ij)
  let seq (i : ℕ) := (w (i+1)).val ⟨i,Nat.lt_succ_self _⟩
  refine ⟨seq,?_⟩
  intro n
  have he : seq ∘ Fin.val = (w n).val := by
    funext j
    exact (congrFun (all n (j.val+1) j.isLt) ⟨j.val,Nat.lt_succ_self _⟩).symm
  rw [he]
  have H := ((f n).val.out_eq.trans (w n).property.symm)
  exact (invariant _ _ _ (Quotient.exact H)).mp (f n).property

#print axioms oligomorphic_prefix_compactness
end KiwiLean.R418
