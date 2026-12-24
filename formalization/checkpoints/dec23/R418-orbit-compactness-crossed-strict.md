# R418: named orbit compactness and crossed-grid contradiction

These are **individual strict compiler receipts**, not the full Cameron endpoint. In the actual oligomorphic action, finite named stabilizer-orbit predicates are formula-definable, finitely satisfiable invariant prefixes have an actual simultaneous realization, and any infinite orbit-indiscernible linear-order row admits a rational dense copy preserving every finite named orbit. A separate theorem turns a literal diagonal marker family of a crossed functional test into divergence of the factorial-normalized lower tuple rate for **all** sizes. It does not assert such a table exists from every failure of endless triviality; that deduction is a different module.

Use Lean 4.35.0 and the pinned mathlib, strict flags `-j1 -DwarningAsError=true --error=hasSorry`. The singleton criteria dependency snapshot (28 local sources) is [already recorded](R418-singleton-criteria-fd81fbb31f48.md). Restore the source sections below with a trailing newline; `DiagonalMarkerData` and `DiagonalCrossedShifts` supplement that snapshot. The checker built the terminal against the predecessor present at 01:57:01 UTC; as the named tuple stretch work is being extended, a fresh replay of the **joined** extraction/terminal dependency chain is a separate requirement. No global, clean replay or green badge is claimed here.

```json
[
  {
    "module": "FiniteInvariantFormulas",
    "src": "0bb5ca65648f620be3acf8bdbe7a3d8bef387d82383fb3555a002d8d51394985",
    "object": "16bff3ae674a4767505aff5a204ead78cb4de4118053d16e08df741889d1f877",
    "receipt": "R418-FiniteInvariantFormulas-quot-r2.log"
  },
  {
    "module": "OrbitCompactness",
    "src": "0cf80ab4c124e9a228729893d8cfa5f944e8e1725594107d0e7d696dc18f314e",
    "object": "cf7beb5cd83b901b96cea8b698fd79322f797c4d8acda8972683aae3272c9d78",
    "receipt": "R418-OrbitCompactness-quot-r4.log"
  },
  {
    "module": "DenseIndiscernibleCopy",
    "src": "5c427d59c8a44c145c9593feddf735ae46431bed7d374e0e4667126632b0278e",
    "object": "999a93a3458baeaf929cb01f842c8e594f1a8e344ae4913652510e8076b8a888",
    "receipt": "R418-DenseIndiscernibleCopy-quot-r1.log"
  },
  {
    "module": "DiagonalMarkerData",
    "src": "c55c6681ab3cc346f7d7120a7138be48e913e96ad1b78459428d692dc867c7d6",
    "object": "86e3a7bda4443859dafc3de85bfcb74e947e743bfa1ff419e85ee85675aec888",
    "receipt": "R418-DiagonalMarkerData-singleton.log"
  },
  {
    "module": "DiagonalCrossedShifts",
    "src": "f66fa939646947ae99496f156fa307c71cb9963211810d2f4921af8d8135874c",
    "object": "849fdf289699d08cee1f2ce6240c72ae05dc1f0baa4611fcf65d3dfc35a34ee6",
    "receipt": "R418-DiagonalCrossedShifts-diag-r3.log"
  }
]
```

## `KiwiLean/R418/FiniteInvariantFormulas.lean`

```lean
import KiwiLean.R418.CanonicalOrbitTypes
import KiwiLean.R418.ActualOrbitExtension

/-! Lift stabilizer-invariant comparisons from the quotient to real
parameters. Oligomorphy of injective tuples alone implies finiteness of
all assignment orbits over a fixed parameter tuple, including overlap.
Every invariant relation is a finite disjunction of actual orbit atoms. -/
namespace KiwiLean.R418
open Finset FirstOrder.Language
variable {α : Type*} (G : Subgroup (_root_.Equiv.Perm α))

theorem finite_assignment_orbits [Infinite α] (τ : Type*) [Fintype τ]
    (oligo : Finite (TupleOrbits G α (Fintype.card τ))) : Finite (Quotient (actionTupleSetoid G τ)) := by
  classical
  let q := Fintype.card τ
  let O := TupleOrbits G α q
  let : Finite O := oligo
  let key (s : O × (τ → Fin q)) : Quotient (actionTupleSetoid G τ) := Quotient.mk _ ((s.1.out : Fin q → α) ∘ s.2)
  apply Finite.of_surjective key
  intro x
  induction x using Quotient.inductionOn with
  | _ v =>
    let S := univ.image v
    obtain ⟨U,hinc,hs⟩ := Infinite.exists_superset_card_eq S q ((card_image_le (s := univ) (f := v)).trans (by simp [q]))
    let e := U.equivFinOfCardEq hs
    let u : Fin q ↪ α := e.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ U))
    let addr (j : τ) : Fin q := e ⟨v j,hinc (mem_image_of_mem v (mem_univ j))⟩
    have atAddr (j : τ) : u (addr j)=v j := congrArg Subtype.val (e.symm_apply_apply _)
    let o : O := Quotient.mk _ u
    have H : Quotient.mk (MulAction.orbitRel G (Fin q ↪ α)) o.out = Quotient.mk _ u := o.out_eq
    obtain ⟨g,hg⟩ := Quotient.exact H
    refine ⟨(o,addr),Eq.symm (Quotient.sound (show MatchOrbit G ∅ v ((o.out : Fin q → α) ∘ addr) from ?_))⟩
    refine ⟨g.val,g.property,by simp,?_⟩
    intro j
    rw [← atAddr j]
    exact DFunLike.congr_fun hg _

variable {τ β : Type*} [Fintype β]

noncomputable def parameterEntries (b : β → α) : Finset α := by classical exact univ.image b

def namedTupleSetoid (b : β → α) (τ : Type*) : Setoid (τ → α) where
  r := MatchOrbit G (parameterEntries b)
  iseqv := ⟨fun x => MatchOrbit.refl G (parameterEntries b) x,fun h => h.symm,fun h k => h.trans k⟩

theorem match_after_naming (b : β → α) (v w : τ → α) :
    MatchOrbit G ∅ (Sum.elim b v) (Sum.elim b w) ↔ MatchOrbit G (parameterEntries b) v w := by
  classical
  constructor
  · rintro ⟨g,hg,_,hm⟩
    refine ⟨g,hg,?_,fun i => hm (Sum.inr i)⟩
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp (show x∈univ.image b from hx)
    exact hm (Sum.inl j)
  · rintro ⟨g,hg,fix,move⟩
    refine ⟨g,hg,by simp,?_⟩
    rintro (j|i)
    · exact fix _ (mem_image_of_mem b (mem_univ j))
    · exact move i

theorem finite_named_orbits [Infinite α] (b : β → α) (τ : Type*) [Fintype τ]
    (oligo : ∀ n : ℕ, Finite (TupleOrbits G α n)) : Finite (Quotient (namedTupleSetoid G b τ)) := by
  let : Finite (Quotient (actionTupleSetoid G (β ⊕ τ))) := finite_assignment_orbits G (β ⊕ τ) (oligo _)
  let join : Quotient (namedTupleSetoid G b τ) → Quotient (actionTupleSetoid G (β ⊕ τ)) :=
    Quotient.map (Sum.elim b) (fun v w h => (match_after_naming G b v w).mpr h)
  apply Finite.of_injective join
  intro x y he
  induction x using Quotient.inductionOn with
  | _ v =>
    induction y using Quotient.inductionOn with
    | _ w => exact Quotient.sound ((match_after_naming G b v w).mp (Quotient.exact he))

/-- A single formula over *exactly the given parameter slots*, not a
possibly infinitary disjunction or parameters in an extension. -/
theorem formula_of_parameter_invariance [Infinite α] (b : β → α) [Fintype τ]
    (oligo : ∀ n : ℕ, Finite (TupleOrbits G α n)) (R : (τ → α) → Prop)
    (inv : ∀ v w, MatchOrbit G (parameterEntries b) v w → (R v ↔ R w)) :
    ∃ φ : (actionLanguage G).Formula (β ⊕ τ), ∀ v, φ.Realize (Sum.elim b v) ↔ R v := by
  let O := Quotient (namedTupleSetoid G b τ)
  let : Finite O := finite_named_orbits G b τ oligo
  let P := {o : O // R o.out}
  let test (o : P) := orbitAtom G (Sum.elim b o.val.out)
  refine ⟨Formula.iSup test,?_⟩
  intro v
  rw [Formula.realize_iSup]
  constructor
  · rintro ⟨o,hs⟩
    have hm := (match_after_naming G b o.val.out v).mp ((realize_orbitAtom G _ _).mp hs)
    exact (inv _ _ hm).mp o.property
  · intro rv
    let o : O := Quotient.mk _ v
    have ok : MatchOrbit G (parameterEntries b) o.out v := Quotient.exact (show Quotient.mk (namedTupleSetoid G b τ) o.out = Quotient.mk _ v from o.out_eq)
    let p : P := ⟨o,(inv _ _ ok).mpr rv⟩
    exact ⟨p,(realize_orbitAtom G _ _).mpr ((match_after_naming G b _ _).mpr ok)⟩

#print axioms finite_named_orbits
#print axioms formula_of_parameter_invariance
end KiwiLean.R418
```

```text
START=2026-12-23T01:41:13Z
0bb5ca65648f620be3acf8bdbe7a3d8bef387d82383fb3555a002d8d51394985  KiwiLean/R418/FiniteInvariantFormulas.lean
'KiwiLean.R418.finite_named_orbits' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R418.formula_of_parameter_invariance' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT=0
END=2026-12-23T01:41:17Z
0bb5ca65648f620be3acf8bdbe7a3d8bef387d82383fb3555a002d8d51394985  KiwiLean/R418/FiniteInvariantFormulas.lean
16bff3ae674a4767505aff5a204ead78cb4de4118053d16e08df741889d1f877  .lake/build/lib/lean/KiwiLean/R418/FiniteInvariantFormulas.olean
```

## `KiwiLean/R418/OrbitCompactness.lean`

```lean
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
```

```text
START=2026-12-23T01:41:35Z
0cf80ab4c124e9a228729893d8cfa5f944e8e1725594107d0e7d696dc18f314e  KiwiLean/R418/OrbitCompactness.lean
'KiwiLean.R418.oligomorphic_prefix_compactness' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT=0
END=2026-12-23T01:41:38Z
0cf80ab4c124e9a228729893d8cfa5f944e8e1725594107d0e7d696dc18f314e  KiwiLean/R418/OrbitCompactness.lean
cf7beb5cd83b901b96cea8b698fd79322f797c4d8acda8972683aae3272c9d78  .lake/build/lib/lean/KiwiLean/R418/OrbitCompactness.olean
```

## `KiwiLean/R418/DenseIndiscernibleCopy.lean`

```lean
import KiwiLean.R418.OrbitCompactness
import Mathlib.Data.Rat.Denumerable
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Interval.Set.Infinite

/-! Stretch an already indiscernible row of arbitrary infinite index
order to the dense rationals while preserving *each* original finite
increasing orbit over the same finite named points, inside the original
group domain. No saturation or external EM extraction is needed. -/
namespace KiwiLean.R418
open Finset
variable {α κ : Type*} [Infinite α] [LinearOrder κ] [Infinite κ]

private theorem orderList (κ : Type*) [LinearOrder κ] [Infinite κ] (n : ℕ) : Nonempty (Fin n ↪o κ) := by
  obtain ⟨S,_,hs⟩ := (Set.infinite_univ : (Set.univ : Set κ).Infinite).exists_subset_card_eq n
  exact ⟨S.orderEmbOfFin hs⟩

/-- The order type of the source may have gaps, no density or completeness
assumption is needed. In particular any endless `Set` of indices can be
substituted through the induced order on its subtype. -/
theorem dense_copy_of_orbit_indiscernible (G : Subgroup (Equiv.Perm α)) (D : Finset α)
    (oligo : ∀ n : ℕ, Finite (TupleOrbits G α n)) (src : κ → α)
    (ind : OrbitIndiscernibleOn G src Set.univ D) :
    ∃ J : ℚ → α, OrbitIndiscernibleOn G J Set.univ D ∧
      ∀ n (p : Fin n ↪o ℚ) (s : Fin n ↪o κ), MatchOrbit G D (J ∘ p) (src ∘ s) := by
  classical
  let enum := (nonempty_equiv_of_countable.some : ℕ ≃ ℚ)
  let b (i : D) : α := i.val
  have named : parameterEntries b=D := by
    ext x; constructor
    · intro hx; obtain ⟨i,_,rfl⟩ := mem_image.mp (show x∈univ.image b from hx); exact i.property
    · intro hx; exact mem_image_of_mem b (mem_univ (⟨x,hx⟩ : D))
  let P (n : ℕ) (v : Fin n→α) := ∀ k (p : Fin k→Fin n), StrictMono (fun j=>enum (p j).val) →
    ∀ s : Fin k ↪o κ, MatchOrbit G D (v ∘ p) (src ∘ s)
  have inv (n) (v w : Fin n→α) (h : MatchOrbit G (parameterEntries b) v w) : P n v ↔ P n w := by
    rw [named] at h
    have oneway (x y : Fin n→α) (hxy : MatchOrbit G D x y) (ok : P n x) : P n y := by
      intro k p hp s
      obtain ⟨g,hg,hfix,hmove⟩ := hxy
      have mv : MatchOrbit G D (x ∘ p) (y ∘ p) := ⟨g,hg,hfix,fun j=>hmove (p j)⟩
      exact mv.symm.trans (ok k p hp s)
    exact ⟨oneway v w h,oneway w v h.symm⟩
  have restrictStage (i j) (h : i≤j) (v : Fin j→α) (ok : P j v) : P i (takePrefix h v) :=
    fun k p hp s => ok k (fun a=>(p a).castLE h) hp s
  have possible (n : ℕ) : ∃ v, P n v := by
    let es : Fin n ↪ ℚ := ⟨fun i=>enum i.val,enum.injective.comp Fin.val_injective⟩
    let S := univ.map es
    have sN : S.card=n := by simp [S]
    let ix (i : Fin n) : S := ⟨es i,mem_map_of_mem es (mem_univ _)⟩
    let rank (i : Fin n) := (S.orderIsoOfFin sN).symm (ix i)
    let t := (orderList κ n).some
    let pos (i : Fin n) := t (rank i)
    have order (i j : Fin n) : pos i < pos j ↔ enum i.val < enum j.val :=
      t.lt_iff_lt.trans (S.orderIsoOfFin sN).symm.lt_iff_lt
    refine ⟨src ∘ pos,?_⟩
    intro k p hp s
    let emb : Fin k ↪o κ := OrderEmbedding.ofStrictMono (pos ∘ p) (fun _ _ h=>(order _ _).mpr (hp h))
    exact ind k emb s (fun _=>Set.mem_univ _) (fun _=>Set.mem_univ _)
  obtain ⟨f,ok⟩ := oligomorphic_prefix_compactness G b oligo P inv restrictStage possible
  let J := f ∘ enum.symm
  have lift (k : ℕ) (p : Fin k ↪o ℚ) (s : Fin k ↪o κ) : MatchOrbit G D (J ∘ p) (src ∘ s) := by
    let a (j : Fin k) := enum.symm (p j)
    let n := univ.sup a+1
    let r (j : Fin k) : Fin n := ⟨a j,Nat.lt_succ_of_le (Finset.le_sup (mem_univ j))⟩
    have he (j : Fin k) : enum (r j).val=p j := enum.apply_symm_apply _
    have inc : StrictMono (fun j=>enum (r j).val) := by simpa only [he] using p.strictMono
    exact (ok n) k r inc s
  exact ⟨J,fun k p q _ _ => (lift k p (orderList κ k).some).trans (lift k q (orderList κ k).some).symm,lift⟩

private def ascendingPair {u v : ℚ} (h : u<v) : Fin 2 ↪o ℚ := by
  let f (i : Fin 2) := if i=0 then u else v
  have inc : StrictMono f := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro j
    have hj : j=0 := Subsingleton.elim _ _
    subst j
    simpa [f] using h
  exact OrderEmbedding.ofStrictMono f inc

/-- For an injective original row the dense copy is likewise injective. -/
theorem dense_copy_of_injective_orbit_indiscernible (G : Subgroup (Equiv.Perm α)) (D : Finset α)
    (oligo : ∀ n : ℕ, Finite (TupleOrbits G α n)) (src : κ ↪ α)
    (ind : OrbitIndiscernibleOn G src Set.univ D) :
    ∃ J : ℚ ↪ α, OrbitIndiscernibleOn G J Set.univ D ∧
      ∀ n (p : Fin n ↪o ℚ) (s : Fin n ↪o κ), MatchOrbit G D (J ∘ p) (src ∘ s) := by
  obtain ⟨J,good,lift⟩ := dense_copy_of_orbit_indiscernible G D oligo src ind
  have sep {a b : ℚ} (h : a<b) : J a≠J b := by
    intro eq
    let p := ascendingPair h
    let s := (orderList κ 2).some
    obtain ⟨g,_,_,hm⟩ := lift 2 p s
    have v0 : g (J a)=src (s 0) := hm 0
    have v1 : g (J b)=src (s 1) := hm 1
    exact (by decide : (0 : Fin 2)≠1) (s.injective (src.injective (v0.symm.trans ((congrArg g eq).trans v1))))
  have inject : Function.Injective J := by
    intro i j h
    by_contra v
    rcases lt_or_gt_of_ne v with st|st
    · exact sep st h
    · exact sep st h.symm
  exact ⟨⟨J,inject⟩,good,lift⟩

#print axioms dense_copy_of_orbit_indiscernible
#print axioms dense_copy_of_injective_orbit_indiscernible
end KiwiLean.R418
```

```text
START=2026-12-23T01:41:38Z
5c427d59c8a44c145c9593feddf735ae46431bed7d374e0e4667126632b0278e  KiwiLean/R418/DenseIndiscernibleCopy.lean
'KiwiLean.R418.dense_copy_of_orbit_indiscernible' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R418.dense_copy_of_injective_orbit_indiscernible' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT=0
END=2026-12-23T01:41:42Z
5c427d59c8a44c145c9593feddf735ae46431bed7d374e0e4667126632b0278e  KiwiLean/R418/DenseIndiscernibleCopy.lean
999a93a3458baeaf929cb01f842c8e594f1a8e344ae4913652510e8076b8a888  .lake/build/lib/lean/KiwiLean/R418/DenseIndiscernibleCopy.olean
```

## `KiwiLean/R418/DiagonalMarkerData.lean`

```lean
import KiwiLean.R418.SingletonCut
import Mathlib.Data.Fin.Tuple.Basic

/-! Common semantic interface between extraction from a genuinely
nontrivial pair of parameters and the corrected-BL diagonal argument.
Indices are integers; all entries/parameters are in the original group
domain, and all indiscernibility claims are finite group transports. -/
namespace KiwiLean.R418
variable {α : Type*}

structure DiagonalMarkerFamily [DecidableEq α] (G : Subgroup (Equiv.Perm α)) (F : Finset α) where
  width : ℕ
  row : ℤ → Fin width → α
  tag : ℤ → α
  base : α
  test : (Fin width → α) → α → α → Prop
  invariant : ∀g : G, (∀x∈F,g.val x=x) → ∀r b c, test (g.val ∘ r) (g.val b) (g.val c) ↔ test r b c
  paired : TupleRowIndiscernible G (insert base F) (fun i => Fin.snoc (row i) (tag i))
  over_tag : ∀j, TupleRowIndiscernible G (insert (tag j) F) row
  diagonal : ∀i j, test (row i) (tag j) base ↔ i=j
  functional : ∀ (c : α) (j r s : ℤ), test (row r) (tag j) c → test (row s) (tag j) c → r=s

end KiwiLean.R418
```

```text
START=2026-12-23T01:43:01Z
c55c6681ab3cc346f7d7120a7138be48e913e96ad1b78459428d692dc867c7d6  KiwiLean/R418/DiagonalMarkerData.lean
EXIT=0
END=2026-12-23T01:43:04Z
c55c6681ab3cc346f7d7120a7138be48e913e96ad1b78459428d692dc867c7d6  KiwiLean/R418/DiagonalMarkerData.lean
86e3a7bda4443859dafc3de85bfcb74e947e743bfa1ff419e85ee85675aec888  .lake/build/lib/lean/KiwiLean/R418/DiagonalMarkerData.olean
```

## `KiwiLean/R418/DiagonalCrossedShifts.lean`

```lean
import KiwiLean.R418.DiagonalMarkerData
import KiwiLean.R418.NamedTupleDenseStretch

/-! Finite-buffer end of the endless-indiscernible-triviality argument.
One crossed-window obstruction on the *original* paired row gives the
stronger uniform-column assertion: if the shifted test is active at
`(m,0)`, then at row `m` it is active for every negative tag. By
functionality every other row is inactive for these tags. Consequently
all late columns of each finite shifted cell are empty, and its last
active column identifies the cell without a second Ramsey extraction.
No global shift in the original group is required. -/
namespace KiwiLean.R418
open Finset Filter
variable {α κ : Type*} [LinearOrder κ]

private def crossingPair {x y : κ} (xy : x<y) : Fin 2 ↪o κ := by
  let f (i : Fin 2) := if i=0 then x else y
  have inc : StrictMono f := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro j
    have hj : j=0 := Subsingleton.elim _ _
    subst j
    simpa [f] using xy
  exact .ofStrictMono f inc

private theorem tuple_pair_truth (G : Subgroup (Equiv.Perm α)) (F : Finset α) {w : ℕ}
    (I : κ → Fin w → α) (T : (Fin w → α) → (Fin w → α) → α → Prop)
    (inv : ∀g : G, (∀x∈F,g.val x=x) → ∀r s y,T (g.val ∘ r) (g.val ∘ s) (g.val y) ↔ T r s y)
    (p q : Fin 2 ↪o κ) (y : α)
    (hm : MatchOrbit (pointTupleAction G F w) {Sum.inl y}
      ((fun k => Sum.inr (I k)) ∘ p) ((fun k => Sum.inr (I k)) ∘ q)) :
    T (I (p 0)) (I (p 1)) y ↔ T (I (q 0)) (I (q 1)) y := by
  obtain ⟨_,⟨g,hg,rfl⟩,fix,mv⟩ := hm
  have fy : g y = y := Sum.inl.inj (fix _ (mem_singleton_self _))
  have rows (i : Fin 2) : g ∘ I (p i) = I (q i) := Sum.inr.inj (mv i)
  have hi := inv ⟨g,hg.1⟩ hg.2 (I (p 0)) (I (p 1)) y
  change T (g ∘ I (p 0)) (g ∘ I (p 1)) (g y) ↔ _ at hi
  rw [rows 0,rows 1,fy] at hi
  exact hi.symm

/-- Semantic two-coordinate crossing is already impossible on an actual
indiscernible tuple row, with the singleton marker and finite real names
charged in the original permutation group, not on a new tuple sort. -/
theorem finite_growth_forbids_crossed_test [Infinite α] [Infinite κ]
    (G : Subgroup (Equiv.Perm α)) (oligo : ∀n, Finite (TupleOrbits G α n))
    (growth : liminf (rootRate (tupleOrbitSeq G α)) atTop ≠ ⊤)
    (F : Finset α) {w : ℕ} (I : κ → Fin w → α) (ind : TupleRowIndiscernible G F I)
    (T : (Fin w → α) → (Fin w → α) → α → Prop)
    (inv : ∀g : G, (∀x∈F,g.val x=x) → ∀r s y,T (g.val ∘ r) (g.val ∘ s) (g.val y) ↔ T r s y)
    (y : α) {a b c d : κ} (ab : a<b) (bc : b<c) (cd : c<d)
    (pos : T (I b) (I c) y) (left : ¬T (I a) (I c) y) (right : ¬T (I b) (I d) y) : False := by
  apply finite_labelled_liminf_tuple_intervals_intersect_any_order G oligo growth F I ind y (a:=a) (b:=b) (c:=c) (d:=d) _ _ bc
  · refine ⟨ab,2,crossingPair (ab.trans bc),crossingPair bc,0,rfl,rfl,?_,?_⟩
    · intro j ne
      have eq : j=1 := by omega
      subst j; rfl
    · intro hm
      exact left ((tuple_pair_truth G F I T inv _ _ y hm).mpr pos)
  · refine ⟨cd,2,crossingPair bc,crossingPair (bc.trans cd),1,rfl,rfl,?_,?_⟩
    · intro j ne
      have eq : j=0 := by omega
      subst j; rfl
    · intro hm
      exact right ((tuple_pair_truth G F I T inv _ _ y hm).mp pos)

variable [DecidableEq α] {G : Subgroup (Equiv.Perm α)} {F : Finset α}

private theorem negative_tags_uniform [Infinite α]
    (A : DiagonalMarkerFamily G F) (oligo : ∀n, Finite (TupleOrbits G α n))
    (growth : liminf (rootRate (tupleOrbitSeq G α)) atTop ≠ ⊤)
    {m j : ℤ} (hm : 0<m) (hj : j<0) (z : α) (hit : A.test (A.row m) (A.tag 0) z) :
    A.test (A.row m) (A.tag j) z := by
  by_contra absent
  let I (i : ℤ) : Fin (A.width+1) → α := Fin.snoc (A.row i) (A.tag i)
  let T (u v : Fin (A.width+1) → α) (y : α) := A.test (Fin.init v) (u (Fin.last A.width)) y
  have ind : TupleRowIndiscernible G F I := by
    intro n p q
    obtain ⟨g,hg,move⟩ := A.paired n p q
    exact ⟨g,fun x hx => hg x (mem_insert_of_mem hx),move⟩
  have inv (g : G) (hg : ∀x∈F,g.val x=x) (u v : Fin (A.width+1) → α) (y : α) :
      T (g.val ∘ u) (g.val ∘ v) (g.val y) ↔ T u v y := A.invariant g hg _ _ _
  have val (u v : ℤ) : T (I u) (I v) z ↔ A.test (A.row v) (A.tag u) z := by simp [T,I]
  apply finite_growth_forbids_crossed_test G oligo growth F I ind T inv z hj hm (show m<m+1 by omega) ((val _ _).mpr hit)
  · exact fun h => absent ((val _ _).mp h)
  · intro h
    have eq := A.functional z 0 m (m+1) hit ((val _ _).mp h)
    omega

private def loneIndex (t : ℤ) : Fin 1 ↪o ℤ := .ofStrictMono (fun _ => t) (by
  intro i j h
  have e := Subsingleton.elim i j
  exact (ne_of_lt h e).elim)

private theorem tag_mobile (A : DiagonalMarkerFamily G F) (t : ℤ) : ∃h : G, h.val (A.tag 0)=A.tag t := by
  obtain ⟨h,_,move⟩ := A.paired 1 (loneIndex 0) (loneIndex t)
  refine ⟨h,?_⟩
  have constant (z : ℤ) : (loneIndex z) (0 : Fin 1)=z := rfl
  have m := move (0 : Fin 1) (Fin.last A.width)
  simp only [Fin.snoc_last] at m
  rw [constant 0,constant t] at m
  exact m

/-- All the powers needed on a specified integer buffer are powers of
one *actual* move of the original group. -/
private theorem diagonal_buffer_shift (A : DiagonalMarkerFamily G F) (N : ℕ) :
    ∃g : G, (∀k : ℕ, ∀x∈insert (A.tag 0) F, (g^k).val x=x) ∧
      ∀(k : ℕ) (s : ℤ), -(N : ℤ) ≤ s → s+k ≤ N → (g^k).val ∘ A.row s = A.row (s+k) := by
  let p : Fin (2*N+1) ↪o ℤ := .ofStrictMono (fun t => (t.val : ℤ)-N) (by
    intro i j h; have hh : i.val<j.val := h; dsimp only; omega)
  let q : Fin (2*N+1) ↪o ℤ := .ofStrictMono (fun t => (t.val : ℤ)-N+1) (by
    intro i j h; have hh : i.val<j.val := h; dsimp only; omega)
  obtain ⟨g,hg,move⟩ := A.over_tag 0 _ p q
  have step (s : ℤ) (lo : -(N:ℤ)≤s) (hi : s≤N) : g.val ∘ A.row s = A.row (s+1) := by
    let t : Fin (2*N+1) := ⟨(s+N).toNat,by omega⟩
    have hp : p t=s := by change (((s+N).toNat:ℤ)-N)=s; omega
    have hq : q t=s+1 := by change (((s+N).toNat:ℤ)-N+1)=s+1; omega
    have h := funext (move t)
    change g.val ∘ A.row (p t) = A.row (q t) at h
    rwa [hp,hq] at h
  refine ⟨g,?_,?_⟩
  · intro k x hx
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ']; exact (congrArg g.val ih).trans (hg x hx)
  · intro k
    induction k with
    | zero => intro s _ _; simp
    | succ k ih =>
      intro s lo hi
      calc (g^(k+1)).val ∘ A.row s = g.val ∘ ((g^k).val ∘ A.row s) := by rw [pow_succ']; rfl
           _ = g.val ∘ A.row (s+k) := congrArg (g.val ∘ ·) (ih s lo (by omega))
           _ = A.row ((s+k)+1) := step (s+k) (by omega) (by omega)
           _ = _ := by congr 1; omega

private structure LateMarkerTable (A : DiagonalMarkerFamily G F) (m : ℕ) where
  left : Fin m → Fin A.width → α
  right : Fin m → α
  cell : Fin m × Fin m → α
  mobile : ∀u, ∃g : G,g.val (A.tag 0)=cell u
  active : ∀u r,A.test (left r) (cell u) (right u.1) ↔ r=u.2
  late : ∀u t r, u.1<t → ¬A.test (left r) (cell u) (right t)

private theorem late_marker_table [Infinite α]
    (A : DiagonalMarkerFamily G F) (oligo : ∀n, Finite (TupleOrbits G α n))
    (growth : liminf (rootRate (tupleOrbitSeq G α)) atTop ≠ ⊤) (m : ℕ) : Nonempty (LateMarkerTable A m) := by
  obtain ⟨g,fix,shift⟩ := diagonal_buffer_shift A (3*m+3)
  let x (r : Fin m) : ℤ := -(r.val : ℤ)-1
  let left (r : Fin m) := A.row (x r)
  let right (i : Fin m) := (g^i.val).val A.base
  let cell (u : Fin m × Fin m) := (g^u.1.val).val (A.tag (x u.2-u.1.val))
  have fg (k : ℕ) : ∀a∈F, (g^k).val a=a := fun a ha => fix k a (mem_insert_of_mem ha)
  have reindex (r i : Fin m) : (g^i.val).val ∘ A.row (x r-i.val) = left r := by
    have hi := i.isLt
    have hr := r.isLt
    have eq : (x r-i.val)+(i.val:ℤ)=x r := by omega
    exact (shift i.val _ (by dsimp [x]; omega) (by dsimp [x]; omega)).trans (congrArg A.row eq)
  refine ⟨⟨left,right,cell,?_,?_,?_⟩⟩
  · intro u
    obtain ⟨h,hm⟩ := tag_mobile A (x u.2-u.1.val)
    exact ⟨g^u.1.val*h,congrArg (g^u.1.val).val hm⟩
  · intro u r
    have h := (A.invariant (g^u.1.val) (fg _) (A.row (x r-u.1.val)) (A.tag (x u.2-u.1.val)) A.base).trans
      (A.diagonal (x r-u.1.val) (x u.2-u.1.val))
    rw [reindex] at h
    refine h.trans ⟨?_,fun e => e ▸ rfl⟩
    intro eq
    apply Fin.ext
    dsimp [x] at eq
    omega
  · intro u t r lt h
    let k := t.val-u.1.val
    have kpos : 0<(k:ℤ) := by dsimp [k]; change u.1.val<t.val at lt; omega
    have add : u.1.val+k=t.val := by dsimp [k]; change u.1.val<t.val at lt; omega
    let z := (g^k).val A.base
    have sk : (g^k).val ∘ A.row 0 = A.row (k:ℤ) := by
      have ht := t.isLt
      simpa only [zero_add] using shift k 0 (by omega) (by dsimp [k]; omega)
    have start := (A.invariant (g^k) (fg k) (A.row 0) (A.tag 0) A.base).mpr ((A.diagonal 0 0).mpr rfl)
    rw [sk,fix k (A.tag 0) (mem_insert_self ..)] at start
    have forced := negative_tags_uniform A oligo growth kpos (j:=x u.2-u.1.val) (by dsimp [x]; omega) z start
    have movedZ : (g^u.1.val).val z=right t := by
      change (g^u.1.val*g^k).val A.base=(g^t.val).val A.base
      rw [←pow_add,add]
    have bad : A.test (A.row (x r-u.1.val)) (A.tag (x u.2-u.1.val)) z := by
      apply (A.invariant (g^u.1.val) (fg _) _ _ _).mp
      rwa [reindex,movedZ]
    have eq := A.functional z (x u.2-u.1.val) (x r-u.1.val) k bad forced
    dsimp [x] at eq
    omega

private theorem late_marker_square (A : DiagonalMarkerFamily G F) (m : ℕ) (T : LateMarkerTable A m) :
    ∃S : RigidSquare G (A.tag 0) m, S.anchors.card≤F.card + m*(A.width+1) := by
  classical
  let coords : (Fin m × Fin A.width) ⊕ Fin m → α := Sum.elim (Function.uncurry T.left) T.right
  let D := F ∪ univ.image coords
  have cap : D.card ≤ F.card + m*(A.width+1) := (card_union_le ..).trans
    (Nat.add_le_add_left ((card_image_le (s:=univ) (f:=coords)).trans (by simp [Nat.mul_add])) _)
  refine ⟨⟨D,T.cell,T.mobile,?_⟩,cap⟩
  intro f hf u v mv
  have fixF : ∀a∈F,f.val a=a := fun a ha => hf a (mem_union_left _ ha)
  have fixL (r : Fin m) : f.val ∘ T.left r=T.left r := funext (fun z =>
    hf _ (mem_union_right _ (mem_image_of_mem coords (mem_univ (Sum.inl (r,z))))))
  have fixR (t : Fin m) : f.val (T.right t)=T.right t :=
    hf _ (mem_union_right _ (mem_image_of_mem coords (mem_univ (Sum.inr t))))
  have read (r t : Fin m) : A.test (T.left r) (T.cell u) (T.right t) ↔ A.test (T.left r) (T.cell v) (T.right t) := by
    have h := A.invariant f fixF (T.left r) (T.cell u) (T.right t)
    rw [fixL r,fixR t,mv] at h
    exact h.symm
  have hitU := (read u.2 u.1).mp ((T.active u u.2).mpr rfl)
  have hitV := (read v.2 v.1).mpr ((T.active v v.2).mpr rfl)
  have same : u.1=v.1 := le_antisymm (le_of_not_gt fun h => T.late v u.1 u.2 h hitU)
    (le_of_not_gt fun h => T.late u v.1 v.2 h hitV)
  rw [same] at hitU
  exact Prod.ext same ((T.active v u.2).mp hitU)

/-- A genuine diagonal marker family in the original action forces the
*full* labelled normalized lower exponential rate to infinity. -/
theorem diagonal_marker_liminf_top [Infinite α] (A : DiagonalMarkerFamily G F)
    (oligo : ∀n, Finite (TupleOrbits G α n)) : liminf (rootRate (tupleOrbitSeq G α)) atTop = ⊤ := by
  by_contra growth
  apply growth
  apply rigid_squares_liminf_top G (A.tag 0) oligo F.card (A.width+1)
  intro m
  obtain ⟨T⟩ := late_marker_table A oligo growth m
  exact late_marker_square A m T

#print axioms finite_growth_forbids_crossed_test
#print axioms diagonal_marker_liminf_top
end KiwiLean.R418
```

```text
START=2026-12-23T01:57:01Z
f66fa939646947ae99496f156fa307c71cb9963211810d2f4921af8d8135874c  KiwiLean/R418/DiagonalCrossedShifts.lean
'KiwiLean.R418.finite_growth_forbids_crossed_test' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R418.diagonal_marker_liminf_top' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT=0
END=2026-12-23T01:57:07Z
f66fa939646947ae99496f156fa307c71cb9963211810d2f4921af8d8135874c  KiwiLean/R418/DiagonalCrossedShifts.lean
849fdf289699d08cee1f2ce6240c72ae05dc1f0baa4611fcf65d3dfc35a34ee6  .lake/build/lib/lean/KiwiLean/R418/DiagonalCrossedShifts.olean
```

