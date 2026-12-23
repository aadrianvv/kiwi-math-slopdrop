# R418: strict actual unlabelled Cameron reduction and the unconditional finite-component theorem

Every shared local premise is supplied: all three singleton criteria from finite labelled liminf, actual anchored shuffle/contact/numerical bounds, true finite-exterior palettes on every genuine component (including isolated singleton classes), honest stabilizer twisting, cellular ordinary-series induction, and the final analytic root-limit step. Thus the original unlabelled limit holds without a classification condition whenever the genuine quotient is finite or recognised as structurally cellular. For an arbitrary oligomorphic group, the only external assumption in this terminal is that the actual infinite closed quotient with no parameter-defined singleton order and finite original-normalized quotient lower rate is cellular. The stronger joint first-order formulation in the separate labelled/classification archive reduces this to one independent countable structural trichotomy. Neither an unproved axiom nor an unrestricted full-result badge is asserted.

UTF-8 restore paths under `formalization/`, with one trailing newline per source. Witnessed strict Lean 4.35.0 replay; sources, emitted objects, receipts are paired by digest.

```json
{
  "flags": [
    "-j1",
    "-DwarningAsError=true",
    "--error=hasSorry"
  ],
  "results": [
    {
      "module": "GenuineComponentPalettes",
      "source_sha256": "61b9155ee20a7087cd0f698fdcc28229e09e90592e7c47dc2f526d1812bb25df",
      "object_sha256": "5e80f282417e068d4f764142a4d6a29d52dcac7e48dcb31bb3a12a61a445d744",
      "strict_log": "START=2026-12-23T02:37:55Z\n61b9155ee20a7087cd0f698fdcc28229e09e90592e7c47dc2f526d1812bb25df  KiwiLean/R418/GenuineComponentPalettes.lean\n'KiwiLean.R418.genuine_set_colours' depends on axioms: [propext, Classical.choice, Quot.sound]\n'KiwiLean.R418.genuine_tuple_colours' depends on axioms: [propext, Classical.choice, Quot.sound]\nEXIT=0\nEND=2026-12-23T02:37:59Z\n61b9155ee20a7087cd0f698fdcc28229e09e90592e7c47dc2f526d1812bb25df  KiwiLean/R418/GenuineComponentPalettes.lean\n5e80f282417e068d4f764142a4d6a29d52dcac7e48dcb31bb3a12a61a445d744  .lake/build/lib/lean/KiwiLean/R418/GenuineComponentPalettes.olean\n"
    },
    {
      "module": "UnlabelledLimitReduction",
      "source_sha256": "b124bcfeaea771741d2832bd4c16da637c22e80d4c9c66d990edd079f3e8a2da",
      "object_sha256": "097470fd7ac793b3a007a9302f9cfe3438e5eadbf72a0ff4a7fcb067371a3bb4",
      "strict_log": "START=2026-12-23T02:38:28Z\nb124bcfeaea771741d2832bd4c16da637c22e80d4c9c66d990edd079f3e8a2da  KiwiLean/R418/UnlabelledLimitReduction.lean\n'KiwiLean.R418.unlabelled_limit_from_quotient_classification' depends on axioms: [propext, Classical.choice, Quot.sound]\n'KiwiLean.R418.unlabelled_limit_of_cellular_components' depends on axioms: [propext, Classical.choice, Quot.sound]\nEXIT=0\nEND=2026-12-23T02:38:32Z\nb124bcfeaea771741d2832bd4c16da637c22e80d4c9c66d990edd079f3e8a2da  KiwiLean/R418/UnlabelledLimitReduction.lean\n097470fd7ac793b3a007a9302f9cfe3438e5eadbf72a0ff4a7fcb067371a3bb4  .lake/build/lib/lean/KiwiLean/R418/UnlabelledLimitReduction.olean\n"
    },
    {
      "module": "FiniteComponentLimits",
      "source_sha256": "25efe056aa1073a87636b65f492c0451dd96a47f7f65038ccaadc84ac5dde7e7",
      "object_sha256": "5dd9aaef4e03a73fe10157cead1d808905787c3251693632c0f7368ea0fc7579",
      "strict_log": "START=2026-12-23T02:38:46Z\n25efe056aa1073a87636b65f492c0451dd96a47f7f65038ccaadc84ac5dde7e7  KiwiLean/R418/FiniteComponentLimits.lean\n'KiwiLean.R418.unlabelled_limit_of_finitely_many_components' depends on axioms: [propext, Classical.choice, Quot.sound]\nEXIT=0\nEND=2026-12-23T02:38:50Z\n25efe056aa1073a87636b65f492c0451dd96a47f7f65038ccaadc84ac5dde7e7  KiwiLean/R418/FiniteComponentLimits.lean\n5dd9aaef4e03a73fe10157cead1d808905787c3251693632c0f7368ea0fc7579  .lake/build/lib/lean/KiwiLean/R418/FiniteComponentLimits.olean\n"
    }
  ]
}
```

## `KiwiLean/R418/GenuineComponentPalettes.lean`

```lean
import KiwiLean.R418.QuantitativeComponent
import KiwiLean.R418.ComponentAction
import KiwiLean.R418.TupleSetComparison
import KiwiLean.R418.SingletonDichotomy
import Mathlib.Data.Rat.Denumerable

/-! Instantiate the component palettes with the *actual* finite-chain
quotient from §6, including isolated singleton classes. The harmless
extra colour at every arity contributes an entire exp(z) to the EGF,
so no positivity assumption on the possibly-zero lower rate is needed. -/
namespace KiwiLean.R418
open Filter Finset
open scoped NNReal ENNReal
variable {α : Type*} [Infinite α] {G : Subgroup (Equiv.Perm α)}

/-- The only BL-level facts used on actual rational-indexed sequences.
They refer to literal orbit indiscernibility, not a local count, an
assembly/convergence estimate, or a putative limiting rate. -/
structure AssemblySingletonInputs (G : Subgroup (Equiv.Perm α)) : Prop where
  oneCut : ∀ I : ℚ ↪ α, OrbitIndiscernibleOn G I Set.univ ∅ → OneCutProfiles G I
  trivial : ∀ I : ℚ ↪ α, OrbitIndiscernibleOn G I Set.univ ∅ → EndlessTrivial G I

private theorem rational_endless_cofinite (E : Finset ℚ) : Endless ((↑E : Set ℚ)ᶜ) := by
  have low (x : ℚ) : ∃j∈(↑E : Set ℚ)ᶜ,j<x := by
    obtain ⟨j,hj,hE⟩ := ((Set.Iio_infinite x).sdiff E.finite_toSet).nonempty
    exact ⟨j,hE,hj⟩
  have high (x : ℚ) : ∃j∈(↑E : Set ℚ)ᶜ,x<j := by
    obtain ⟨j,hj,hE⟩ := ((Set.Ioi_infinite x).sdiff E.finite_toSet).nonempty
    exact ⟨j,hE,hj⟩
  obtain ⟨j,hj,_⟩ := low 0
  exact ⟨⟨j,hj⟩,fun x _ => ⟨low x,high x⟩⟩

private def F (G : Subgroup (Equiv.Perm α)) : Set (ℚ ↪ α) :=
  {I | OrbitIndiscernibleOn G I Set.univ ∅ ∧ NotAnIndiscernibleSet G I}

omit [Infinite α] in
private theorem F_invariant (I : ℚ ↪ α) (hI : I∈F G) (g : Equiv.Perm α) (hg : g∈G) : I.trans g.toEmbedding ∈ F G := by
  have move {n : ℕ} (v : Fin n → α) : MatchOrbit G ∅ v (g ∘ v) := ⟨g,hg,by simp,fun _=>rfl⟩
  refine ⟨fun n p q hp hq => (move (I ∘ p)).symm.trans ((hI.1 n p q hp hq).trans (move (I ∘ q))),?_⟩
  obtain ⟨n,w,σ,bad⟩ := hI.2
  exact ⟨n,w,σ,fun good => bad ((move (I ∘ w)).trans (good.trans (move ((I ∘ w) ∘ σ)).symm))⟩

private noncomputable def genuineSeq (H : AssemblySingletonInputs G) (I : ℚ ↪ α) (h : I∈F G) : PatchSequence G I where
  ind := h.1
  notSet := by obtain ⟨n,w,σ,bad⟩ := h.2; exact ⟨n,w,fun _=>Set.mem_univ _,σ,bad⟩
  triviality := fun E D single=>H.trivial I h.1 _ (rational_endless_cofinite E) D single
  cut := fun x _=>(H.oneCut I h.1 x).choose

omit [Infinite α] in
private theorem no_patch_isolated (P : Set (Set α)) {x y : α} (none : ∀T∈P,x∉T)
    (h : Relation.ReflTransGen (CommonPatch P) x y) : y=x := by
  induction h with
  | refl => rfl
  | tail _ e ih => obtain ⟨T,ht,hz,_⟩ := e; exact False.elim (none T ht (ih ▸ hz))

/-- The estimate is uniform over every genuine quotient component, not
only those classes that happen to contain a patch root. -/
theorem genuine_tuple_colours (G : Subgroup (Equiv.Perm α)) (H : AssemblySingletonInputs G)
    (oligo : ∀ n : ℕ, Finite (TupleOrbits G α n))
    (finite : liminf (rootRate (tupleOrbitSeq G α)) atTop≠⊤) (c : GenuineComponents G ℚ) (m : ℕ) :
    ∃ col : PatchTuples {x | componentOf G ℚ x=c} m → Fin (tupleAllowance G α m+1), ∀ v w,
      col v=col w → ExteriorTupleTypeEq G {x | componentOf G ℚ x=c} v.val w.val := by
  classical
  let P := genuineSequencePatches G ℚ
  let C := {x | componentOf G ℚ x=c}
  have self : componentOf G ℚ c.out=c := c.out_eq
  have shape : C={x | Relation.ReflTransGen (CommonPatch P) c.out x} := by
    ext x; change componentOf G ℚ x=c ↔ Relation.ReflTransGen (CommonPatch P) c.out x
    constructor
    · intro hx; exact (componentOf_eq_iff G ℚ _ _).mp (self.trans hx.symm)
    · intro hx; exact ((componentOf_eq_iff G ℚ _ _).mpr hx).symm.trans self
  by_cases root : ∃I∈F G,c.out∈PersistentPatch G (I : ℚ→α)
  · obtain ⟨I,hi,root⟩ := root
    have comp : CompressesInto G P C := by
      rw [shape]
      exact compresses_from_singleton_inputs (F G) F_invariant (genuineSeq H) (fun J hj=>H.oneCut J hj.1)
        (fun J hj=>H.trivial J hj.1) (fun J _ K _=>finite_labelled_liminf_no_double_break G oligo finite J K) oligo finite hi root
    have patches (T : Set α) (hT : T∈P) : PatchBound G T m (tupleAllowance G α m) := by
      obtain ⟨J,hJ,rfl⟩ := hT
      exact quantified_tuple_palette J (genuineSeq H J hJ) oligo finite m
    obtain ⟨col,correct⟩ := labelled_component_palette comp m (tupleAllowance G α m) patches
    exact ⟨fun v=>(col v).castSucc,fun v w eq=>(correct v w).mp (Fin.castSucc_inj.mp eq)⟩
  · have no : ∀T∈P,c.out∉T := by
      rintro _ ⟨I,hI,rfl⟩ h
      exact root ⟨I,hI,h⟩
    have only (x : α) (hx : x∈C) : x=c.out := no_patch_isolated P no ((Set.ext_iff.mp shape x).mp hx)
    refine ⟨fun _=>0,?_⟩
    intro v w _ D _
    refine ⟨1,G.one_mem,by simp,?_⟩
    intro j
    exact (only _ (v.property j)).trans (only _ (w.property j)).symm

/-- Unordered types in each actual component, with exact equivalence in
both directions as required for intrinsic palette transport. Finite
unlabelled lower rate alone pays for the separate labelled singleton
obstruction through the true tuple-to-set orbit comparison. -/
theorem genuine_set_colours [DecidableEq α] (G : Subgroup (Equiv.Perm α)) (H : AssemblySingletonInputs G)
    (oligo : ∀n,Finite (TupleOrbits G α n))
    (finite : liminf (rootRate (setOrbitSeq G α)) atTop≠⊤) (c : GenuineComponents G ℚ) (m : ℕ) :
    ∃ col : {s : Set.powersetCard α m // ∀x∈s.val,x∈({x | componentOf G ℚ x=c} : Set α)} → Fin (setAllowance G α m+1),
      ∀v w, col v=col w ↔ ExteriorSetTypeEq G {x | componentOf G ℚ x=c} v.val.val w.val.val := by
  classical
  let P := genuineSequencePatches G ℚ
  let C := {x | componentOf G ℚ x=c}
  have finiteL := ((labelled_liminf_le_unlabelled_liminf oligo).trans_lt (lt_top_iff_ne_top.mpr finite)).ne
  have setO (n) : Finite (SetOrbits G α n) := by
    let : Finite (TupleOrbits G α n) := oligo n
    exact set_orbits_finite_of_tuple_orbits n
  have self : componentOf G ℚ c.out=c := c.out_eq
  have shape : C={x | Relation.ReflTransGen (CommonPatch P) c.out x} := by
    ext x; change componentOf G ℚ x=c ↔ Relation.ReflTransGen (CommonPatch P) c.out x
    constructor
    · intro hx; exact (componentOf_eq_iff G ℚ _ _).mp (self.trans hx.symm)
    · intro hx; exact ((componentOf_eq_iff G ℚ _ _).mpr hx).symm.trans self
  by_cases root : ∃I∈F G,c.out∈PersistentPatch G (I : ℚ→α)
  · obtain ⟨I,hi,root⟩ := root
    have comp : CompressesInto G P C := by
      rw [shape]
      exact compresses_from_singleton_inputs (F G) F_invariant (genuineSeq H) (fun J hj=>H.oneCut J hj.1)
        (fun J hj=>H.trivial J hj.1) (fun J _ K _=>finite_labelled_liminf_no_double_break G oligo finiteL J K) oligo finiteL hi root
    have patches (T : Set α) (hT : T∈P) : ConfigBound G (fun s : Set.powersetCard α m => s.val) T (setAllowance G α m) := by
      obtain ⟨J,hJ,rfl⟩ := hT
      exact quantified_set_palette J (genuineSeq H J hJ) setO finite m
    obtain ⟨col,correct⟩ := unlabelled_component_palette comp m (setAllowance G α m) patches
    exact ⟨fun v=>(col v).castSucc,fun v w=>(Fin.castSucc_inj).trans (correct v w)⟩
  · have no : ∀T∈P,c.out∉T := by
      rintro _ ⟨I,hI,rfl⟩ h
      exact root ⟨I,hI,h⟩
    have only (x : α) (hx : x∈C) : x=c.out := no_patch_isolated P no ((Set.ext_iff.mp shape x).mp hx)
    refine ⟨fun _=>0,?_⟩
    intro v w
    have same : v.val.val=w.val.val := by
      by_cases hm : m=0
      · exact (card_eq_zero.mp (v.val.property.trans hm)).trans (card_eq_zero.mp (w.val.property.trans hm)).symm
      · have uni (s : {s : Set.powersetCard α m // ∀x∈s.val,x∈C}) : s.val.val={c.out} := by
          apply subset_antisymm (fun x hx=>mem_singleton.mpr (only x (s.property x hx)))
          apply singleton_subset_iff.mpr
          obtain ⟨x,hx⟩ := card_pos.mp (show 0<s.val.val.card from by rw [show s.val.val.card=m from s.val.property]; exact Nat.pos_of_ne_zero hm)
          rwa [←only x (s.property x hx)]
        exact (uni v).trans (uni w).symm
    constructor
    · intro _ D _
      refine ⟨1,G.one_mem,by simp,?_⟩
      intro z
      simpa only [Equiv.Perm.one_apply,exists_prop,exists_eq_right] using (show z∈v.val.val ↔ z∈w.val.val by rw [same])
    · intro _; rfl

#print axioms genuine_set_colours
#print axioms genuine_tuple_colours
end KiwiLean.R418
```

## `KiwiLean/R418/UnlabelledLimitReduction.lean`

```lean
import KiwiLean.R418.GenuineComponentPalettes
import KiwiLean.R418.EndlessTriviality
import KiwiLean.R418.ComponentOrderExclusion
import KiwiLean.R418.UnlabelledAssemblyEndpoint

/-! The unlabelled Cameron limit conditional on the cited independent
classification implication for the actual *component quotient action*. When using
the literature's countable-domain classification one first passes to the genuine
countable orbit trace; the conditional reduction itself does not impose countability.
All summability and twisting steps concern the real original set orbits. This
statement does not assert that the classification itself is proved here. -/
namespace KiwiLean.R418
open Filter Finset OccupiedSetPattern
open scoped NNReal ENNReal Topology
variable {α β : Type*} [DecidableEq α]

/-- The nontrivial structural input is needed only for an infinite genuine
component quotient whose own normalized lower tuple rate is finite
and whose singleton points cannot be ordered by a formula with finitely
many parameters. Finiteness of the lower rate and exclusion of that order are
deduced from the original hypotheses, not postulated at the Cameron endpoint.
After countable trace reduction the structure implication is required only in
countably infinite degree. -/
def QuotientCellularClassificationInput (G : Subgroup (Equiv.Perm α)) : Prop :=
  let Q := finiteAgreementClosure (componentAction G ℚ).range
  Infinite (GenuineComponents G ℚ) → (¬∃ (k : ℕ) (a : Fin k→GenuineComponents G ℚ) (U : ℕ→GenuineComponents G ℚ)
        (ψ : (actionLanguage Q).Formula (Fin k ⊕ Bool)), ∀ i j, comparisonAt Q ψ a (U i) (U j) ↔ i<j) →
      (liminf (rootRate (tupleOrbitSeq Q (GenuineComponents G ℚ))) atTop≠⊤) → CellularGenerated Q

/-- Literal unlabelled root limit, with the original unconditional
singleton criteria and the single, external BBH quotient-classification
implication. No local or global numerical orbit bound is hypothesized. -/
theorem unlabelled_limit_from_quotient_classification [Infinite α]
    (G : Subgroup (Equiv.Perm α)) (oligo : ∀n, Finite (TupleOrbits G α n))
    (classification : QuotientCellularClassificationInput G) :
    Tendsto (rootRate (setOrbitSeq G α)) atTop (𝓝 (liminf (rootRate (setOrbitSeq G α)) atTop)) := by
  classical
  apply root_rate_limit_of_series
  intro r hr
  let B := liminf (rootRate (setOrbitSeq G α)) atTop
  have finite : B≠⊤ := (hr.trans_le le_top).ne
  have setO (n) : Finite (SetOrbits G α n) := by
    let : Finite (TupleOrbits G α n) := oligo n
    exact set_orbits_finite_of_tuple_orbits n
  have one : 1<r := ENNReal.coe_lt_coe.mp ((actual_set_liminf_one_le G setO).trans_lt hr)
  have lower : B.toNNReal<r := by rwa [←ENNReal.coe_lt_coe,ENNReal.coe_toNNReal finite]
  have small : (B.toNNReal:ℝ)*((r⁻¹:ℝ≥0):ℝ)<1 := by
    rw [NNReal.coe_inv,←div_eq_mul_inv,div_lt_one (show 0<(r:ℝ) from zero_lt_one.trans one)]
    exact_mod_cast lower
  have finiteL := ((labelled_liminf_le_unlabelled_liminf oligo).trans_lt (lt_top_iff_ne_top.mpr finite)).ne
  let H : AssemblySingletonInputs G := ⟨fun I h=>finite_labelled_liminf_one_cut G oligo finiteL I h,
    fun I h=>finite_labelled_liminf_endless_trivial G oligo finiteL I h⟩
  let π := componentOf G ℚ
  let ρ := componentAction G ℚ
  let Q := finiteAgreementClosure ρ.range
  have contains : ρ.range≤Q := le_finiteAgreementClosure _
  have none : ¬∃ (k : ℕ) (a : Fin k→GenuineComponents G ℚ) (U : ℕ→GenuineComponents G ℚ)
      (ψ : (actionLanguage Q).Formula (Fin k ⊕ Bool)), ∀ i j, comparisonAt Q ψ a (U i) (U j) ↔ i<j := by
    rintro ⟨k,a,U,ψ,sort⟩
    exact finiteL (component_order_implies_liminf_top G oligo Q contains a U ψ sort)
  have qlow : liminf (rootRate (tupleOrbitSeq Q (GenuineComponents G ℚ))) atTop ≤
      liminf (rootRate (tupleOrbitSeq G α)) atTop := by
    apply liminf_le_liminf (Eventually.of_forall ?_)
    intro n
    let : Finite (TupleOrbits G α n) := oligo n
    apply ENNReal.coe_le_coe.mpr
    apply NNReal.rpow_le_rpow _ (by positivity)
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast component_orbit_count_le G ℚ Q contains n
  have cellular : CellularGenerated Q := by
    rcases finite_or_infinite (GenuineComponents G ℚ) with f|f
    · let := f
      exact .finite Q
    · exact classification f none (qlow.trans_lt (lt_top_iff_ne_top.mpr finiteL)).ne
  let K (j : ℕ) := setAllowance G α j+1
  have bound (c) (j : ℕ) : Nonempty (ExteriorSetPalette G (cells π c) j↪Fin (K j)) := by
    obtain ⟨col,hc⟩ := genuine_set_colours G H oligo finite c j
    exact ⟨intrinsicPaletteEmbedding col hc⟩
  have result := partition_set_series_of_cellular G π ρ (fun _ _=>rfl) setO K (fun c j=>(bound c j).some)
    cellular r⁻¹ (inv_lt_one_of_one_lt₀ one) (local_set_allowance_series G r⁻¹ (inv_lt_one_of_one_lt₀ one) small)
  simpa only [div_eq_mul_inv,inv_pow] using result

/-- A structural recognition of the actual component action suffices, even if the
degree of the original action is uncountable. No arbitrary-structure classification
is invoked in this positive case. -/
theorem unlabelled_limit_of_cellular_components [Infinite α] (G : Subgroup (Equiv.Perm α))
    (oligo : ∀n,Finite (TupleOrbits G α n)) (C : CellularGenerated (finiteAgreementClosure (componentAction G ℚ).range)) :
    Tendsto (rootRate (setOrbitSeq G α)) atTop (𝓝 (liminf (rootRate (setOrbitSeq G α)) atTop)) :=
  unlabelled_limit_from_quotient_classification G oligo (fun _ _ _=>C)

#print axioms unlabelled_limit_from_quotient_classification
#print axioms unlabelled_limit_of_cellular_components
end KiwiLean.R418
```

## `KiwiLean/R418/FiniteComponentLimits.lean`

```lean
import KiwiLean.R418.UnlabelledLimitReduction

/-! No external classification is needed with a finite genuine quotient: the closed
component group is structurally cellular by the finite constructor. All local estimates
and the actual ordinary set assembly are inherited from the preceding real-action chain. -/
namespace KiwiLean.R418
open Filter
open scoped ENNReal Topology
variable {α : Type*} [Infinite α] [DecidableEq α]

/-- The actual, unlabelled set-orbit root limit in the finite-component case, without
a classification hypothesis. The original degree need not be countable. -/
theorem unlabelled_limit_of_finitely_many_components (G : Subgroup (Equiv.Perm α))
    [Finite (GenuineComponents G ℚ)] (oligo : ∀n,Finite (TupleOrbits G α n)) :
    Tendsto (rootRate (setOrbitSeq G α)) atTop (𝓝 (liminf (rootRate (setOrbitSeq G α)) atTop)) :=
  unlabelled_limit_of_cellular_components G oligo (.finite _)

#print axioms unlabelled_limit_of_finitely_many_components
end KiwiLean.R418
```
