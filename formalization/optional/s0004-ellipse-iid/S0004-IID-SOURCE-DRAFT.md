# S0004: literal iid convex-position law and complementary-chain fibres

**Portable Kiwi-authored Lean source checkpoint**, not an end-to-end ellipse badge. The modules below start from independent normalized two-dimensional Lebesgue samples and the genuine `ConvexIndependent ℝ p` event, not an assumed conditional chain identity. Source blocks have the paths and hashes of the individual UTF-8 files. The temporary compilation artifacts are neither included nor required to inspect the proof.

## Provenance and replay boundary

- Lean `leanprover/lean4:v4.35.0`; mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Strict replay used `lean -j1 -DwarningAsError=true --error=hasSorry`. A pass requires successful exit and its corresponding current module object. Only `[propext, Classical.choice, Quot.sound]` was printed for each named audited passing endpoint; kernel checks are not inferred from source inspection or finite tests. Historic draft comments may predate a passing module; the numbered status snapshot below is authoritative.
- All Lean blocks here are original Kiwi campaign work. `OrderedSubset` was developed in the parallel ellipse lane and strictly replayed with one explicit coercion repair in the iid lane. This archive does not copy mathlib, XTT or Jonathan Ho sources. Reuse normal Kiwi project imports and their license notices. For `SteinerIID` and `StrictTransfer`, the companion original optional ellipse modules are a separate source collection and are not assumed compiled.
- The AF-independent geometric frontier (`IIDDisintegration` through `MovingAxis`) and the independent analytic pair `S0004ProbContinuity` → `OrderTypeLaw` need no external Alexandrov–Fenchel, Brunn–Minkowski, or Prékopa–Leindler development. For the later profile route, use the separate project-provenance directions for [ordinary AF/extrusion at 35a6b975](https://github.com/xttglobal/alexandrov-fenchel-equality/tree/35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5) and the existing [Jonathan Ho port at 29768f8b](https://github.com/hojonathanho/isoperimetric/tree/29768f8beeaf17295cdf3853d37da35d7e2b0a5f), with their licenses/notices. No theorem about an arbitrary-body global maximizer or affine equality case is claimed here.

## Kernel status at snapshot


- **IIDDisintegration**: strict PASS; `iidLaw_eq_restrict`, `polygonProb_ordered`.
- **OrientedHull**: strict PASS; `convexIndependent_iff_sides`, `ae_noThree_fixed_ends`.
- **OrderedSubset**: strict PASS; `selectedChain_eq_image`.
- **ConditionalChains**: strict PASS; `flattenedEvent_iff_cell`.
- **ConditionalMass**: strict PASS; `flattened_volume`, `conditional_probability`.
- **MovingAxis**: strict PASS; `polygonProb_endpoint_chain_law`, `sampleHeights_preserving`, `labelledFibre_endpoint_chain_mass`.
- **PhysicalIntegral**: strict PASS; `slab_area_eq`, `labelledFibre_eq_endpointAverage`.
- **SteinerIID**: source only; no successful strict check for this version.
- **OrderTypeLaw**: strict PASS; `ordinateLaw_actual_hull`, `polygonProb_lt_of_one_fibre`, `labelledFibre_eq_widths_cube`, `continuousAt_normalized_labelledFibre`.
- **StrictTransfer**: source only; no successful strict check for this version.

Separate companion source (in the ellipse physical/global archive): `S0004ProbContinuity.lean`, strict PASS for `positive_volume_orderType_gap` with only the standard three axioms, SHA-256 `55ab6b249e32506d02108e05c0fb6dea26c28dbe0b8510dcb43ba8390fa47238`.
Separate, AF-free companion source (in the ellipse physical/global archive): `S0004FibreData.lean`, strict PASS; original definition of assignmentMass (no extra axiom); SHA-256 `9c77f4c32180dab599a7026b8841a74f6c2140c2df98cb257e34a7a9c514a464`.
Separate, AF-free companion source (in the ellipse physical/global archive): `S0004PhysicalCeilings.lean`, strict PASS; rectAssignment_integrable, with only the standard three axioms; SHA-256 `4f4dad7dfab894fd951c45dc2f7c9e592461806159978b84aced4f318c85a91e`.

## Exact scope and adversarial audit

Check the chain-cell volume formula for the true event that every labelled sample in ℝ² lies outside the convex hull of all other samples. Do not equate its probability with an orientational surrogate by definition.

- **Abscissa sorting.** IIDDisintegration starts from product normalized planar Lebesgue measure, proves that convex independence is open via compact barycentric-weight simplices, and disintegrates by the Cartesian x/y isomorphism. The x-ties are proper hyperplanes (zero ambient Lebesgue mass), and unique strictly increasing sorting gives exactly n!, not 1/n!, on the ordered domain. No measurable data-dependent sorting map required: a finite sum over all permutations is used. Division by area^n is performed exactly once.
- **Fixed endpoint conditioning.** Merely observing that the unconditional probability of three collinear samples is zero would not suffice after fixing endpoint values. For each sorted triple i<j<k, j is interior; the linear determinant as a function of its ordinate has coefficient x_k−x_i≠0. After subtracting the endpoint joining line, both extremes are fixed at zero. The kernel of each determinant remains a proper hyperplane on the m **interior** heights. Finite union remains null for every choice of fixed endpoint deviations. Strict positive widths are needed if one asks for a product *normalized* conditional uniform law; the corresponding unnormalized formula allows zero widths. The n=2/m=0 hyperplane assertion is vacuous and every valid chamber in dimension zero has mass one.
- **Genuine hull event.** At site j, if there are bracketing chords on both sides, the two intersection ordinates lie in the convex hull of the other points and their vertical segment contains the site. Conversely same-sign strict inequalities between all bracketing secants give a separating affine functional, including an endpoint with an empty set of secants on one side. Thus no hidden polygon-simplicity or star-shapedness premise is used. Choosing the upper subset by y_i>0 after flattening is forced by the determinant with both extremes. All adjacencies in each selected chain follow. In reverse a nonnegative concave majorant, equal at each selected site and above all opposite-sign ordinates, proves all bracketing inequalities, not just comparisons to immediate same-chain neighbors. General position upgrades weak to strict.
- **Closed chains ≠ disjoint event cells.** A noncollinear implication is essential. On three equally spaced points with ordinate `(7,10,13)`, the genuine middle point is not extreme yet its flattened height is zero and both closed upper/lower chain assignments accept it. This explicitly refutes a pointwise/all-tuples identity. Distinct signed assignments can overlap only at a differing coordinate whose ordinate is zero. Such hyperplanes have zero volume. Thus equality of measures and a.e. equality are correct. There is no additional factor `|S|! |Sᶜ|!`: the global x-order was already fixed, each subset is enumerated in its induced order, and its coordinate permutation/reflection has absolute Jacobian one. Weak vs strict ceiling constraints at box faces are harmless where conversion is used. Even the empty/whole-subset terms are genuine finite product measures, not discarded special cases.
- **Moving baseline.** The subtracted axis is the line through the two *sampled* endpoint heights, not the physical graph midline. For fixed end heights, affine subtraction preserves all oriented determinants, including triples involving neither extreme. Jointly the coordinate map is a permutation followed by a triangular shear `(p,z) ↦ (p,z + B(p))`; conditional z-translations preserve Lebesgue measure for every p, hence product Lebesgue measure is preserved. If parametrized by deviations from band centers, add a fixed two-dimensional translation on endpoints. Both chains use the same p, so integral of their product is retained rather than a false product of endpoint expectations. The physical band at each interior x becomes `−V_i ≤ z_i ≤ U_i`; for a convex body the endpoint-to-endpoint segment itself lies in it, which supplies U,V≥0.
- **Conditional/strict global transfer.** The singleton clustered abscissa tuple has zero volume. A strict order-type gap persists by continuity at this tuple; finite strict inequalities keep nearby abscissae ordered, and every coordinate stays in the physical projection's interior. Widths are positive throughout this neighborhood. This positive restricted volume, together with non-strict monotonicity on all sorted fibres and finite normalized integrals, gives a strict global comparison for n≥4. An area zero band cannot be normalized by the formulas. Neither affine equality among global maximizers nor the AF theorem itself is a consequence of this audit.

The independent finite calculation is not part of kernel certification. It tested 23,091 general-position hull samples in dimensions n=3…9, excluded 1,409 tied configurations, included a two-endpoint zero-dimensional chain, and checked 1,003 exact two-dimensional fibre areas and 360 exact whole-Jacobian determinants. The symmetric four-point fibre has unnormalized area 3 and conditional probability 3/4.

## Shortest isolated replay

Assume the Kiwi foundation build is available. If not, the AF-independent topological order (14 Kiwi modules, aside from mathlib) is: `IIDDisintegration`, `OrientedHull`, `KiwiLean.S0004.ClusterVolume`, `KiwiLean.S0004.GreenDeterminant`, `KiwiLean.S0004.MinkowskiChains`, `KiwiLean.S0004.ChainGeometry`, `KiwiLean.S0004.GreenChains`, `KiwiLean.S0004.Projection`, `KiwiLean.S0004.OrderedSubset`, `KiwiLean.S0004.PolygonalCluster`, `KiwiLean.S0004.ClusterAveraging`, `ConditionalChains`, `ConditionalMass`, `MovingAxis`. Unqualified optional modules must be on the Lean search path. To add the explicit product-normalized unit-cube law and positive-neighborhood strict integration without AF, build `S0004ProbContinuity` → `OrderTypeLaw`. The new profile-data split makes `S0004FibreData` → `S0004PhysicalCeilings` → `PhysicalIntegral` AF-free as well; check these modules separately. For the last two profile applications, build `S0004SteinerFibre` and `S0004StrictPhysical` with their full, pinned dependencies, then use `SteinerIID` and finally `StrictTransfer` (also imports `OrderTypeLaw`). No Git or repository credential required for replay after sources and mathlib objects are present.

## Source files

### `optional/s0004-ellipse-iid/IIDDisintegration.lean`

`SHA-256 53d19f7c9c39430a85462fb9e15c5cf8d86781d013b082bcba7382ec799c5f24`

```lean
import Mathlib.Analysis.Convex.Independent
import Mathlib.Analysis.Convex.Combination
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.ConditionalProbability
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-! Source continuation, not yet checked. The random event below is the true
convex independence of the *iid planar samples*. Lebesgue disintegration and
exchangeability then produce the ordered-abscissa formula without ever
requiring a measurable choice of the sorting permutation. -/
namespace KiwiLean.S0004.IID
open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal BigOperators

abbrev Plane := ℝ×ℝ

/-- Finite convex independence, using precisely the convex hull of all other samples. -/
theorem convexIndependent_iff_omit {ι : Type*} (p : ι→Plane) :
    ConvexIndependent ℝ p ↔ ∀ i, p i ∉ convexHull ℝ (range (fun j : {k // k≠i} => p j)) := by
  constructor
  · intro h i hi
    have mem : p i∈convexHull ℝ (p '' {j | j≠i}) :=
      (convexHull_mono (by rintro _ ⟨j,rfl⟩; exact ⟨j.val,j.property,rfl⟩)) hi
    exact (h _ i mem) rfl
  · intro h s i hp
    by_contra hn
    apply h i
    apply convexHull_mono _ hp
    rintro _ ⟨j,hj,rfl⟩
    exact ⟨⟨j,fun hh => hn (hh ▸ hj)⟩,rfl⟩

private def weights (ι : Type*) [Fintype ι] : Set (ι→ℝ) :=
  {w | (∀ i, 0≤w i) ∧ ∑ i,w i=1}

private theorem compact_weights (ι : Type*) [Fintype ι] : IsCompact (weights ι) := by
  classical
  have hc : IsClosed (weights ι) := by
    have h : weights ι = (⋂ i, {w : ι→ℝ | 0≤w i}) ∩ {w : ι→ℝ | ∑ i, w i=1} := by
      ext w; simp [weights]
    rw [h]
    exact (isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))).inter
      (isClosed_eq (by fun_prop) continuous_const)
  apply IsCompact.of_isClosed_subset (isCompact_Icc (a:=(0 : ι→ℝ)) (b:=1)) hc
  intro w hw
  refine ⟨hw.1,fun i => ?_⟩
  have hi := Finset.single_le_sum (f:=w) (fun j _ => hw.1 j) (Finset.mem_univ i)
  change w i ≤ (1 : ℝ)
  simpa only [hw.2] using hi

private theorem convexHull_iff_weights {ι : Type*} [Fintype ι] (p : ι→Plane) (q : Plane) :
    q∈convexHull ℝ (range p) ↔ ∃ w : weights ι, ∑ i, w.val i • p i = q := by
  classical
  rw [convexHull_range_eq_exists_affineCombination]
  constructor
  · rintro ⟨s,w,hw,ht,hq⟩
    let v : ι→ℝ := fun i=>if i∈s then w i else 0
    have h0 (i) : 0≤v i := by by_cases hi : i∈s <;> simp [v,hi,hw]
    have h1 : ∑ i,v i=1 := by simpa [v,Finset.sum_ite_mem] using ht
    use ⟨v,h0,h1⟩
    rw [Finset.affineCombination_eq_linear_combination _ _ _ ht] at hq
    simpa [v,ite_smul,Finset.sum_ite_mem] using hq
  · rintro ⟨w,hw⟩
    refine ⟨Finset.univ,w.val,fun i _ => w.2.1 i,w.2.2,?_⟩
    rwa [Finset.affineCombination_eq_linear_combination _ _ _ w.2.2]

/-- Convex independence is open even in configurations with tied x or y
coordinates. No general-position hypothesis is used for measurability. -/
theorem isOpen_convexIndependent {ι : Type*} [Fintype ι] :
    IsOpen {p : ι→Plane | ConvexIndependent ℝ p} := by
  classical
  have hclosed (i : ι) :
      IsClosed {p : ι→Plane | p i ∈ convexHull ℝ (range (fun j : {k // k≠i} => p j))} := by
    let J := {k : ι // k≠i}
    let W := ↥(weights J)
    let : CompactSpace W := isCompact_iff_compactSpace.mp (compact_weights J)
    let C : Set ((ι→Plane)×W) := {z | (∑ j : J, z.2.val j • z.1 j.val)=z.1 i}
    have cont (j : J) : Continuous (fun z : (ι→Plane)×W => z.2.val j • z.1 j.val) :=
      ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)).smul
        ((continuous_apply j.val).comp continuous_fst)
    have hc : IsClosed C := isClosed_eq (continuous_finsetSum _ (fun j _=>cont j))
      ((continuous_apply i).comp continuous_fst)
    have e : Prod.fst '' C = {p : ι→Plane | p i∈convexHull ℝ (range (fun j : J => p j))} := by
      ext p
      rw [Set.mem_ofPred_eq,convexHull_iff_weights]
      constructor
      · rintro ⟨⟨u,w⟩,hw,rfl⟩; exact ⟨w,hw⟩
      · rintro ⟨w,hw⟩; exact ⟨(p,w),hw,rfl⟩
    rw [← e]
    exact isClosedMap_fst_of_compactSpace _ hc
  have e : {p : ι→Plane | ConvexIndependent ℝ p} =
      ⋂ i, {p : ι→Plane | p i ∈ convexHull ℝ (range (fun j : {k // k≠i} => p j))}ᶜ := by
    ext p; simp [convexIndependent_iff_omit]
  rw [e]
  exact isOpen_iInter_of_finite (fun i => (hclosed i).isOpen_compl)

def labelledFibre {n : ℕ} (K : Set Plane) (x : Fin n→ℝ) : Set (Fin n→ℝ) :=
  {y | (∀ i, (x i,y i)∈K) ∧ ConvexIndependent ℝ (fun i => (x i,y i))}

noncomputable def iidLaw (n : ℕ) (K : Set Plane) : Measure (Fin n→Plane) :=
  Measure.pi (fun _ => ProbabilityTheory.cond volume K)

noncomputable def polygonProb (n : ℕ) (K : Set Plane) : ℝ≥0∞ :=
  iidLaw n K {p | ConvexIndependent ℝ p}

theorem iidLaw_eq_restrict (n : ℕ) {K : Set Plane} (hK : MeasurableSet K)
    (hp : volume K≠0) (hf : volume K≠⊤) :
    iidLaw n K = (volume K)⁻¹^n •
      (volume : Measure (Fin n→Plane)).restrict (univ.pi (fun _ => K)) := by
  let : IsProbabilityMeasure (ProbabilityTheory.cond volume K) := cond_isProbabilityMeasure_of_finite hp hf
  unfold iidLaw
  apply Measure.pi_eq
  intro s hs
  rw [Measure.smul_apply,Measure.restrict_apply (MeasurableSet.univ_pi hs),
    ← Set.pi_inter_distrib]
  change (volume K)⁻¹^n * Measure.pi (fun _ : Fin n => (volume : Measure Plane))
      (univ.pi (fun i => s i ∩ K)) = _
  rw [Measure.pi_pi]
  simp only [cond_apply hK,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,Set.inter_comm K]

theorem measurable_fibre_pair {n : ℕ} {K : Set Plane} (hK : MeasurableSet K) :
    MeasurableSet {z : (Fin n→ℝ)×(Fin n→ℝ) | z.2∈labelledFibre K z.1} := by
  let P (z : (Fin n→ℝ)×(Fin n→ℝ)) : Fin n→Plane := fun i => (z.1 i,z.2 i)
  have m : Measurable P := Measurable.of_eval (fun i =>
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd))
  have eq : {z : (Fin n→ℝ)×(Fin n→ℝ) | z.2∈labelledFibre K z.1} =
      P ⁻¹' (univ.pi (fun _ => K) ∩ {p : Fin n→Plane | ConvexIndependent ℝ p}) := by
    ext z; simp [P,labelledFibre,Set.mem_pi]
  rw [eq]
  exact m ((MeasurableSet.univ_pi fun _ => hK).inter isOpen_convexIndependent.measurableSet)

theorem measurable_labelledFibre {n : ℕ} {K : Set Plane} (hK : MeasurableSet K) :
    Measurable (fun x : Fin n→ℝ => volume (labelledFibre K x)) :=
  measurable_measure_prodMk_left (measurable_fibre_pair hK)

/-- Exact iid planar convex-hull probability, conditional on labelled
abscissae, including the normalization of all n uniform planar draws. -/
theorem polygonProb_labelled (n : ℕ) {K : Set Plane} (hK : MeasurableSet K)
    (hp : volume K≠0) (hf : volume K≠⊤) :
    polygonProb n K = (volume K)⁻¹^n * ∫⁻ x : Fin n→ℝ, volume (labelledFibre K x) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)
  have hE : MeasurePreserving e volume volume := volume_measurePreserving_arrowProdEquivProdArrow _ _ _
  let B : Set ((Fin n→ℝ)×(Fin n→ℝ)) := {z | z.2∈labelledFibre K z.1}
  have hm : MeasurableSet B := measurable_fibre_pair hK
  rw [polygonProb,iidLaw_eq_restrict n hK hp hf,Measure.smul_apply,
    Measure.restrict_apply isOpen_convexIndependent.measurableSet,smul_eq_mul]
  congr 1
  have eq : {p : Fin n→Plane | ConvexIndependent ℝ p} ∩ univ.pi (fun _ => K) = e ⁻¹' B := by
    ext p
    change (ConvexIndependent ℝ p ∧ p∈univ.pi (fun _ => K)) ↔
      (∀ i, ((p i).1,(p i).2)∈K) ∧ ConvexIndependent ℝ (fun i => ((p i).1,(p i).2))
    simp [Set.mem_pi,and_comm]
  rw [eq,hE.measure_preimage hm.nullMeasurableSet]
  exact Measure.prod_apply hm

private lemma coe_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin n=>ℝ) σ.symm) = fun x => x ∘ σ := by
  funext x i
  simpa using (MeasurableEquiv.piCongrLeft_apply_apply σ.symm (β:=fun _ : Fin n=>ℝ) x (σ i))

theorem measurePerm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun x : Fin n→ℝ => x ∘ σ) volume volume := by
  rw [←coe_perm σ]; exact volume_measurePreserving_piCongrLeft _ _

theorem fibre_perm {n : ℕ} (K : Set Plane) (x : Fin n→ℝ) (σ : Equiv.Perm (Fin n)) :
    volume (labelledFibre K (x ∘ σ))=volume (labelledFibre K x) := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ.symm
  have he : MeasurePreserving e volume volume := volume_measurePreserving_piCongrLeft _ _
  have E : e ⁻¹' labelledFibre K (x ∘ σ) = labelledFibre K x := by
    change (⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin n=>ℝ) σ.symm)) ⁻¹' _=_
    rw [coe_perm]
    ext y
    change ((∀ i, (x (σ i), y (σ i)) ∈ K) ∧ ConvexIndependent ℝ ((fun i => (x i,y i)) ∘ σ)) ↔ _
    constructor
    · rintro ⟨h,c⟩
      exact ⟨fun i => by simpa using h (σ.symm i),by simpa [Function.comp_def] using c.comp_embedding σ.symm.toEmbedding⟩
    · rintro ⟨h,c⟩; exact ⟨fun i=>h (σ i),c.comp_embedding σ.toEmbedding⟩
  rw [← he.measure_preimage_equiv (s:=labelledFibre K (x ∘ σ)),E]

private theorem ae_eval_injective (n : ℕ) : ∀ᵐ x : Fin n→ℝ ∂volume, Function.Injective x := by
  classical
  have h (i j : Fin n) (hij : i≠j) : ∀ᵐ x : Fin n→ℝ ∂volume, x i≠x j := by
    let T : (Fin n→ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (R:=ℝ) (φ:=fun _ : Fin n=>ℝ) i - LinearMap.proj (R:=ℝ) (φ:=fun _ : Fin n=>ℝ) j
    have ht : T.ker≠⊤ := by
      intro t
      have hm : (Pi.single i (1:ℝ) : Fin n→ℝ)∈T.ker := t.symm ▸ Submodule.mem_top
      change (Pi.single i (1:ℝ) : Fin n→ℝ) i-(Pi.single i (1:ℝ) : Fin n→ℝ) j=0 at hm
      simp [hij.symm] at hm
    have h0 := Measure.addHaar_submodule volume T.ker ht
    rw [ae_iff]
    have e : {x : Fin n→ℝ | ¬ x i≠x j} = (T.ker : Set (Fin n→ℝ)) := by
      ext x; change ¬x i≠x j ↔ x i-x j=0; simp [sub_eq_zero]
    rwa [e]
  have H : ∀ᵐ x : Fin n→ℝ ∂volume, ∀ i j, i≠j → x i≠x j := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
    by_cases h' : i=j
    · exact .of_forall fun _ hne => (hne h').elim
    · exact (h i j h').mono fun _ hv _ => hv
  filter_upwards [H] with x hx
  intro i j hij
  by_contra hn
  exact hx i j hn hij

def ordered (n : ℕ) : Set (Fin n→ℝ) := {x | StrictMono x}

theorem measurable_ordered (n : ℕ) : MeasurableSet (ordered n) := by
  classical
  have E : ordered n = ⋂ i : Fin n, ⋂ j : Fin n,
      (if i<j then {x : Fin n→ℝ | x i<x j} else univ) := by
    ext x; simp [ordered,StrictMono]
  rw [E]; apply MeasurableSet.iInter; intro i; apply MeasurableSet.iInter; intro j
  split_ifs
  · exact measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
  · exact MeasurableSet.univ

/-- The factor n! is proved by the a.e. unique order of distinct abscissae,
not posited as an order-statistics density. -/
theorem ordered_lintegral (n : ℕ) (f : (Fin n→ℝ)→ℝ≥0∞) (hf : Measurable f)
    (perm : ∀ x (σ : Equiv.Perm (Fin n)), f (x ∘ σ)=f x) :
    (∫⁻x, f x) = (n.factorial:ℝ≥0∞) * ∫⁻ x in ordered n, f x := by
  classical
  let g := (ordered n).indicator f
  have hg : Measurable g := hf.indicator (measurable_ordered n)
  have eq : (fun x => f x) =ᵐ[volume] (fun x => ∑ σ : Equiv.Perm (Fin n), g (x ∘ σ)) := by
    filter_upwards [ae_eval_injective n] with x hx
    let τ := Tuple.sort x
    have sm : StrictMono (x ∘ τ) := (Tuple.monotone_sort x).strictMono_of_injective (hx.comp τ.injective)
    have ex (σ : Equiv.Perm (Fin n)) (h : x ∘ σ ∈ ordered n) : σ=τ := by
      apply Equiv.ext; intro i
      exact hx (congrFun (Tuple.unique_monotone h.monotone sm.monotone) i)
    rw [Finset.sum_eq_single τ]
    · rw [show g (x ∘ τ)=f (x ∘ τ) from indicator_of_mem sm _,perm]
    · intro σ _ hn
      exact indicator_of_notMem (fun hh=>hn (ex σ hh)) _
    · simp
  calc _ = ∫⁻ x : Fin n→ℝ, ∑ σ : Equiv.Perm (Fin n), g (x ∘ σ) := lintegral_congr_ae eq
       _ = ∑ σ : Equiv.Perm (Fin n), ∫⁻ x : Fin n→ℝ, g (x ∘ σ) :=
         lintegral_finsetSum _ (fun σ _ => hg.comp (measurePerm σ).measurable)
       _ = _ := by
         simp_rw [(measurePerm _).lintegral_comp hg]
         simp [g,lintegral_indicator (measurable_ordered n),Fintype.card_perm,nsmul_eq_mul]

theorem polygonProb_ordered (n : ℕ) {K : Set Plane} (hK : MeasurableSet K)
    (hp : volume K≠0) (hf : volume K≠⊤) :
    polygonProb n K = (volume K)⁻¹^n * (n.factorial:ℝ≥0∞) *
      ∫⁻ x in ordered n, volume (labelledFibre K x) := by
  rw [polygonProb_labelled n hK hp hf,ordered_lintegral n _ (measurable_labelledFibre hK) (fibre_perm K),mul_assoc]

#print axioms iidLaw_eq_restrict
#print axioms polygonProb_ordered

end KiwiLean.S0004.IID
```

### `optional/s0004-ellipse-iid/OrientedHull.lean`

`SHA-256 e6ddc74268aec5c8233b4f5d2904216c5417a05f3fefa45c64f34f8b816ea953`

```lean
import IIDDisintegration
import Mathlib.Order.CountableDenseLinearOrder

/-! A finite sorted planar sample is in true convex position iff, at each
abscissa, all bracketing triples have the same strict orientation. No hull
algorithm, upper-hull witness, or separation oracle is assumed. The finite
bracketing test subsequently identifies the actual selected concave chains. -/
namespace KiwiLean.S0004.IID
open Set MeasureTheory Function
open scoped ENNReal BigOperators
noncomputable section
variable {n : ℕ}

def turn (x y : Fin n→ℝ) (i j k : Fin n) : ℝ :=
  (x k-x i)*y j-(x k-x j)*y i-(x j-x i)*y k
def UpperAt (x y : Fin n→ℝ) (j : Fin n) : Prop :=
  ∀ i k, i<j → j<k → 0<turn x y i j k
def NoThree (x y : Fin n→ℝ) : Prop := ∀ i j k, i<j → j<k → turn x y i j k≠0

lemma turn_smul (x y : Fin n→ℝ) (a : ℝ) (i j k : Fin n) :
    turn x (a • y) i j k = a*turn x y i j k := by simp [turn]; ring
lemma turn_neg (x y : Fin n→ℝ) (i j k : Fin n) :
    turn x (-y) i j k = -(turn x y i j k) := by simp [turn]; ring
lemma turn_sub_affine (x y : Fin n→ℝ) (a b : ℝ) (i j k : Fin n) :
    turn x (fun h => y h-(a*x h+b)) i j k = turn x y i j k := by unfold turn; ring

private def slope (x y : Fin n→ℝ) (i j : Fin n) : ℝ := (y j-y i)/(x j-x i)
private def chord (x y : Fin n→ℝ) (i j k : Fin n) : ℝ :=
  ((x k-x j)*y i+(x j-x i)*y k)/(x k-x i)

private lemma chord_point_mem {C : Set Plane} (hC : Convex ℝ C)
    (x y : Fin n→ℝ) (hx : StrictMono x) {i j k : Fin n} (hi : i<j) (hk : j<k)
    (p : (x i,y i)∈C) (q : (x k,y k)∈C) : (x j,chord x y i j k)∈C := by
  let a := (x k-x j)/(x k-x i)
  let b := (x j-x i)/(x k-x i)
  have D := sub_pos.mpr (hx (hi.trans hk))
  have A : 0≤a := div_nonneg (sub_pos.mpr (hx hk)).le D.le
  have B : 0≤b := div_nonneg (sub_pos.mpr (hx hi)).le D.le
  have S : a+b=1 := by dsimp [a,b]; field_simp [D.ne']; ring
  have H := hC p q A B S
  convert H using 1
  apply Prod.ext
  · change x j = a*x i+b*x k
    dsimp [a,b]; field_simp [D.ne']; ring
  · change chord x y i j k = a*y i+b*y k
    dsimp [a,b,chord]; ring

private lemma vertical_mem {C : Set Plane} (hC : Convex ℝ C) {t l m r : ℝ}
    (hl : (t,l)∈C) (hr : (t,r)∈C) (hlm : l<m) (hmr : m<r) : (t,m)∈C := by
  let a := (r-m)/(r-l)
  let b := (m-l)/(r-l)
  have D := sub_pos.mpr (hlm.trans hmr)
  have A : 0≤a := div_nonneg (sub_pos.mpr hmr).le D.le
  have B : 0≤b := div_nonneg (sub_pos.mpr hlm).le D.le
  have S : a+b=1 := by dsimp [a,b]; field_simp [D.ne']; ring
  have H := hC hl hr A B S
  convert H using 1
  apply Prod.ext
  · change t=a*t+b*t; rw [← add_mul,S,one_mul]
  · change m=a*l+b*r; dsimp [a,b]; field_simp [D.ne']; ring

/-- At each upper knot the interval of strict supporting slopes is nonempty,
including endpoints where one of the two comparison sets is empty. -/
private lemma supporting_slope (x y : Fin n→ℝ) (hx : StrictMono x) (j : Fin n)
    (h : UpperAt x y j) : ∃ c : ℝ, ∀ i, i≠j → y i-c*x i < y j-c*x j := by
  classical
  let R := (Finset.univ.filter (fun k : Fin n=>j<k)).image (slope x y j)
  let L := (Finset.univ.filter (fun i : Fin n=>i<j)).image (fun i=>slope x y i j)
  have H (r) (hr : r∈R) (l) (hl : l∈L) : r<l := by
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hl
    have hik := (Finset.mem_filter.mp hi).2
    have hjk := (Finset.mem_filter.mp hk).2
    have T := h i k hik hjk
    dsimp [slope]
    rw [div_lt_div_iff₀ (sub_pos.mpr (hx hjk)) (sub_pos.mpr (hx hik))]
    dsimp [turn] at T; nlinarith only [T]
  obtain ⟨c,hR,hL⟩ := Order.exists_between_finsets R L H
  use c
  intro i hi
  rcases lt_or_gt_of_ne hi with hi | hi
  · have Hc := hL _ (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩)
    have Hc' := (lt_div_iff₀ (sub_pos.mpr (hx hi))).mp Hc
    nlinarith only [Hc']
  · have Hc := hR _ (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩)
    have Hc' := (div_lt_iff₀ (sub_pos.mpr (hx hi))).mp Hc
    nlinarith only [Hc']

private lemma excludes_hull (x y : Fin n→ℝ) (hx : StrictMono x) (j : Fin n) (a : ℝ)
    (h : UpperAt x (a • y) j) :
    (x j,y j)∉convexHull ℝ (range (fun k : {k // k≠j} => (x k.val,y k.val))) := by
  obtain ⟨c,hc⟩ := supporting_slope x _ hx j h
  let F : Plane→ₗ[ℝ]ℝ := a • LinearMap.snd ℝ ℝ ℝ - c • LinearMap.fst ℝ ℝ ℝ
  have inc : range (fun k : {k // k≠j} => (x k.val,y k.val)) ⊆ {p | F p < F (x j,y j)} := by
    rintro _ ⟨k,rfl⟩; exact hc k.val k.property
  have sub := convexHull_min inc (convex_halfSpace_lt (f:=F) ⟨F.map_add,F.map_smul⟩ _)
  exact fun hp => lt_irrefl (F (x j,y j)) (sub hp)

/-- Literal convex independence of all n sampled points is characterized by
a finite list of oriented triples. Both implications are geometric proofs. -/
theorem convexIndependent_iff_sides (x y : Fin n→ℝ) (hx : StrictMono x) (hg : NoThree x y) :
    ConvexIndependent ℝ (fun i => (x i,y i)) ↔ ∀ j, UpperAt x y j ∨ UpperAt x (-y) j := by
  rw [convexIndependent_iff_omit]
  constructor
  · intro hn j
    by_contra hb
    push Not at hb
    obtain ⟨i,k,hi,hk,ha⟩ : ∃ i k, ∃ (_ : i<j) (_ : j<k), turn x y i j k≤0 := by
      simpa only [UpperAt,not_forall,Classical.not_imp,not_lt] using hb.1
    obtain ⟨l,r,hl,hr,hd⟩ : ∃ l r, ∃ (_ : l<j) (_ : j<r), turn x (-y) l j r≤0 := by
      simpa only [UpperAt,not_forall,Classical.not_imp,not_lt] using hb.2
    rw [turn_neg] at hd
    have hp : turn x y i j k<0 := lt_of_le_of_ne ha (hg i j k hi hk)
    have hq : 0<turn x y l j r := lt_of_le_of_ne (by linarith) (hg l j r hl hr).symm
    let C := convexHull ℝ (range (fun k : {k // k≠j} => (x k.val,y k.val)))
    have hC : Convex ℝ C := convex_convexHull _ _
    have mem (i : Fin n) (hi : i≠j) : (x i,y i)∈C :=
      subset_convexHull ℝ _ ⟨⟨i,hi⟩,rfl⟩
    have hA := chord_point_mem hC x y hx hi hk (mem i hi.ne) (mem k hk.ne')
    have hB := chord_point_mem hC x y hx hl hr (mem l hl.ne) (mem r hr.ne')
    apply hn j
    apply vertical_mem hC hB hA
    · dsimp [chord]; rw [div_lt_iff₀ (sub_pos.mpr (hx (hl.trans hr)))]
      dsimp [turn] at hq; nlinarith only [hq]
    · dsimp [chord]; rw [lt_div_iff₀ (sub_pos.mpr (hx (hi.trans hk)))]
      dsimp [turn] at hp; nlinarith only [hp]
  · intro H j
    rcases H j with h | h
    · exact excludes_hull x y hx j 1 (by simpa using h)
    · exact excludes_hull x y hx j (-1) (by simpa using h)

variable {m : ℕ}

/-- The two fixed extreme heights are zero after subtracting their joining
line; these are not random interior coordinates. -/
def midSite (i : Fin m) : Fin (m+2) := ⟨i.val+1,by omega⟩
def pad (y : Fin m→ℝ) (j : Fin (m+2)) : ℝ :=
  if h : 0<j.val ∧ j.val<m+1 then y ⟨j.val-1,by omega⟩ else 0
@[simp] lemma pad_first (y : Fin m→ℝ) : pad y 0=0 := by simp [pad]
@[simp] lemma pad_last (y : Fin m→ℝ) : pad y (Fin.last (m+1))=0 := by simp [pad]
@[simp] lemma pad_mid (y : Fin m→ℝ) (i : Fin m) : pad y (midSite i)=y i := by
  simp [pad,midSite,show i.val+1<m+1 by omega]

private def padLinear (m : ℕ) : (Fin m→ℝ) →ₗ[ℝ] (Fin (m+2)→ℝ) where
  toFun := pad
  map_add' f g := by
    funext j; by_cases h : 0<j.val ∧ j.val<m+1
    · simp only [Pi.add_apply,pad,dite_eq_left h]
    · simp only [Pi.add_apply,pad,dite_eq_right h,add_zero]
  map_smul' a f := by
    funext j; by_cases h : 0<j.val ∧ j.val<m+1
    · simp only [Pi.smul_apply,pad,dite_eq_left h,RingHom.id_apply]
    · simp only [Pi.smul_apply,pad,dite_eq_right h,smul_zero]

private lemma pad_single_ne (u : Fin m) (j : Fin (m+2)) (h : j≠midSite u) :
    pad (Pi.single u (1:ℝ)) j=0 := by
  unfold pad; split
  · rename_i hj
    have hne : (⟨j.val-1,by omega⟩ : Fin m)≠u := by
      intro hh; apply h; apply Fin.ext; have H := congrArg Fin.val hh
      change j.val-1=u.val at H; change j.val=u.val+1; omega
    exact Pi.single_eq_of_ne (M:=fun _ : Fin m=>ℝ) hne 1
  · rfl

/-- Even after conditioning on BOTH extreme heights, every collinear
triple of the flattened configuration is a proper linear hyperplane
of the m interior-height coordinates (the middle coefficient is nonzero). -/
theorem ae_noThree_fixed_ends (x : Fin (m+2)→ℝ) (hx : StrictMono x) :
    ∀ᵐ y : Fin m→ℝ ∂volume, NoThree x (pad y) := by
  classical
  change ∀ᵐ y : Fin m→ℝ ∂volume, ∀ i j k, i<j → j<k → turn x (pad y) i j k≠0
  rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j; rw [ae_all_iff]; intro k
  by_cases hi : i<j <;> by_cases hk : j<k
  · have hi' : i.val<j.val := hi
    have hk' : j.val<k.val := hk
    let u : Fin m := ⟨j.val-1,by omega⟩
    have eu : j=midSite u := Fin.ext (by dsimp [midSite,u]; omega)
    let T : (Fin m→ℝ) →ₗ[ℝ] ℝ :=
      (((x k-x i) • LinearMap.proj j - (x k-x j) • LinearMap.proj i -
        (x j-x i) • LinearMap.proj k) : (Fin (m+2)→ℝ) →ₗ[ℝ] ℝ).comp (padLinear m)
    have ht : T.ker≠⊤ := by
      intro hh
      have hm : (Pi.single u (1:ℝ) : Fin m→ℝ) ∈ T.ker := hh.symm ▸ Submodule.mem_top
      change (x k-x i)*pad (Pi.single u 1) j-(x k-x j)*pad (Pi.single u 1) i-
        (x j-x i)*pad (Pi.single u 1) k=0 at hm
      rw [pad_single_ne u i (by rw [← eu]; exact hi.ne),pad_single_ne u k (by rw [← eu]; exact hk.ne'),
        eu,pad_mid,Pi.single_eq_same,mul_one,mul_zero,mul_zero,sub_zero,sub_zero] at hm
      exact (sub_ne_zero.mpr (hx (hi.trans hk)).ne') hm
    have hv : ∀ᵐ y : Fin m→ℝ ∂volume, turn x (pad y) i j k≠0 := by
      rw [ae_iff]
      simp only [not_not]
      have eq : {y : Fin m→ℝ | turn x (pad y) i j k=0} = (T.ker : Set (Fin m→ℝ)) := by ext y; rfl
      rw [eq]; exact Measure.addHaar_submodule volume T.ker ht
    exact hv.mono fun _ hy _ _ => hy
  · exact .of_forall fun _ _ H => (hk H).elim
  · exact .of_forall fun _ H _ => (hi H).elim
  · exact .of_forall fun _ H _ => (hi H).elim

#print axioms convexIndependent_iff_sides
#print axioms ae_noThree_fixed_ends
end
end KiwiLean.S0004.IID
```

### `KiwiLean/S0004/OrderedSubset.lean`

`SHA-256 1b7b39595237c983a7ca50d4d4d56de58ce6614956023bd543017700019b4824`

```lean
import KiwiLean.S0004.Projection
import Mathlib.Data.Finset.Sort

/-! Choose the ordered coarse knot sequence explicitly for any finite subset.
No choice of an increasing parametrization, or proof that it exists, is left to
the caller of the projection theorem. -/
namespace KiwiLean.S0004
open Set
variable {m : ℕ}

/-- Index the sampled endpoints and selected interior positions in order,
continuing monotonically beyond the right endpoint for the chain API. -/
noncomputable def selectedIndex (s : Finset (Fin m)) : ℕ → ℕ
  | 0 => 0
  | r+1 => if h : r<s.card then (s.orderEmbOfFin rfl ⟨r,h⟩).val+1 else m+1+(r-s.card)

lemma selectedIndex_strictMono (s : Finset (Fin m)) : StrictMono (selectedIndex s) := by
  apply strictMono_nat_of_lt_succ
  intro r
  cases r with
  | zero => simp only [selectedIndex]; split <;> omega
  | succ r =>
    by_cases h : r<s.card
    · by_cases h' : r+1<s.card
      · have ho := (s.orderEmbOfFin rfl).strictMono (show (⟨r,h⟩ : Fin s.card) < ⟨r+1,h'⟩ by exact Nat.lt_succ_self _)
        change ((s.orderEmbOfFin rfl) ⟨r,h⟩).val < ((s.orderEmbOfFin rfl) ⟨r+1,h'⟩).val at ho
        simpa only [selectedIndex,dite_eq_left h,dite_eq_left h',Nat.add_lt_add_iff_right] using ho
      · simp only [selectedIndex,dite_eq_left h,dite_eq_right h']
        have ht := (s.orderEmbOfFin rfl ⟨r,h⟩).isLt
        omega
    · have h' : ¬r+1<s.card := by omega
      simp only [selectedIndex,dite_eq_right h,dite_eq_right h']; omega

@[simp] lemma selectedIndex_last (s : Finset (Fin m)) : selectedIndex s (s.card+1)=m+1 := by
  simp [selectedIndex]

@[simp] lemma selectedIndex_interior (s : Finset (Fin m)) (i : Fin s.card) :
    selectedIndex s (i.val+1) = (s.orderEmbOfFin rfl i).val+1 := by
  simp [selectedIndex,i.isLt]

/-- Actual sorted restricted chain. As a `Set` of height coordinates it can be
measured directly, even for the empty selection and collapsed ceilings. -/
noncomputable def selectedChain (x : ℕ → ℝ) (U : Fin m → ℝ) (s : Finset (Fin m)) : Set (Fin s.card → ℝ) :=
  PolygonalPoly (x ∘ selectedIndex s) (fun i => U (s.orderEmbOfFin rfl i))

/-- All input data are common endpoint knots, the full ceiling, and the subset.
Both inclusions of the *actual* coordinate projection now follow with no lifting
or coarse-parametrization assumptions. -/
theorem selectedChain_eq_image (x : ℕ → ℝ) (hx : StrictMono x) (U : Fin m → ℝ)
    (hU₀ : ∀ i, 0≤U i) (hU : ConcaveChain x U) (s : Finset (Fin m)) :
    (fun y : Fin m → ℝ => fun i : Fin s.card => y (s.orderEmbOfFin rfl i)) '' PolygonalPoly x U =
      selectedChain x U s := by
  apply polygonalPoly_project x (x ∘ selectedIndex s) hx (hx.comp (selectedIndex_strictMono s))
    (s.orderEmbOfFin rfl) rfl _ _ U hU₀ hU
  · simp
  · intro j; simp

#print axioms selectedChain_eq_image
end KiwiLean.S0004
```

### `optional/s0004-ellipse-iid/ConditionalChains.lean`

`SHA-256 a5a6c075b0de3a89f0b0123118831a89c3b91edd8edd7fb5299a3b13e8053411`

```lean
import OrientedHull
import KiwiLean.S0004.OrderedSubset
import KiwiLean.S0004.ClusterAveraging

/-! Exact §1 for fixed ordered abscissae and fixed extreme heights. The
geometric event is not defined to be the sum of assignments: it is true
convex independence in ℝ² and is proved equal to that sum with actual
Lebesgue measure. No properties of Alexandrov–Fenchel are used. -/
namespace KiwiLean.S0004.IID
open MeasureTheory Set Function
open scoped ENNReal BigOperators
variable {m : ℕ}

def absc (m : ℕ) (x : ℕ→ℝ) (i : Fin (m+2)) := x i.val
lemma absc_strict {x : ℕ→ℝ} (hx : StrictMono x) : StrictMono (absc m x) :=
  fun _ _ h=>hx h

lemma site_cases (r : Fin (m+2)) :
    r=0 ∨ r=Fin.last (m+1) ∨ ∃ i : Fin m, r=midSite i := by
  by_cases h : r.val=0
  · exact Or.inl (Fin.ext h)
  by_cases k : r.val=m+1
  · exact Or.inr (Or.inl (Fin.ext k))
  · exact Or.inr (Or.inr ⟨⟨r.val-1,by omega⟩,Fin.ext (by dsimp [midSite]; omega)⟩)

@[simp] lemma pad_neg (y : Fin m→ℝ) : pad (-y) = -pad y := by
  funext i; simp only [Pi.neg_apply,pad]; split <;> simp

noncomputable def pick (s : Finset (Fin m)) (y : Fin m→ℝ) : Fin s.card→ℝ :=
  fun j=>y (s.orderEmbOfFin rfl j)

private lemma pick_surj {s : Finset (Fin m)} {u : Fin m} (hu : u∈s) :
    ∃ k : Fin s.card, s.orderEmbOfFin rfl k=u := by
  change u∈range (s.orderEmbOfFin rfl)
  rwa [Finset.range_orderEmbOfFin]

noncomputable def embedKnot (s : Finset (Fin m)) (r : Fin (s.card+2)) : Fin (m+2) :=
  ⟨selectedIndex s r.val,by
    have H := (selectedIndex_strictMono s).monotone (show r.val≤s.card+1 by omega)
    rw [selectedIndex_last] at H; omega⟩

lemma embedKnot_mono (s : Finset (Fin m)) : StrictMono (embedKnot s) :=
  fun _ _ h=>(selectedIndex_strictMono s) h
@[simp] lemma embedKnot_zero (s : Finset (Fin m)) : embedKnot s 0=0 := Fin.ext rfl
@[simp] lemma embedKnot_last (s : Finset (Fin m)) :
    embedKnot s (Fin.last (s.card+1))=Fin.last (m+1) := Fin.ext (selectedIndex_last s)
@[simp] lemma embedKnot_mid (s : Finset (Fin m)) (i : Fin s.card) :
    embedKnot s (midSite i)=midSite (s.orderEmbOfFin rfl i) := Fin.ext (selectedIndex_interior s i)

lemma pad_pick (s : Finset (Fin m)) (y : Fin m→ℝ) (r : Fin (s.card+2)) :
    pad (pick s y) r = pad y (embedKnot s r) := by
  rcases site_cases r with rfl | rfl | ⟨i,rfl⟩ <;> simp [pick]

private lemma pos_forces_upper (x : ℕ→ℝ) (hx : StrictMono x) (y : Fin m→ℝ)
    (side : ∀j, UpperAt (absc m x) (pad y) j ∨ UpperAt (absc m x) (-pad y) j)
    (u : Fin m) (hu : 0 < y u) : UpperAt (absc m x) (pad y) (midSite u) := by
  rcases side (midSite u) with H|H
  · exact H
  · have hh := H 0 (Fin.last (m+1)) (show (0:Fin (m+2)) < midSite u by change 0 < u.val+1; omega)
      (show midSite u < Fin.last (m+1) by change u.val+1 < m+1; omega)
    rw [turn_neg] at hh
    simp only [turn,pad_last,pad_first,pad_mid,mul_zero,sub_zero] at hh
    change 0 < -((x (m+1)-x 0)*y u) at hh
    exact (not_lt_of_ge (neg_nonpos.mpr (mul_pos (sub_pos.mpr (hx (by omega))) hu).le) hh).elim

private lemma selected_from_sides (x : ℕ→ℝ) (hx : StrictMono x) (y U : Fin m→ℝ)
    (side : ∀j, UpperAt (absc m x) (pad y) j ∨ UpperAt (absc m x) (-pad y) j)
    (s : Finset (Fin m)) (h : ∀u∈s, 0 < y u ∧ y u≤U u) :
    pick s y ∈ selectedChain x U s := by
  refine ⟨fun i=>⟨(h _ (s.orderEmbOfFin_mem rfl i)).1.le,(h _ (s.orderEmbOfFin_mem rfl i)).2⟩,?_⟩
  intro i
  let l : Fin (s.card+2) := ⟨i.val,by omega⟩
  let r : Fin (s.card+2) := ⟨i.val+2,by omega⟩
  have H := pos_forces_upper x hx y side (s.orderEmbOfFin rfl i) (h _ (s.orderEmbOfFin_mem rfl i)).1
  have HL : embedKnot s l < midSite (s.orderEmbOfFin rfl i) := by
    rw [← embedKnot_mid]; apply embedKnot_mono; change i.val < i.val+1; omega
  have HR : midSite (s.orderEmbOfFin rfl i) < embedKnot s r := by
    rw [← embedKnot_mid]; apply embedKnot_mono; change i.val+1 < i.val+2; omega
  have T := H _ _ HL HR
  have p : pad (pick s y) l = prevHeight (pick s y) i := by
    dsimp [l,pad,prevHeight]; by_cases hi : 0 < i.val <;> simp [hi,i.isLt.le]
  have q : pad (pick s y) r = nextHeight (pick s y) i := by
    dsimp [r,pad,nextHeight]
    by_cases h' : i.val+1 < s.card
    · simp [h',show i.val+2 < s.card+1 by omega]
    · simp [h',show ¬i.val+2 < s.card+1 by omega]
  rw [← embedKnot_mid s i] at T
  simp only [turn,← pad_pick,p,q,pad_mid] at T
  change (x (selectedIndex s (i.val+2))-x (selectedIndex s (i.val+1)))*prevHeight (pick s y) i+
    (x (selectedIndex s (i.val+1))-x (selectedIndex s i.val))*nextHeight (pick s y) i ≤
    (x (selectedIndex s (i.val+2))-x (selectedIndex s i.val))*(pick s y i)
  change 0 < (x (selectedIndex s (i.val+2))-x (selectedIndex s i.val))*(pick s y i)-
    (x (selectedIndex s (i.val+2))-x (selectedIndex s (i.val+1)))*prevHeight (pick s y) i-
    (x (selectedIndex s (i.val+1))-x (selectedIndex s i.val))*nextHeight (pick s y) i at T
  linarith

/-- All samples are below a single globally concave graph passing through
precisely the prescribed upper sample knots and the two ends. -/
private lemma majorant (x : ℕ→ℝ) (hx : StrictMono x) (y U : Fin m→ℝ) (s : Finset (Fin m))
    (chain : pick s y∈selectedChain x U s) (hother : ∀i∉s, y i≤0) :
    ∃ f : ℝ→ℝ, AboveChords f ∧ (∀ r, pad y r ≤ f (absc m x r)) ∧
      ∀ i∈s, f (absc m x (midSite i))=y i := by
  obtain ⟨f,hf,ha,hb,hs⟩ := exists_aboveChords_extension (x ∘ selectedIndex s)
    (hx.comp (selectedIndex_strictMono s)) (pick s y) (fun i=>(chain.1 i).1) chain.2
  have fa : f (x 0)=0 := ha
  have fb : f (x (m+1))=0 := by simpa [Function.comp_def] using hb
  have sites (i : Fin m) (hi : i∈s) : f (x (i.val+1))=y i := by
    obtain ⟨k,rfl⟩ := pick_surj hi
    simpa [Function.comp_def,pick] using hs k
  refine ⟨f,hf,?_,sites⟩
  intro r
  rcases site_cases r with rfl | rfl | ⟨u,rfl⟩
  · simpa [absc] using fa.ge
  · simpa [absc] using fb.ge
  · rw [pad_mid]; change y u≤f (x (u.val+1))
    by_cases h : u∈s
    · exact (sites u h).ge
    · exact (hother u h).trans (hf.interior_nonneg (hx (by omega)) (hx (by omega)) fa fb)

private lemma upper_of_chain (x : ℕ→ℝ) (hx : StrictMono x) (y U : Fin m→ℝ)
    (s : Finset (Fin m)) (chain : pick s y∈selectedChain x U s) (hother : ∀i∉s, y i≤0)
    (hg : NoThree (absc m x) (pad y)) (u : Fin m) (hu : u∈s) :
    UpperAt (absc m x) (pad y) (midSite u) := by
  obtain ⟨f,hf,maj,sites⟩ := majorant x hx y U s chain hother
  intro i k hi hk
  let a := absc m x i
  let t := absc m x (midSite u)
  let b := absc m x k
  have A : a < t := absc_strict hx hi
  have B : t < b := absc_strict hx hk
  have h1 := mul_le_mul_of_nonneg_left (maj i) (sub_pos.mpr B).le
  have h2 := mul_le_mul_of_nonneg_left (maj k) (sub_pos.mpr A).le
  have h3 := hf A B; change (b-t)*f a+(t-a)*f b≤(b-a)*f t at h3
  have h4 : f t=y u := sites u hu
  have weak : 0≤turn (absc m x) (pad y) i (midSite u) k := by
    unfold turn; rw [pad_mid]
    change 0≤(b-a)*y u-(b-t)*pad y i-(t-a)*pad y k
    rw [h4] at h3; linarith
  exact lt_of_le_of_ne weak (hg i _ k hi hk).symm

def heightBox (U V y : Fin m→ℝ) : Prop := ∀ i, -V i≤y i ∧ y i≤U i
noncomputable def cell (x : ℕ→ℝ) (U V : Fin m→ℝ) (s : Finset (Fin m)) : Set (Fin m→ℝ) :=
  {y | pick s y∈selectedChain x U s ∧ pick sᶜ (-y)∈selectedChain x V sᶜ}

noncomputable def flattenedEvent (x : ℕ→ℝ) (U V : Fin m→ℝ) : Set (Fin m→ℝ) :=
  {y | heightBox U V y ∧ ConvexIndependent ℝ (fun i : Fin (m+2) => (absc m x i,pad y i))}

lemma cell_sign {x : ℕ→ℝ} {y U V : Fin m→ℝ} {s : Finset (Fin m)}
    (h : y∈cell x U V s) (i : Fin m) :
    (i∈s → 0≤y i ∧ y i≤U i) ∧ (i∉s → y i≤0 ∧ -V i≤y i) := by
  constructor
  · intro hm; obtain ⟨j,rfl⟩ := pick_surj hm; exact h.1.1 j
  · intro hm; obtain ⟨j,rfl⟩ := pick_surj (Finset.mem_compl.mpr hm)
    have H := h.2.1 j
    change 0≤ -(y _) ∧ -(y _)≤V _ at H; constructor <;> linarith [H.1,H.2]

/-- At fixed endpoints this is the exact conditional upper/lower chain
classification for the true convex hull, outside explicitly null collinearities. -/
theorem flattenedEvent_iff_cell (x : ℕ→ℝ) (hx : StrictMono x) (U V y : Fin m→ℝ)
    (hU : ∀ i,0≤U i) (hV : ∀i,0≤V i) (hg : NoThree (absc m x) (pad y)) :
    y∈flattenedEvent x U V ↔ ∃ s : Finset (Fin m), y∈cell x U V s := by
  classical
  have hg' : NoThree (absc m x) (pad (-y)) := by
    intro i j k hi hk; simpa [pad_neg,turn_neg] using hg i j k hi hk
  constructor
  · rintro ⟨box,conv⟩
    have two := (convexIndependent_iff_sides _ _ (absc_strict hx) hg).mp conv
    have two' : ∀j, UpperAt (absc m x) (pad (-y)) j ∨ UpperAt (absc m x) (-pad (-y)) j := by
      intro j; simpa [pad_neg] using (two j).symm
    let s := Finset.univ.filter (fun i => 0 < y i)
    refine ⟨s,selected_from_sides x hx y U two s (fun i hi=>⟨(Finset.mem_filter.mp hi).2,(box i).2⟩),
      selected_from_sides x hx (-y) V two' sᶜ ?_⟩
    intro i hi
    have H : ¬0 < y i := by simpa [s] using hi
    have hne : y i≠0 := by
      intro he
      have hh := hg 0 (midSite i) (Fin.last (m+1))
        (show (0:Fin (m+2)) < midSite i by change 0 < i.val+1; omega)
        (show midSite i < Fin.last (m+1) by change i.val+1 < m+1; omega)
      simp [turn,he] at hh
    exact ⟨neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt H) hne),by change -y i≤V i; linarith [(box i).1]⟩
  · rintro ⟨s,hs⟩
    refine ⟨?_,(convexIndependent_iff_sides _ _ (absc_strict hx) hg).mpr ?_⟩
    · intro i
      by_cases h : i∈s
      · obtain ⟨a,b⟩ := (cell_sign hs i).1 h; exact ⟨(neg_nonpos.mpr (hV i)).trans a,b⟩
      · obtain ⟨a,b⟩ := (cell_sign hs i).2 h; exact ⟨b,a.trans (hU i)⟩
    · intro j
      rcases site_cases j with rfl | rfl | ⟨u,rfl⟩
      · exact Or.inl fun i k hi _ => (Fin.not_lt_zero i hi).elim
      · exact Or.inl fun i k _ hk => (not_lt_of_ge (Fin.le_last k) hk).elim
      · by_cases h : u∈s
        · exact Or.inl (upper_of_chain x hx y U s hs.1 (fun i hi=>((cell_sign hs i).2 hi).1) hg u h)
        · right; rw [← pad_neg]
          exact upper_of_chain x hx (-y) V sᶜ hs.2 (fun i hi=>neg_nonpos.mpr
            ((cell_sign hs i).1 (by simpa using hi)).1) hg' u (Finset.mem_compl.mpr h)

#print axioms flattenedEvent_iff_cell
end KiwiLean.S0004.IID
```

### `optional/s0004-ellipse-iid/ConditionalMass.lean`

`SHA-256 5e92799bd9bd220fd0c805f189a7435c5a05e7ca761d80a7ee24e8f5c6e89c51`

```lean
import ConditionalChains
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! No change-of-variables determinant is asserted: enumerating a subset
and its complement and reflecting the lower coordinates really preserve
the relevant product Lebesgue measures, including dimension zero. -/
namespace KiwiLean.S0004.IID
open Set MeasureTheory Function
open scoped ENNReal BigOperators
variable {m : ℕ}

private lemma selected_meas (x : ℕ→ℝ) (hx : StrictMono x) (U : Fin m→ℝ) (s : Finset (Fin m)) :
    MeasurableSet (selectedChain x U s) := by
  unfold selectedChain
  rw [polygonalPoly_eq (hx.comp (selectedIndex_strictMono s))]
  have H (A : Fin s.card→Fin s.card→ℝ) (W : Fin s.card→ℝ) :
      MeasurableSet (ChainPoly A W) := by
    have E : ChainPoly A W = ⋂ i, {z : Fin s.card→ℝ | 0≤z i} ∩ {z | z i≤W i} ∩
        {z | neighbor A z i≤z i} := by
      ext z; simp only [ChainPoly,mem_ofPred_eq,mem_iInter,mem_inter_iff,and_assoc]
    rw [E]; exact MeasurableSet.iInter fun i => ((measurableSet_le measurable_const
      (measurable_pi_apply i)).inter (measurableSet_le (measurable_pi_apply i) measurable_const)).inter
      (measurableSet_le (continuous_neighbor A i).measurable (measurable_pi_apply i))
  exact H _ _

lemma reindex_preserving {ι ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι≃ι') :
    MeasurePreserving (fun z : ι'→ℝ => z ∘ e) volume volume := by
  have eq : ⇑(MeasurableEquiv.piCongrLeft (fun _ : ι=>ℝ) e.symm) = fun z=>z ∘ e := by
    funext z i
    simpa using (MeasurableEquiv.piCongrLeft_apply_apply e.symm (β:=fun _ : ι=>ℝ) z (e i))
  rw [←eq]; exact volume_measurePreserving_piCongrLeft _ _

private lemma split_signed_preserving (s : Finset (Fin m)) :
    MeasurePreserving (fun y : Fin m→ℝ => (pick s y,pick sᶜ (-y)))
      volume ((volume : Measure (Fin s.card→ℝ)).prod (volume : Measure (Fin sᶜ.card→ℝ))) := by
  classical
  let L : Fin s.card≃↥s := (s.orderIsoOfFin rfl).toEquiv
  let R : Fin sᶜ.card≃{i : Fin m // i∉s} :=
    (sᶜ.orderIsoOfFin rfl).toEquiv.trans (Equiv.subtypeEquivRight (fun i=>Finset.mem_compl))
  let e : (Fin s.card⊕Fin sᶜ.card)≃Fin m := (Equiv.sumCongr L R).trans (Equiv.sumCompl (fun i=>i∈s))
  have P := reindex_preserving e
  have A := measurePreserving_sumPiEquivProdPi (fun _ : Fin s.card⊕Fin sᶜ.card=>(volume : Measure ℝ))
  have N := Measure.measurePreserving_neg (volume : Measure (Fin sᶜ.card→ℝ))
  have H := ((MeasurePreserving.id (volume : Measure (Fin s.card→ℝ))).prod N).comp (A.comp P)
  exact H

theorem volume_cell (x : ℕ→ℝ) (hx : StrictMono x) (U V : Fin m→ℝ) (s : Finset (Fin m)) :
    volume (cell x U V s) = volume (selectedChain x U s)*volume (selectedChain x V sᶜ) := by
  let f (y : Fin m→ℝ) := (pick s y,pick sᶜ (-y))
  change volume (f ⁻¹' (selectedChain x U s ×ˢ selectedChain x V sᶜ))=_
  rw [(split_signed_preserving s).measure_preimage ((selected_meas x hx U s).prod
    (selected_meas x hx V sᶜ)).nullMeasurableSet,Measure.prod_prod]

private lemma cells_ae_disjoint (x : ℕ→ℝ) (U V : Fin m→ℝ) :
    Pairwise (AEDisjoint (volume : Measure (Fin m→ℝ)) on cell x U V) := by
  classical
  intro s t hst
  have hNZ : ∀ᵐ y : Fin m→ℝ ∂volume, ∀ i, y i≠0 :=
    ae_all_iff.mpr fun i => Measure.ae_eval_ne (fun _ : Fin m=>volume) i 0
  have HA : ∀ᵐ y : Fin m→ℝ ∂volume, y∉cell x U V s ∩ cell x U V t := by
    filter_upwards [hNZ] with y hy
    intro hyc
    apply hst
    ext i; constructor
    · intro hi; by_contra hk
      exact hy i (le_antisymm ((cell_sign hyc.2 i).2 hk).1 ((cell_sign hyc.1 i).1 hi).1)
    · intro hi; by_contra hk
      exact hy i (le_antisymm ((cell_sign hyc.1 i).2 hk).1 ((cell_sign hyc.2 i).1 hi).1)
  simpa only [AEDisjoint,not_not,Set.ofPred_mem_eq] using ae_iff.mp HA

/-- Equation (1) with Lebesgue measure on the actual m conditional
heights and the actual convex hull of all m+2 planar sample points. -/
theorem flattened_volume (x : ℕ→ℝ) (hx : StrictMono x) (U V : Fin m→ℝ)
    (hu : ∀i,0≤U i) (hv : ∀i,0≤V i) :
    volume (flattenedEvent x U V) =
      ∑ s : Finset (Fin m), volume (selectedChain x U s)*volume (selectedChain x V sᶜ) := by
  classical
  have ae : flattenedEvent x U V =ᵐ[volume] ⋃ s : Finset (Fin m), cell x U V s := by
    filter_upwards [ae_noThree_fixed_ends (absc m x) (absc_strict hx)] with y hy
    apply propext
    simpa [Set.mem_iUnion] using flattenedEvent_iff_cell x hx U V y hu hv hy
  have hm (s : Finset (Fin m)) : MeasurableSet (cell x U V s) :=
    (split_signed_preserving s).measurable ((selected_meas x hx U s).prod (selected_meas x hx V sᶜ))
  rw [measure_congr ae,measure_iUnion₀ (cells_ae_disjoint x U V) (fun s => (hm s).nullMeasurableSet),
    tsum_fintype]
  simp_rw [volume_cell x hx U V]

theorem flattened_volume_real (x : ℕ→ℝ) (hx : StrictMono x) (U V : Fin m→ℝ)
    (hu : ∀i,0≤U i) (hv : ∀i,0≤V i) :
    volume.real (flattenedEvent x U V) =
      ∑ s : Finset (Fin m), volume.real (selectedChain x U s)*volume.real (selectedChain x V sᶜ) := by
  rw [measureReal_def,flattened_volume x hx U V hu hv,ENNReal.toReal_sum]
  · simp only [measureReal_def,ENNReal.toReal_mul]
  · intro s _; exact ENNReal.mul_ne_top (polygonalPoly_volume_ne_top _ _) (polygonalPoly_volume_ne_top _ _)

/-- The normalized conditional factorial-free probability version: every
interior ordinate is genuinely independent uniform on its chord. -/
theorem conditional_probability (x : ℕ→ℝ) (hx : StrictMono x) (U V : Fin m→ℝ)
    (hu : ∀i,0≤U i) (hv : ∀i,0≤V i) (hwidth : ∀ i,0<U i+V i) :
    (Measure.pi (fun i : Fin m => ProbabilityTheory.cond volume (Icc (-V i) (U i))))
      {y | ConvexIndependent ℝ (fun i : Fin (m+2) => (absc m x i,pad y i))} =
    (∏ i, (ENNReal.ofReal (U i+V i))⁻¹)*
      ∑ s : Finset (Fin m), volume (selectedChain x U s)*volume (selectedChain x V sᶜ) := by
  let I := fun i : Fin m => Icc (-V i) (U i)
  have w (i) : volume (I i)=ENNReal.ofReal (U i+V i) := by simp [I,Real.volume_Icc]
  let inst (i : Fin m) : IsProbabilityMeasure (ProbabilityTheory.cond volume (I i)) :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite (by rw [w]; exact ENNReal.ofReal_ne_zero_iff.mpr (hwidth i))
      (by rw [w]; exact ENNReal.ofReal_ne_top)
  let B := univ.pi I
  have hmB : MeasurableSet B := MeasurableSet.univ_pi (fun i=>measurableSet_Icc)
  have eqμ : Measure.pi (fun i : Fin m=>ProbabilityTheory.cond volume (I i)) =
      (∏ i,(ENNReal.ofReal (U i+V i))⁻¹) • (volume : Measure (Fin m→ℝ)).restrict B := by
    apply Measure.pi_eq
    intro s hs
    rw [Measure.smul_apply,Measure.restrict_apply (MeasurableSet.univ_pi hs)]
    change _*(Measure.pi (fun _ : Fin m=>volume)) (univ.pi s ∩ univ.pi I)=_
    rw [← Set.pi_inter_distrib,Measure.pi_pi]
    have C (i : Fin m) : (ProbabilityTheory.cond volume (I i)) (s i) =
        (ENNReal.ofReal (U i+V i))⁻¹*volume (I i∩s i) := by
      rw [ProbabilityTheory.cond_apply (show MeasurableSet (I i) from measurableSet_Icc),w]
    simp only [C,Finset.prod_mul_distrib]
    congr 1; apply Finset.prod_congr rfl; intro i _; rw [inter_comm]
  change (Measure.pi (fun i => ProbabilityTheory.cond volume (I i))) _=_
  rw [eqμ,Measure.smul_apply,Measure.restrict_apply' hmB,smul_eq_mul,←flattened_volume x hx U V hu hv]
  congr 1
  apply congrArg volume
  ext y
  change (ConvexIndependent ℝ (fun i=>(absc m x i,pad y i)) ∧ y∈univ.pi I) ↔ _
  simp only [Set.mem_pi,mem_univ,true_implies,I,mem_Icc,flattenedEvent,mem_ofPred_eq,heightBox,and_comm]

#print axioms flattened_volume
#print axioms conditional_probability
end KiwiLean.S0004.IID
```

### `optional/s0004-ellipse-iid/MovingAxis.lean`

`SHA-256 1f3cbdb132fedf827c5ef5d0df5e407f28d53e84f0d13045687785f81c39a0a0`

```lean
import ConditionalMass
import Mathlib.MeasureTheory.Group.Prod

/-! Independent of AF, cluster limits and order-type continuity. After
conditioning on the true extreme abscissae, use their *sampled* heights as
parameters. Ordinary Lebesgue measure is preserved by adding their affine
joining line to every interior ordinate. -/
namespace KiwiLean.S0004.IID
open Set MeasureTheory Function
open scoped ENNReal BigOperators
noncomputable section
variable {m : ℕ}

private def addr (m : ℕ) : Fin 2⊕Fin m → Fin (m+2)
  | .inl i => if i=0 then 0 else Fin.last (m+1)
  | .inr i => midSite i

private def address (m : ℕ) : (Fin 2⊕Fin m)≃Fin (m+2) :=
  Equiv.ofBijective (addr m) (by
    constructor
    · rintro (e|i) (d|j)
      · fin_cases e <;> fin_cases d <;> simp [addr]
      · intro he
        have H := congrArg Fin.val he
        change (if e=0 then (0 : Fin (m+2)) else Fin.last (m+1)).val=j.val+1 at H
        have hj := j.isLt
        split at H
        · change (0:ℕ)=j.val+1 at H; omega
        · change m+1=j.val+1 at H; omega
      · intro he
        have H := congrArg Fin.val he
        change i.val+1=(if d=0 then (0 : Fin (m+2)) else Fin.last (m+1)).val at H
        have hi := i.isLt
        split at H
        · change i.val+1=(0:ℕ) at H; omega
        · change i.val+1=m+1 at H; omega
      · intro he; congr 1; apply Fin.ext; have H:=congrArg Fin.val he
        simpa [addr,midSite] using H
    · intro r; rcases site_cases r with rfl | rfl | ⟨i,rfl⟩
      · exact ⟨.inl 0,rfl⟩
      · exact ⟨.inl 1,by simp [addr]⟩
      · exact ⟨.inr i,rfl⟩)

private def joinEnds (m : ℕ) (p : (Fin 2→ℝ)×(Fin m→ℝ)) : Fin (m+2)→ℝ :=
  fun i=>Sum.elim p.1 p.2 ((address m).symm i)

private lemma join_preserving (m : ℕ) : MeasurePreserving (joinEnds m) volume volume :=
by
  have p := reindex_preserving (address m).symm
  exact p.comp (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin 2⊕Fin m=>ℝ))

private lemma join_at (p : (Fin 2→ℝ)×(Fin m→ℝ)) (z : Fin 2⊕Fin m) :
    joinEnds m p (addr m z)=Sum.elim p.1 p.2 z := by
  change Sum.elim p.1 p.2 ((address m).symm ((address m) z))=_
  rw [Equiv.symm_apply_apply]

/-- The actual line through the two sampled extreme heights. -/
def movingLine (x : ℕ→ℝ) (p : Fin 2→ℝ) (q : ℝ) : ℝ :=
  ((x (m+1)-q)*p 0+(q-x 0)*p 1)/(x (m+1)-x 0)

lemma moving_ends (x : ℕ→ℝ) (hx : StrictMono x) (p : Fin 2→ℝ) :
    movingLine (m:=m) x p (x 0)=p 0 ∧ movingLine (m:=m) x p (x (m+1))=p 1 := by
  have hn := sub_ne_zero.mpr (hx (show 0 < m+1 by omega)).ne'
  simp [movingLine,hn]

/-- Put the actual two heights at the ends and unflatten the m middle heights. -/
def sampleHeights (x : ℕ→ℝ) (w : (Fin 2→ℝ)×(Fin m→ℝ)) (i : Fin (m+2)) : ℝ :=
  pad w.2 i+movingLine (m:=m) x w.1 (absc m x i)

/-- The moving (sampled-endpoint dependent) baseline is genuinely jointly
measure preserving on Lebesgue product, rather than a fixed-line substitution. -/
theorem sampleHeights_preserving (x : ℕ→ℝ) (hx : StrictMono x) :
    MeasurePreserving (sampleHeights (m:=m) x) volume volume := by
  let B (p : Fin 2→ℝ) (i : Fin m) := movingLine (m:=m) x p (x (i.val+1))
  have M : Measurable (uncurry (fun p z => z+B p)) := by
    apply Measurable.of_eval; intro i
    change Measurable (fun z : (Fin 2→ℝ)×(Fin m→ℝ) => z.2 i+movingLine (m:=m) x z.1 (x (i.val+1)))
    unfold movingLine; fun_prop
  have S := (MeasurePreserving.id (volume : Measure (Fin 2→ℝ))).skew_product M
    (ae_of_all _ fun p => (measurePreserving_add_right (volume : Measure (Fin m→ℝ)) (B p)).map_eq)
  have E : sampleHeights (m:=m) x = joinEnds m ∘ (fun p : (Fin 2→ℝ)×(Fin m→ℝ) => (p.1,p.2+B p.1)) := by
    funext w i
    rcases site_cases i with rfl | rfl | ⟨u,rfl⟩
    · change _=joinEnds m _ (addr m (.inl 0)); rw [join_at]
      simp [sampleHeights,absc,(moving_ends (m:=m) x hx w.1).1]
    · change _=joinEnds m _ (addr m (.inl 1)); rw [join_at]
      simp [sampleHeights,absc,(moving_ends (m:=m) x hx w.1).2]
    · change _=joinEnds m _ (addr m (.inr u)); rw [join_at]
      change pad w.2 (midSite u) + movingLine (m:=m) x w.1 (x (u.val+1)) =
        w.2 u + movingLine (m:=m) x w.1 (x (u.val+1))
      rw [pad_mid]
  rw [E]; exact (join_preserving m).comp S

theorem sampleHeights_turn (x : ℕ→ℝ) (p : Fin 2→ℝ) (z : Fin m→ℝ) (i j k : Fin (m+2)) :
    turn (absc m x) (sampleHeights x (p,z)) i j k = turn (absc m x) (pad z) i j k := by
  unfold turn sampleHeights movingLine absc; ring

lemma sampleHeights_hull (x : ℕ→ℝ) (hx : StrictMono x) (p : Fin 2→ℝ) (z : Fin m→ℝ)
    (hg : NoThree (absc m x) (pad z)) :
    ConvexIndependent ℝ (fun i=>(absc m x i,sampleHeights x (p,z) i)) ↔
    ConvexIndependent ℝ (fun i=>(absc m x i,pad z i)) := by
  have hr : NoThree (absc m x) (sampleHeights x (p,z)) := by
    intro i j k hi hk; rw [sampleHeights_turn]; exact hg i j k hi hk
  rw [convexIndependent_iff_sides _ _ (absc_strict hx) hr,convexIndependent_iff_sides _ _ (absc_strict hx) hg]
  simp only [UpperAt,turn_neg,sampleHeights_turn]

private lemma axis_site_mem {K : Set Plane} (hc : Convex ℝ K) (x : ℕ→ℝ) (hx : StrictMono x)
    (p : Fin 2→ℝ) (h0 : (x 0,p 0)∈K) (h1 : (x (m+1),p 1)∈K) (u : Fin m) :
    (x (u.val+1),movingLine (m:=m) x p (x (u.val+1)))∈K := by
  let a:=x 0; let b:=x (m+1); let q:=x (u.val+1)
  have ab : a < b := hx (by omega)
  have aq : a < q := hx (by omega)
  have qb : q < b := hx (by have hu:=u.isLt; omega)
  have D := sub_pos.mpr ab
  let c:=(b-q)/(b-a); let d:=(q-a)/(b-a)
  have H := hc h0 h1 (show 0≤c from div_nonneg (sub_nonneg.mpr qb.le) D.le)
    (show 0≤d from div_nonneg (sub_nonneg.mpr aq.le) D.le)
    (show c+d=1 by dsimp [c,d]; field_simp [D.ne']; ring)
  have E : c • (x 0,p 0)+d • (x (m+1),p 1) = (q,movingLine (m:=m) x p q) := by
    apply Prod.ext
    · change c*a+d*b=q; dsimp [c,d]; field_simp [D.ne']; ring
    · change c*p 0+d*p 1=((b-q)*p 0+(q-a)*p 1)/(b-a); dsimp [c,d]; ring
  rwa [E] at H

/-- For *any actual convex planar body* (whose sampled vertical chords are
[lo,up]), the true ordinate-fibre mass equals the endpoint integral of the
sum of products of complementary chain volumes. There is no AF, no
independence claim for the two extrema, and no global smoothness hypothesis. -/
theorem labelledFibre_endpoint_chain_mass {K : Set Plane} (hK : MeasurableSet K) (hc : Convex ℝ K)
    (x : ℕ→ℝ) (hx : StrictMono x) (lo up : Fin (m+2)→ℝ)
    (hgraph : ∀ i w,(absc m x i,w)∈K ↔ w∈Icc (lo i) (up i)) :
    volume (labelledFibre K (absc m x)) =
      ∫⁻ p : Fin 2→ℝ, {p' : Fin 2→ℝ | (x 0,p' 0)∈K ∧ (x (m+1),p' 1)∈K}.indicator
        (fun p' => ∑ s : Finset (Fin m),
          volume (selectedChain x (fun i=>up (midSite i)-movingLine (m:=m) x p' (x (i.val+1))) s)*
          volume (selectedChain x (fun i=>movingLine (m:=m) x p' (x (i.val+1))-lo (midSite i)) sᶜ)) p := by
  classical
  let E := labelledFibre K (absc m x)
  let T := sampleHeights (m:=m) x
  let R : Set (Fin 2→ℝ) := {p | (x 0,p 0)∈K ∧ (x (m+1),p 1)∈K}
  have hm : MeasurableSet E := measurable_prodMk_left (x:=absc m x) (measurable_fibre_pair hK)
  have mp : MeasurePreserving T volume volume := sampleHeights_preserving x hx
  change volume E=∫⁻ p, R.indicator _ p
  rw [←mp.measure_preimage hm.nullMeasurableSet]
  change (volume.prod volume) (T ⁻¹' E)=_
  rw [Measure.prod_apply (mp.measurable hm)]
  apply lintegral_congr; intro p
  let q (i : Fin m) := x (i.val+1)
  let U (i : Fin m) := up (midSite i)-movingLine (m:=m) x p (q i)
  let V (i : Fin m) := movingLine (m:=m) x p (q i)-lo (midSite i)
  have endpoint (z : Fin m→ℝ) : T (p,z) 0=p 0 ∧ T (p,z) (Fin.last (m+1))=p 1 := by
    simp [T,sampleHeights,absc,(moving_ends (m:=m) x hx p).1,(moving_ends (m:=m) x hx p).2]
  have band (z : Fin m→ℝ) (i : Fin m) : (absc m x (midSite i),T (p,z) (midSite i))∈K ↔
      -V i≤z i ∧ z i≤U i := by
    rw [hgraph]; change lo (midSite i) ≤ pad z (midSite i)+movingLine (m:=m) x p (q i) ∧
      pad z (midSite i)+movingLine (m:=m) x p (q i)≤up (midSite i) ↔ _
    rw [pad_mid]; dsimp [U,V]; constructor <;> rintro ⟨h,j⟩ <;> constructor <;> linarith
  by_cases hp : p∈R
  · have hU (i) : 0≤U i := sub_nonneg.mpr ((hgraph (midSite i) _).mp (axis_site_mem hc x hx p hp.1 hp.2 i)).2
    have hV (i) : 0≤V i := sub_nonneg.mpr ((hgraph (midSite i) _).mp (axis_site_mem hc x hx p hp.1 hp.2 i)).1
    have eq : Prod.mk p ⁻¹' T ⁻¹' E =ᵐ[volume] flattenedEvent x U V := by
      filter_upwards [ae_noThree_fixed_ends (absc m x) (absc_strict hx)] with z hz
      apply propext
      change ((∀i, (absc m x i,T (p,z) i)∈K) ∧ _) ↔ _
      rw [sampleHeights_hull x hx p z hz]
      apply and_congr_left; intro _
      constructor
      · intro h i; exact (band z i).mp (h _)
      · intro h i
        rcases site_cases i with rfl | rfl | ⟨u,rfl⟩
        · rw [(endpoint z).1]; exact hp.1
        · rw [(endpoint z).2]; exact hp.2
        · exact (band z u).mpr (h u)
    rw [measure_congr eq,flattened_volume x hx U V hU hV,indicator_of_mem hp]
  · have empty : Prod.mk p ⁻¹' T ⁻¹' E=∅ := by
      apply eq_empty_iff_forall_notMem.mpr; intro z hz
      apply hp
      exact ⟨by simpa only [(endpoint z).1,absc,Fin.val_zero] using hz.1 0,
        by simpa only [(endpoint z).2,absc,Fin.val_last] using hz.1 (Fin.last (m+1))⟩
    rw [empty,measure_empty,indicator_of_notMem hp]

def completedKnots (x : Fin (m+2)→ℝ) (i : ℕ) : ℝ :=
  if h:i<m+2 then x ⟨i,h⟩ else x (Fin.last (m+1))+((i-(m+1):ℕ):ℝ)

private lemma completedKnots_strict (x : Fin (m+2)→ℝ) (hx : StrictMono x) : StrictMono (completedKnots x) := by
  apply strictMono_nat_of_lt_succ; intro i
  by_cases hk : i+1<m+2
  · have hi : i<m+2 := by omega
    rw [completedKnots,completedKnots,dite_eq_left hi,dite_eq_left hk]
    exact hx (show (⟨i,hi⟩ : Fin (m+2))<⟨i+1,hk⟩ by exact Nat.lt_succ_self _)
  · by_cases hi : i<m+2
    · have h : i=m+1 := by omega
      subst i
      simp only [completedKnots,dite_eq_left hi,dite_eq_right hk]
      change x (Fin.last (m+1))<x (Fin.last (m+1))+(((m+1+1)-(m+1):ℕ):ℝ)
      simp
    · simp only [completedKnots,dite_eq_right hi,dite_eq_right hk,add_lt_add_iff_left]
      exact_mod_cast (show i-(m+1) < i+1-(m+1) by omega)

@[simp] private lemma completedKnots_absc (x : Fin (m+2)→ℝ) : absc m (completedKnots x)=x := by
  funext i; simp [absc,completedKnots,i.isLt]

/-- The combined ordered-abscissa/endpoint/chain formula for the original
normalized iid planar law. A profile may encode an empty vertical section
outside its projection by choosing lo(q)>up(q). -/
theorem polygonProb_endpoint_chain_law {K : Set Plane} (hK : MeasurableSet K) (hc : Convex ℝ K)
    (hp : volume K≠0) (hf : volume K≠⊤) (lo up : ℝ→ℝ)
    (hgraph : ∀q w,(q,w)∈K ↔ w∈Icc (lo q) (up q)) :
    polygonProb (m+2) K = (volume K)⁻¹^(m+2)*((m+2).factorial:ℝ≥0∞)*
      ∫⁻ u in ordered (m+2), ∫⁻ p : Fin 2→ℝ,
        {p' : Fin 2→ℝ | (u 0,p' 0)∈K ∧ (u (Fin.last (m+1)),p' 1)∈K}.indicator
          (fun p' => ∑ s : Finset (Fin m),
            volume (selectedChain (completedKnots u) (fun i=>up (u (midSite i))-
              movingLine (m:=m) (completedKnots u) p' (u (midSite i))) s)*
            volume (selectedChain (completedKnots u) (fun i=>movingLine (m:=m) (completedKnots u) p'
              (u (midSite i))-lo (u (midSite i))) sᶜ)) p := by
  rw [polygonProb_ordered _ hK hp hf]; congr 1
  apply setLIntegral_congr_fun (measurable_ordered _); intro u hu
  let X:=completedKnots u
  have hX : StrictMono X := completedKnots_strict u hu
  have e : absc m X=u := completedKnots_absc u
  have g : ∀i w,(absc m X i,w)∈K ↔ w∈Icc (lo (u i)) (up (u i)) := by
    rw [e]; intro i; exact hgraph (u i)
  have he := labelledFibre_endpoint_chain_mass hK hc X hX (lo ∘ u) (up ∘ u) g
  rw [e] at he
  have h0 : X 0 = u 0 := congrFun e 0
  have h1 : X (m+1)=u (Fin.last (m+1)) := congrFun e (Fin.last (m+1))
  have hm (i:Fin m) : X (i.val+1)=u (midSite i) := congrFun e (midSite i)
  simpa only [X,Function.comp_apply,h0,h1,hm] using he

#print axioms polygonProb_endpoint_chain_law
#print axioms sampleHeights_preserving
#print axioms labelledFibre_endpoint_chain_mass
end
end KiwiLean.S0004.IID
```

### `optional/s0004-ellipse-iid/PhysicalIntegral.lean`

`SHA-256 6de60e2653e4746bc6554fe7414206f9b4b1bd59686c0086da125c66e38cd321`

```lean
import MovingAxis
import S0004PhysicalCeilings
import Mathlib.MeasureTheory.Group.Prod

/-! Composition with the actual endpoint-average interface of the ellipse
lane. The joint change of variables is an explicitly proved measure-
preserving skew translation followed by permutation of the height coordinates.
No conditional density or hull identification is an assumption. -/
namespace KiwiLean.S0004.IID
open Set MeasureTheory Function
open scoped ENNReal BigOperators
noncomputable section

/-- Barycentric physical chords over D, at parameter t. -/
def slab (D : Set ℝ) (H J : ℝ→ℝ) (t : ℝ) : Set Plane :=
  {z | z.1∈D ∧ t*midChord H J z.1-halfWidth H J z.1≤z.2 ∧ z.2≤t*midChord H J z.1+halfWidth H J z.1}

lemma slab_measurable {D : Set ℝ} (hD : MeasurableSet D) {H J : ℝ→ℝ}
    (hH : Measurable H) (hJ : Measurable J) (t : ℝ) : MeasurableSet (slab D H J t) := by
  have mw : Measurable (halfWidth H J) := (hH.add hJ).div_const 2
  have mc : Measurable (midChord H J) := (hH.sub hJ).div_const 2
  exact (measurable_fst hD).inter ((measurableSet_le (((mc.comp measurable_fst).const_mul t).sub
    (mw.comp measurable_fst)) measurable_snd).inter (measurableSet_le measurable_snd
      (((mc.comp measurable_fst).const_mul t).add (mw.comp measurable_fst))))

lemma slab_area_eq (D : Set ℝ) (hD : MeasurableSet D) (H J : ℝ→ℝ)
    (hH : Measurable H) (hJ : Measurable J) (t : ℝ) :
    volume (slab D H J t)=volume (slab D H J 0) := by
  change (volume.prod volume) _=(volume.prod volume) _
  rw [Measure.prod_apply (slab_measurable hD hH hJ t),Measure.prod_apply (slab_measurable hD hH hJ 0)]
  apply lintegral_congr; intro x
  by_cases hx : x∈D
  · have eq (s : ℝ) : Prod.mk x ⁻¹' slab D H J s =
        Icc (s*midChord H J x-halfWidth H J x) (s*midChord H J x+halfWidth H J x) := by
      ext z; simp [slab,hx]
    rw [eq,eq,Real.volume_Icc,Real.volume_Icc]; congr 1; ring
  · have eq (s:ℝ) : Prod.mk x ⁻¹' slab D H J s=∅ := by ext z; simp [slab,hx]
    rw [eq,eq]

variable {m : ℕ}

private def centers (x : ℕ→ℝ) (H J : ℝ→ℝ) (t : ℝ) : EndpointPlane :=
  Fin.cons (t*midChord H J (x 0)) (fun _ => t*midChord H J (x (m+1)))

private def baseline (x : ℕ→ℝ) (H J : ℝ→ℝ) (t : ℝ) (p : EndpointPlane) (q : ℝ) : ℝ :=
  chordLine (x 0) (x (m+1)) (t*midChord H J (x 0)+p 0) (t*midChord H J (x (m+1))+p 1) q

private def draw (x : ℕ→ℝ) (H J : ℝ→ℝ) (t : ℝ) (w : EndpointPlane×(Fin m→ℝ)) (i : Fin (m+2)) : ℝ :=
  pad w.2 i+baseline (m:=m) x H J t w.1 (absc m x i)

private theorem draw_preserving (x : ℕ→ℝ) (hx : StrictMono x) (H J : ℝ→ℝ) (t : ℝ) :
    MeasurePreserving (draw (m:=m) x H J t) volume volume := by
  let c := centers (m:=m) x H J t
  let shift (p : EndpointPlane×(Fin m→ℝ)) := (c+p.1,p.2)
  have mp : MeasurePreserving shift volume volume :=
    (measurePreserving_add_left (volume : Measure EndpointPlane) c).prod
      (MeasurePreserving.id (volume : Measure (Fin m→ℝ)))
  have eq : draw (m:=m) x H J t = sampleHeights x ∘ shift := by
    funext w i
    simp only [draw,Function.comp_apply,sampleHeights,baseline,movingLine,chordLine,shift,
      Pi.add_apply,c,centers,Fin.cons_zero,Fin.cons_one]
  rw [eq]; exact (sampleHeights_preserving x hx).comp mp

private lemma band_equiv (x : ℕ→ℝ) (H J : ℝ→ℝ) (t : ℝ) (p : EndpointPlane) (z : Fin m→ℝ) (i : Fin m) :
    let q := x (i.val+1)
    (t*midChord H J q-halfWidth H J q≤draw x H J t (p,z) (midSite i) ∧
     draw x H J t (p,z) (midSite i)≤t*midChord H J q+halfWidth H J q) ↔
     -lowerKnots x H J t p i≤z i ∧ z i≤upperKnots x H J t p i := by
  let q := x (i.val+1)
  have up : upperKnots (m:=m) x H J t p i =
      t*midChord H J q+halfWidth H J q-baseline (m:=m) x H J t p q := by
    unfold q upperKnots physicalUpper baseline chordLine; ring
  have lo : lowerKnots (m:=m) x H J t p i =
      baseline (m:=m) x H J t p q-(t*midChord H J q-halfWidth H J q) := by
    unfold q lowerKnots upperKnots physicalUpper baseline chordLine
    simp only [Pi.neg_apply]; ring
  rw [lo,up]
  simp only [draw,pad_mid]
  change (_≤z i+baseline (m:=m) x H J t p q ∧ z i+baseline (m:=m) x H J t p q≤_)↔_
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

private lemma draw_turn (x : ℕ→ℝ) (H J : ℝ→ℝ) (t : ℝ) (p : EndpointPlane) (z : Fin m→ℝ)
    (i j k : Fin (m+2)) :
    turn (absc m x) (draw x H J t (p,z)) i j k = turn (absc m x) (pad z) i j k := by
  unfold turn draw baseline chordLine; ring

private lemma draw_independent (x : ℕ→ℝ) (hx : StrictMono x) (H J : ℝ→ℝ) (t : ℝ)
    (p : EndpointPlane) (z : Fin m→ℝ) (hg : NoThree (absc m x) (pad z)) :
    ConvexIndependent ℝ (fun i => (absc m x i,draw x H J t (p,z) i)) ↔
    ConvexIndependent ℝ (fun i => (absc m x i,pad z i)) := by
  have hr : NoThree (absc m x) (draw x H J t (p,z)) := by
    intro i j k hi hk; rw [draw_turn]; exact hg i j k hi hk
  rw [convexIndependent_iff_sides _ _ (absc_strict hx) hr,convexIndependent_iff_sides _ _ (absc_strict hx) hg]
  simp only [UpperAt,turn_neg,draw_turn]

private lemma endpoint_box (x : ℕ→ℝ) (hx : StrictMono x) (D : Set ℝ) (hD : ∀ i, absc m x i∈D)
    (H J : ℝ→ℝ) (t : ℝ) (p : EndpointPlane) (z : Fin m→ℝ) :
    let r := endpointRadii (x 0) (x (m+1)) H J
    (∀ i, (absc m x i,draw x H J t (p,z) i)∈slab D H J t) ↔
      (∀ e : Fin 2, -r e≤p e ∧ p e≤r e) ∧ heightBox (upperKnots x H J t p) (lowerKnots x H J t p) z := by
  let r := endpointRadii (x 0) (x (m+1)) H J
  have hab : x 0<x (m+1) := hx (by omega)
  have band (c u v : ℝ) : (c-u≤c+v ∧ c+v≤c+u) ↔ -u≤v ∧ v≤u := by
    constructor <;> rintro ⟨hl,hr⟩ <;> constructor <;> linarith
  have d0 : draw x H J t (p,z) 0=t*midChord H J (x 0)+p 0 := by
    change pad z 0+chordLine (x 0) (x (m+1)) _ _ (x 0)=_
    rw [pad_first,zero_add,(chordLine_endpoints hab _ _).1]
  have d1 : draw x H J t (p,z) (Fin.last (m+1))=t*midChord H J (x (m+1))+p 1 := by
    change pad z (Fin.last (m+1))+chordLine (x 0) (x (m+1)) _ _ (x (m+1))=_
    rw [pad_last,zero_add,(chordLine_endpoints hab _ _).2]
  have A : (absc m x 0,draw x H J t (p,z) 0)∈slab D H J t ↔ -r 0≤p 0 ∧ p 0≤r 0 := by
    apply Iff.trans (and_iff_right (hD 0)); rw [d0]; exact band _ _ _
  have B : (absc m x (Fin.last (m+1)),draw x H J t (p,z) (Fin.last (m+1)))∈slab D H J t ↔
      -r 1≤p 1 ∧ p 1≤r 1 := by
    apply Iff.trans (and_iff_right (hD _)); rw [d1]; exact band _ _ _
  have C (i : Fin m) : (absc m x (midSite i),draw x H J t (p,z) (midSite i))∈slab D H J t ↔
      -lowerKnots x H J t p i≤z i ∧ z i≤upperKnots x H J t p i := by
    apply Iff.trans (and_iff_right (hD _)); exact band_equiv x H J t p z i
  constructor
  · intro a; refine ⟨fun i=>?_,fun i=>(C i).mp (a _)⟩
    fin_cases i
    · exact A.mp (a _)
    · exact B.mp (a _)
  · rintro ⟨e,inside⟩ i
    rcases site_cases i with rfl | rfl | ⟨u,rfl⟩
    · exact A.mpr (e 0)
    · exact B.mpr (e 1)
    · exact (C u).mpr (inside u)

private lemma no_edge (r : EndpointPlane) :
    ∀ᵐ p : EndpointPlane ∂volume, (∀ i, -r i≤p i ∧ p i≤r i) ↔ p∈endpointRect r := by
  have A : ∀ᵐ p : EndpointPlane ∂volume, ∀i, p i≠ -r i ∧ p i≠r i :=
    ae_all_iff.mpr fun i=>(Measure.ae_eval_ne (fun _ : Fin 2=>(volume : Measure ℝ)) i (-r i)).and
      (Measure.ae_eval_ne (fun _ : Fin 2=>(volume : Measure ℝ)) i (r i))
  filter_upwards [A] with p hp
  constructor
  · intro h i; exact ⟨lt_of_le_of_ne (h i).1 (hp i).1.symm,lt_of_le_of_ne (h i).2 (hp i).2⟩
  · intro h i; exact ⟨(h i).1.le,(h i).2.le⟩

/-- Literal fixed-abscissa vertical mass = the same real endpoint average
used by the AF/Steiner lane. Both extreme variables and their boundary
null sets are handled explicitly. -/
theorem labelledFibre_eq_endpointAverage (x : ℕ→ℝ) (hx : StrictMono x) (D : Set ℝ)
    (hxD : ∀ i, absc m x i∈D) (H J : ℝ→ℝ) {t : ℝ}
    (hK : MeasurableSet (slab D H J t))
    (hH : ConcaveOn ℝ (Icc (x 0) (x (m+1))) H)
    (hJ : ConcaveOn ℝ (Icc (x 0) (x (m+1))) J) (ht : t∈Icc (-1:ℝ) 1) :
    volume (labelledFibre (slab D H J t) (absc m x)) = ENNReal.ofReal (endpointAverage m x H J t) := by
  let K := slab D H J t
  let E := labelledFibre K (absc m x)
  let T := draw (m:=m) x H J t
  let r := endpointRadii (x 0) (x (m+1)) H J
  have hE : MeasurableSet E := measurable_prodMk_left (x:=absc m x) (measurable_fibre_pair hK)
  have mp : MeasurePreserving T volume volume := draw_preserving x hx H J t
  change volume E=_
  rw [← mp.measure_preimage hE.nullMeasurableSet]
  change (volume.prod volume) (T ⁻¹' E)=_
  rw [Measure.prod_apply (mp.measurable hE)]
  change _=ENNReal.ofReal (∫ p,rectangleAssignment m x H J t p)
  rw [ofReal_integral_eq_lintegral_ofReal (rectAssignment_integrable x hx H J hH hJ ht)
    (ae_of_all _ (fun p => rectangleAssignment_nonneg m x H J t p))]
  apply lintegral_congr_ae
  filter_upwards [no_edge r] with p hp
  let U := upperKnots (m:=m) x H J t p
  let V := lowerKnots (m:=m) x H J t p
  by_cases h : p∈endpointRect r
  · obtain ⟨hu,hv,_,_⟩ := physical_pair_data x hx H J hH hJ ht h
    have eq : Prod.mk p ⁻¹' T ⁻¹' E =ᵐ[volume] flattenedEvent x U V := by
      filter_upwards [ae_noThree_fixed_ends (absc m x) (absc_strict hx)] with z hz
      apply propext
      change ((∀i, (absc m x i,draw x H J t (p,z) i)∈K) ∧ _) ↔ _
      have hb : (∀ i, (absc m x i,draw x H J t (p,z) i)∈K) ↔
          (∀ i, -r i≤p i ∧ p i≤r i) ∧ heightBox U V z := endpoint_box x hx D hxD H J t p z
      exact and_congr (hb.trans (and_iff_right (hp.mpr h))) (draw_independent x hx H J t p z hz)
    have fin : volume (flattenedEvent x U V)≠⊤ := by
      exact ((measure_mono (show flattenedEvent x U V ⊆ Icc (-V) U from
        fun z hz=>⟨fun i=>(hz.1 i).1,fun i=>(hz.1 i).2⟩)).trans_lt isCompact_Icc.measure_lt_top).ne
    rw [measure_congr eq,rectangleAssignment,indicator_of_mem h]
    change volume (flattenedEvent x U V)=ENNReal.ofReal (∑ s : Finset (Fin m),
      volume.real (selectedChain x U s)*volume.real (selectedChain x V sᶜ))
    rw [←flattened_volume_real x hx U V (fun i=>(hu i).le) (fun i=>(hv i).le),measureReal_def,ENNReal.ofReal_toReal fin]
  · have empty : Prod.mk p ⁻¹' T ⁻¹' E=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact h (hp.mp ((endpoint_box x hx D hxD H J t p z).mp hz.1).1)
    rw [empty,measure_empty,rectangleAssignment,indicator_of_notMem h,ENNReal.ofReal_zero]


#print axioms slab_area_eq
#print axioms labelledFibre_eq_endpointAverage

end
end KiwiLean.S0004.IID
```

### `optional/s0004-ellipse-iid/SteinerIID.lean`

`SHA-256 8b7748b1be8b7d59f5ad3d9c16721807eac4f9db0d5092ee9e02bb0d67f0cc29`

```lean
import PhysicalIntegral
import S0004SteinerFibre

/-! Composition with the conditional AF inequality gives true Steiner
monotonicity for the iid sample, not a surrogate profile. This source is
uncompiled, and imports the uncompiled finite AF bridge. -/
namespace KiwiLean.S0004.IID
open Set MeasureTheory
open scoped ENNReal BigOperators
noncomputable section

variable {m : ℕ}

private def extendKnots (x : Fin (m+2)→ℝ) (i : ℕ) : ℝ :=
  if h:i<m+2 then x ⟨i,h⟩ else x (Fin.last (m+1))+((i-(m+1):ℕ):ℝ)

private lemma extendKnots_strict (x : Fin (m+2)→ℝ) (hx : StrictMono x) : StrictMono (extendKnots x) := by
  apply strictMono_nat_of_lt_succ; intro i
  by_cases hk : i+1<m+2
  · have hi : i<m+2 := by omega
    rw [extendKnots,extendKnots,dite_eq_left hi,dite_eq_left hk]
    exact hx (show (⟨i,hi⟩ : Fin (m+2))<⟨i+1,hk⟩ by exact Nat.lt_succ_self _)
  · by_cases hi : i<m+2
    · have h : i=m+1 := by omega
      subst i
      simp only [extendKnots,dite_eq_left hi,dite_eq_right hk]
      change x (Fin.last (m+1))<x (Fin.last (m+1))+(((m+1+1)-(m+1):ℕ):ℝ)
      simp
    · simp only [extendKnots,dite_eq_right hi,dite_eq_right hk,add_lt_add_iff_left]
      exact_mod_cast (show i-(m+1) < i+1-(m+1) by omega)

@[simp] private lemma extendKnots_absc (x : Fin (m+2)→ℝ) : absc m (extendKnots x)=x := by
  funext i; simp [absc,extendKnots,i.isLt]

/-- At every (not merely almost every) sorted abscissa tuple the actual
vertical convex-event mass is dominated by its centered-chord counterpart. -/
theorem labelledFibre_steiner {D : Set ℝ} (hd : Convex ℝ D) (hD : MeasurableSet D)
    {H J : ℝ→ℝ} (hHm : Measurable H) (hJm : Measurable J)
    (hH : ConcaveOn ℝ D H) (hJ : ConcaveOn ℝ D J) (hm : 0<m)
    {t : ℝ} (ht : t∈Icc (-1:ℝ) 1) (x : Fin (m+2)→ℝ) (hx : StrictMono x) :
    volume (labelledFibre (slab D H J t) x) ≤ volume (labelledFibre (slab D H J 0) x) := by
  classical
  by_cases hv : ∀ i, x i∈D
  · let z := extendKnots x
    have hz : StrictMono z := extendKnots_strict x hx
    have eq : absc m z=x := extendKnots_absc x
    have hzD : ∀i,absc m z i∈D := by simpa [eq] using hv
    have local : Icc (z 0) (z (m+1))⊆D := hd.ordConnected.out
      (show z 0∈D from hzD 0) (show z (m+1)∈D from hzD (Fin.last (m+1)))
    have hh := hH.subset local (convex_Icc ..)
    have jj := hJ.subset local (convex_Icc ..)
    rw [←eq,labelledFibre_eq_endpointAverage z hz D hzD H J (slab_measurable hD hHm hJm t) hh jj ht,
      labelledFibre_eq_endpointAverage z hz D hzD H J (slab_measurable hD hHm hJm 0) hh jj (by constructor <;> norm_num)]
    exact ENNReal.ofReal_le_ofReal (conditional_steiner_fibre z hz H J hm hh jj ht)
  · obtain ⟨i,hi⟩ := not_forall.mp hv
    have empty : labelledFibre (slab D H J t) x=∅ := by
      exact eq_empty_iff_forall_notMem.mpr (fun z hz => hi (hz.1 i).1)
    rw [empty,measure_empty]; exact zero_le _

/-- Finite-n directional comparison. Both sides are the actual law of
n=m+2 *independent uniform planar samples*. The same area factor and n!
were computed, not assumed, in polygonProb_ordered and slab_area_eq. -/
theorem iid_steiner {D : Set ℝ} (hd : Convex ℝ D) (hD : MeasurableSet D)
    {H J : ℝ→ℝ} (hHm : Measurable H) (hJm : Measurable J)
    (hH : ConcaveOn ℝ D H) (hJ : ConcaveOn ℝ D J) (hm : 0<m)
    {t : ℝ} (ht : t∈Icc (-1:ℝ) 1) (h0 : volume (slab D H J 0)≠0)
    (hfin : volume (slab D H J 0)≠⊤) :
    polygonProb (m+2) (slab D H J t) ≤ polygonProb (m+2) (slab D H J 0) := by
  have a := slab_area_eq D hD H J hHm hJm t
  rw [polygonProb_ordered _ (slab_measurable hD hHm hJm t) (a.trans_ne h0) (a.trans_ne hfin),
    polygonProb_ordered _ (slab_measurable hD hHm hJm 0) h0 hfin,a]
  exact mul_le_mul_left' (setLIntegral_mono' (measurable_ordered _) (fun x hx=>
    labelledFibre_steiner hd hD hHm hJm hH hJ hm ht x hx)) _

end
end KiwiLean.S0004.IID
```

### `optional/s0004-ellipse-iid/OrderTypeLaw.lean`

`SHA-256 bc1f4269024f26ed4ed929364cc929867435785d0a3c1441280847078fbb0d6a`

```lean
import OrientedHull
import S0004ProbContinuity
import KiwiLean.S0004.GreenDeterminant
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! The continuity result in the ellipse lane applies to the actual law:
the abstract Boolean cube mass, with the explicit vertex predicate, times
the physical product of widths is exactly the ordinate-fibre volume. -/
namespace KiwiLean.S0004.IID
open Set MeasureTheory Function Matrix Filter
open scoped ENNReal BigOperators Topology
noncomputable section

/-- Boolean predicate fed to the finite-order-type continuity lemma:
the orientation is positive on every bracketing triple at this middle
label, or on none of them. -/
def convexOrderType (n : ℕ) (s : OrderedTriple n→Bool) : Bool := by
  classical
  exact decide (∀ j : Fin n,
    (∀ T : OrderedTriple n, T.val.2.1=j → s T=true) ∨
    (∀ T : OrderedTriple n, T.val.2.1=j → s T=false))

theorem convexOrderType_iff {n : ℕ} (x y : Fin n→ℝ) (hx : StrictMono x) (hg : NoThree x y) :
    convexOrderType n (fun T => decide (0<middleOrientation x y T))=true ↔
      ConvexIndependent ℝ (fun i=>(x i,y i)) := by
  classical
  rw [convexIndependent_iff_sides x y hx hg]
  simp only [convexOrderType,decide_eq_true_eq,decide_eq_false_iff_not]
  apply forall_congr'; intro j
  apply or_congr
  · constructor
    · intro h i k hi hk; exact h ⟨⟨i,j,k⟩,hi,hk⟩ rfl
    · rintro h ⟨⟨i,j',k⟩,hi,hk⟩ rfl; exact h i k hi hk
  · constructor
    · intro h i k hi hk
      have q := h ⟨⟨i,j,k⟩,hi,hk⟩ rfl
      rw [turn_neg]; exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt q) (hg i j k hi hk))
    · rintro h ⟨⟨i,j',k⟩,hi,hk⟩ rfl
      have q:=h i k hi hk; rw [turn_neg] at q; exact not_lt.mpr (le_of_lt (neg_pos.mp q))


variable {n : ℕ}

private def cubeEvent (x : Fin n→ℝ) (lo w : ℝ→ℝ) : Set (Fin n→ℝ) :=
  Icc 0 1 ∩ {u | ConvexIndependent ℝ (fun i=>(x i,rankHeights x lo w u i))}

private lemma cube_event_real (x : Fin n→ℝ) (lo w : ℝ→ℝ) (hx : StrictMono x) (hw : ∀ i,0<w (x i)) :
    volume.real (cubeEvent x lo w)=orderTypeMass (convexOrderType n) lo w x := by
  let B := Icc (0 : Fin n→ℝ) 1
  let A := {u : Fin n→ℝ | ConvexIndependent ℝ (fun i => (x i,rankHeights x lo w u i))}
  have hA : MeasurableSet A := (isOpen_convexIndependent.measurableSet.preimage
    (by change Measurable (fun u : Fin n→ℝ => fun i=>(x i,lo (x i)+u i*w (x i))); fun_prop))
  have gp : ∀ᵐ u : Fin n→ℝ ∂volume, NoThree x (rankHeights x lo w u) := by
    have H : ∀ᵐ u : Fin n→ℝ ∂volume, ∀ T : OrderedTriple n,
        middleOrientation x (rankHeights x lo w u) T≠0 := by
      apply ae_all_iff.mpr; intro T; apply ae_iff.mpr
      simpa only [not_not] using rankOrientation_null x hx lo w hw T
    filter_upwards [H] with u hu
    intro i j k hi hk
    exact hu ⟨⟨i,j,k⟩,hi,hk⟩
  have ae : (fun u : Fin n→ℝ => if convexOrderType n (orderSigns x lo w u) then (1:ℝ) else 0)
      =ᵐ[volume.restrict B] A.indicator (fun _=>1) := by
    filter_upwards [ae_restrict_of_ae gp] with u hu
    have e : orderSigns x lo w u = fun T=>decide (0<middleOrientation x (rankHeights x lo w u) T) := by
      funext T; by_cases h:0<middleOrientation x (rankHeights x lo w u) T <;> simp [orderSigns,h]
    have eq := convexOrderType_iff x _ hx hu
    rw [e]; by_cases h : u∈A
    · simp [eq.mpr h,indicator_of_mem h]
    · have hnot : convexOrderType n _ ≠ true := fun hh => h (eq.mp hh)
      simp [hnot,indicator_of_notMem h]
  change volume.real (B∩A)=∫ u, _ ∂volume.restrict B
  rw [integral_congr_ae ae,integral_indicator_const 1 hA,smul_eq_mul,mul_one,
    measureReal_def,measureReal_def,Measure.restrict_apply hA,Set.inter_comm]

/-- Normalized conditional fixed-cube probability to physical unpacked
ordinate volume; in particular, the strict clustered endpoint comparison is
not lost when passing to the open-neighborhood integral argument. -/
theorem labelledFibre_eq_widths_cube (K : Set Plane) (x : Fin n→ℝ) (hx : StrictMono x)
    (lo w : ℝ→ℝ) (hw : ∀i,0<w (x i))
    (hgraph : ∀i y, (x i,y)∈K ↔ y∈Icc (lo (x i)) (lo (x i)+w (x i))) :
    volume.real (labelledFibre K x) = (∏ i,w (x i))*orderTypeMass (convexOrderType n) lo w x := by
  classical
  let G := Matrix.diagonal (fun i : Fin n => w (x i))
  let a := fun i=>lo (x i)
  let C := cubeEvent x lo w
  have gc (z : Fin n→ℝ) (i : Fin n) : G.toLin' z i = w (x i)*z i := by
    simp [G,Matrix.toLin'_apply,Matrix.mulVec_diagonal]
  have affine (z : Fin n→ℝ) : a+G.toLin' z=rankHeights x lo w z := by
    funext i
    change lo (x i)+G.toLin' z i=lo (x i)+z i*w (x i)
    rw [gc,mul_comm (w (x i))]
  have e : labelledFibre K x = (fun v => a+v) '' (G.toLin' '' C) := by
    ext y
    constructor
    · rintro ⟨b,c⟩
      let z := fun i=>(y i-a i)/w (x i)
      have recon : a+G.toLin' z=y := by
        funext i; simp only [Pi.add_apply,gc,z]; field_simp [(hw i).ne']; ring
      have yh : rankHeights x lo w z=y := (affine z).symm.trans recon
      refine ⟨G.toLin' z,⟨z,⟨⟨?_,?_⟩,by simpa [yh] using c⟩,rfl⟩,recon⟩
      · intro i; exact div_nonneg (sub_nonneg.mpr ((hgraph i _).mp (b i)).1) (hw i).le
      · intro i; apply (div_le_iff₀ (hw i)).mpr
        have h:=((hgraph i _).mp (b i)).2; change y i-lo (x i)≤1*w (x i); linarith
    · rintro ⟨_,⟨z,⟨hz,c⟩,rfl⟩,rfl⟩
      change a+G.toLin' z∈labelledFibre K x
      rw [affine z]; refine ⟨fun i=>(hgraph i _).mpr ?_,c⟩
      change lo (x i) ≤ lo (x i)+z i*w (x i) ∧ lo (x i)+z i*w (x i)≤lo (x i)+w (x i)
      exact ⟨le_add_of_nonneg_right (mul_nonneg (hz.1 i) (hw i).le),
        add_le_add le_rfl (by simpa using mul_le_mul_of_nonneg_right (hz.2 i) (hw i).le)⟩
  have tr : (fun v=>a+v) '' (G.toLin' '' C)=(fun v=> -a+v) ⁻¹' (G.toLin' '' C) := by
    ext v; constructor
    · rintro ⟨u,hu,rfl⟩; simpa using hu
    · intro hv; exact ⟨-a+v,hv,by simp⟩
  rw [e,tr,measureReal_def,measure_preimage_add]
  change volume.real (G.toLin' '' C)=_
  have detEq : G.det=∏i,w (x i) := Matrix.det_diagonal
  have massEq : volume.real C=orderTypeMass (convexOrderType n) lo w x := cube_event_real x lo w hx hw
  rw [real_volume_matrix_image,detEq,abs_of_nonneg (Finset.prod_nonneg (fun i _ => (hw i).le)),massEq]

lemma locally_sorted {n : ℕ} (x : Fin n→ℝ) (hx : StrictMono x) :
    ∀ᶠ z in 𝓝 x, StrictMono z := by
  have h (i j : Fin n) : ∀ᶠ z : Fin n→ℝ in 𝓝 x, i<j → z i<z j := by
    by_cases h : i<j
    · exact (((continuous_apply i).continuousAt.tendsto.eventually_lt
        (continuous_apply j).continuousAt.tendsto (hx h))).mono fun _ hz _ => hz
    · exact .of_forall fun _ h' => (h h').elim
  exact (eventually_all.mpr fun i => eventually_all.mpr (h i)).mono fun _ hz _ _ hij => hz _ _ hij

/-- The probability-normalized ordinate fibre at fixed ordered abscissae
is the unit-cube order-type probability, with no endpoint/AF hypotheses. -/
theorem normalized_labelledFibre_eq_cube (K : Set Plane) (x : Fin n→ℝ) (hx : StrictMono x)
    (lo w : ℝ→ℝ) (hw : ∀i,0<w (x i))
    (hgraph : ∀i y,(x i,y)∈K ↔ y∈Icc (lo (x i)) (lo (x i)+w (x i))) :
    volume.real (labelledFibre K x)/(∏ i,w (x i)) = orderTypeMass (convexOrderType n) lo w x := by
  rw [labelledFibre_eq_widths_cube K x hx lo w hw hgraph]
  field_simp [(Finset.prod_pos fun i _=>hw i).ne']

/-- Continuity of the **true** probability-normalized ordinate fibre inside
the chord projection, with variable positive widths and distinct abscissae. -/
theorem continuousAt_normalized_labelledFibre (K : Set Plane) (D : Set ℝ) (x : Fin n→ℝ)
    (hx : StrictMono x) (hi : ∀i,x i∈interior D) (lo w : ℝ→ℝ) (hw : ∀i,0<w (x i))
    (hl : ∀i,ContinuousAt lo (x i)) (hwc : ∀i,ContinuousAt w (x i))
    (hgraph : ∀q∈D,∀y,(q,y)∈K ↔ y∈Icc (lo q) (lo q+w q)) :
    ContinuousAt (fun u:Fin n→ℝ=>volume.real (labelledFibre K u)/(∏i,w (u i))) x := by
  have hd : ∀ᶠ u in 𝓝 x, ∀i,u i∈interior D := eventually_all.mpr fun i =>
    (continuous_apply i).continuousAt.tendsto (isOpen_interior.mem_nhds (hi i))
  have W : ∀ᶠ u in 𝓝 x, ∀i,0<w (u i) := eventually_all.mpr fun i =>
    ((hwc i).comp (f:=fun z : Fin n→ℝ=>z i) (continuous_apply i).continuousAt).tendsto.eventually_const_lt (hw i)
  have e : (fun u : Fin n→ℝ=>volume.real (labelledFibre K u)/(∏i,w (u i))) =ᶠ[𝓝 x]
      orderTypeMass (convexOrderType n) lo w := by
    filter_upwards [hd,W,locally_sorted x hx] with u hu wu su
    exact normalized_labelledFibre_eq_cube K u su lo w wu (fun i=>hgraph _ (interior_subset (hu i)))
  exact (continuousAt_orderTypeMass _ _ _ _ hx hw hl hwc).congr_of_eventuallyEq e

lemma actual_strict_of_ordered_gap {n : ℕ} {K L : Set Plane}
    (hK : MeasurableSet K) (hL : MeasurableSet L) (area : volume K=volume L)
    (h0 : volume L≠0) (hfin : volume L≠⊤)
    (hle : ∀ x : Fin n→ℝ, StrictMono x → volume (labelledFibre K x)≤volume (labelledFibre L x))
    (hgap : volume {x : Fin n→ℝ | x∈ordered n ∧ volume (labelledFibre K x)<volume (labelledFibre L x)}≠0) :
    polygonProb n K<polygonProb n L := by
  let ν : Measure (Fin n→ℝ) := volume.restrict (ordered n)
  let C := (volume L)⁻¹^n*(n.factorial:ℝ≥0∞)
  have cpos : C≠0 := by simp [C,hfin,Nat.factorial_ne_zero]
  have cfin : C≠⊤ := ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr h0)) (by simp)
  have eqK : polygonProb n K=C*∫⁻x, volume (labelledFibre K x) ∂ν := by
    rw [polygonProb_ordered _ hK (area.trans_ne h0) (area.trans_ne hfin),area]
  have eqL : polygonProb n L=C*∫⁻x, volume (labelledFibre L x) ∂ν :=
    polygonProb_ordered _ hL h0 hfin
  let : IsProbabilityMeasure (ProbabilityTheory.cond volume K) :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite (area.trans_ne h0) (area.trans_ne hfin)
  have fin : polygonProb n K≠⊤ := by unfold polygonProb iidLaw; exact measure_ne_top _ _
  have fint : (∫⁻x, volume (labelledFibre K x) ∂ν)≠⊤ := by
    intro H; apply fin; rw [eqK,H,ENNReal.mul_top cpos]
  let S := {x : Fin n→ℝ | x∈ordered n ∧ volume (labelledFibre K x)<volume (labelledFibre L x)}
  have pos : ν S≠0 := by
    change volume.restrict (ordered n) S≠0
    rw [Measure.restrict_apply' (measurable_ordered _),inter_eq_left.mpr (fun x hx=>hx.1)]
    exact hgap
  rw [eqK,eqL]
  apply ENNReal.mul_lt_mul_right cpos cfin
  exact lintegral_strict_mono_of_ae_le_of_ae_lt_on (measurable_labelledFibre hL).aemeasurable fint
    ((ae_restrict_iff' (measurable_ordered n)).mpr (.of_forall fun x hx=>hle x hx)) pos
    (.of_forall fun _ hx=>hx.2)

private lemma finite_graph_fibre (K : Set Plane) (x : Fin n→ℝ) (lo w : ℝ→ℝ)
    (hgraph : ∀i y,(x i,y)∈K ↔ y∈Icc (lo (x i)) (lo (x i)+w (x i))) :
    volume (labelledFibre K x)≠⊤ := by
  have inc : labelledFibre K x ⊆ Icc (fun i=>lo (x i)) (fun i=>lo (x i)+w (x i)) :=
    fun _ hy => ⟨fun i=>((hgraph i _).mp (hy.1 i)).1,fun i=>((hgraph i _).mp (hy.1 i)).2⟩
  exact ((measure_mono inc).trans_lt isCompact_Icc.measure_lt_top).ne

/-- Genuine raw conditional mass is continuous as well. This follows by
multiplying the normalized probability by the (continuous) positive widths. -/
theorem continuousAt_actual_fibre (K : Set Plane) (D : Set ℝ) (x : Fin n→ℝ)
    (hx : StrictMono x) (hi : ∀i,x i∈interior D) (lo w : ℝ→ℝ) (hw : ∀i,0<w (x i))
    (hl : ∀i,ContinuousAt lo (x i)) (hwc : ∀i,ContinuousAt w (x i))
    (hgraph : ∀q∈D,∀y,(q,y)∈K ↔ y∈Icc (lo q) (lo q+w q)) :
    ContinuousAt (fun u:Fin n→ℝ=>volume.real (labelledFibre K u)) x := by
  have c (i : Fin n) : ContinuousAt (fun u:Fin n→ℝ=>w (u i)) x :=
    (hwc i).comp (f:=fun z : Fin n→ℝ=>z i) (continuous_apply i).continuousAt
  have wc : ContinuousAt (fun u:Fin n→ℝ=>∏i,w (u i)) x :=
    tendsto_finsetProd Finset.univ (fun i _=>(c i).tendsto)
  have t := (continuousAt_normalized_labelledFibre K D x hx hi lo w hw hl hwc hgraph).mul wc
  apply t.congr_of_eventuallyEq
  have N := wc.tendsto.eventually_const_lt (Finset.prod_pos fun i _=>hw i)
  filter_upwards [N] with u hu
  exact (div_mul_cancel₀ _ hu.ne').symm

/-- A strict gain at ONE interior tuple, together with pointwise weak fibre
domination on all sorted tuples, is enough for strict improvement of the
original normalized iid law of planar convex position. Positivity of the
witness open set is proved here, not passed in. No AF or assumed global
probability comparison in this endpoint. -/
theorem polygonProb_lt_of_one_fibre {K L : Set Plane} (hK : MeasurableSet K)
    (hL : MeasurableSet L) (area : volume K=volume L) (h0 : volume L≠0) (hfin : volume L≠⊤)
    (D : Set ℝ) (x : Fin n→ℝ) (hx : StrictMono x) (hi : ∀i,x i∈interior D)
    (r₁ w₁ r₂ w₂ : ℝ→ℝ) (hw₁ : ∀i,0<w₁ (x i)) (hw₂ : ∀i,0<w₂ (x i))
    (hr₁ : ∀i,ContinuousAt r₁ (x i)) (hc₁ : ∀i,ContinuousAt w₁ (x i))
    (hr₂ : ∀i,ContinuousAt r₂ (x i)) (hc₂ : ∀i,ContinuousAt w₂ (x i))
    (g₁ : ∀q∈D,∀y,(q,y)∈K ↔ y∈Icc (r₁ q) (r₁ q+w₁ q))
    (g₂ : ∀q∈D,∀y,(q,y)∈L ↔ y∈Icc (r₂ q) (r₂ q+w₂ q))
    (hle : ∀u : Fin n→ℝ, StrictMono u → volume (labelledFibre K u)≤volume (labelledFibre L u))
    (hlt : volume.real (labelledFibre K x)<volume.real (labelledFibre L x)) : polygonProb n K<polygonProb n L := by
  have H := (continuousAt_actual_fibre K D x hx hi r₁ w₁ hw₁ hr₁ hc₁ g₁).tendsto.eventually_lt
    (continuousAt_actual_fibre L D x hx hi r₂ w₂ hw₂ hr₂ hc₂ g₂).tendsto hlt
  have dl : ∀ᶠ u in 𝓝 x, ∀i,u i∈interior D := eventually_all.mpr fun i =>
    (continuous_apply i).continuousAt.tendsto (isOpen_interior.mem_nhds (hi i))
  apply actual_strict_of_ordered_gap hK hL area h0 hfin hle (ne_of_gt ?_)
  apply Measure.measure_pos_of_mem_nhds volume (x:=x)
  filter_upwards [H,dl,locally_sorted x hx] with u h du mu
  exact ⟨mu,(ENNReal.toReal_lt_toReal (finite_graph_fibre K u r₁ w₁ (fun i=>g₁ _ (interior_subset (du i))))
    (finite_graph_fibre L u r₂ w₂ (fun i=>g₂ _ (interior_subset (du i))))).mp h⟩

/-- Product of independent *normalized Lebesgue* vertical sections, not a
uniform-measure notation standing for an unspecified conditional kernel. -/
noncomputable def ordinateLaw (x : Fin n→ℝ) (lo w : ℝ→ℝ) : Measure (Fin n→ℝ) :=
  Measure.pi (fun i=>ProbabilityTheory.cond volume (Icc (lo (x i)) (lo (x i)+w (x i))))

theorem ordinateLaw_actual_hull (K : Set Plane) (x : Fin n→ℝ) (hx : StrictMono x) (lo w : ℝ→ℝ)
    (hw : ∀i,0<w (x i)) (hg : ∀i y,(x i,y)∈K ↔ y∈Icc (lo (x i)) (lo (x i)+w (x i))) :
    (ordinateLaw x lo w).real {y | ConvexIndependent ℝ (fun i=>(x i,y i))} =
      orderTypeMass (convexOrderType n) lo w x := by
  let I := fun i : Fin n => Icc (lo (x i)) (lo (x i)+w (x i))
  have mass (i) : volume (I i)=ENNReal.ofReal (w (x i)) := by simp [I,Real.volume_Icc]
  let inst (i : Fin n) : IsProbabilityMeasure (ProbabilityTheory.cond volume (I i)) :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite (by rw [mass]; exact ENNReal.ofReal_ne_zero_iff.mpr (hw i))
      (by rw [mass]; exact ENNReal.ofReal_ne_top)
  let C := ∏ i,(ENNReal.ofReal (w (x i)))⁻¹
  let B := univ.pi I
  have hmB : MeasurableSet B := MeasurableSet.univ_pi (fun i=>measurableSet_Icc)
  have e : ordinateLaw x lo w=C • (volume : Measure (Fin n→ℝ)).restrict B := by
    apply Measure.pi_eq; intro s hs
    rw [Measure.smul_apply,Measure.restrict_apply (MeasurableSet.univ_pi hs)]
    change C*(Measure.pi (fun _ : Fin n=>volume)) (univ.pi s ∩ univ.pi I)=_
    rw [←Set.pi_inter_distrib,Measure.pi_pi]
    have eq (i : Fin n) : (ProbabilityTheory.cond volume (I i)) (s i) =
        (ENNReal.ofReal (w (x i)))⁻¹*volume (I i∩s i) := by
      rw [ProbabilityTheory.cond_apply (show MeasurableSet (I i) from measurableSet_Icc),mass]
    change C*(∏ i,volume (s i∩I i))=∏i,(ProbabilityTheory.cond volume (I i)) (s i)
    simp only [eq,Finset.prod_mul_distrib]
    congr 1; apply Finset.prod_congr rfl; intro i _; rw [inter_comm]
  have sect : {y : Fin n→ℝ | ConvexIndependent ℝ (fun i=>(x i,y i))} ∩ B=labelledFibre K x := by
    ext y; change (_ ∧ y∈univ.pi I) ↔ _ ∧ _
    rw [and_comm]; apply and_congr_left; intro _
    simp only [Set.mem_pi,mem_univ,true_implies,I]
    exact forall_congr' fun i=>(hg i (y i)).symm
  have C' : C.toReal=(∏i, w (x i))⁻¹ := by
    simp only [C,ENNReal.toReal_prod,ENNReal.toReal_inv,←Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl; intro i _; rw [ENNReal.toReal_ofReal (hw i).le]
  rw [measureReal_def,e,Measure.smul_apply,Measure.restrict_apply' hmB,smul_eq_mul,sect,ENNReal.toReal_mul,C']
  rw [←measureReal_def,←div_eq_inv_mul,normalized_labelledFibre_eq_cube K x hx lo w hw hg]

#print axioms ordinateLaw_actual_hull
#print axioms polygonProb_lt_of_one_fibre
#print axioms labelledFibre_eq_widths_cube
#print axioms continuousAt_normalized_labelledFibre
end
end KiwiLean.S0004.IID
```

### `optional/s0004-ellipse-iid/StrictTransfer.lean`

`SHA-256 db55177395583e148c660cb95fedd63208c2670d9d0ee81850b41d85a783893e`

```lean
import OrderTypeLaw
import SteinerIID
import S0004StrictPhysical
import Mathlib.Analysis.Convex.Continuous

/-! From the genuine strict clustered conditional comparison to strictly
larger normalized iid polygon probability, without assuming that one
exceptional tuple has positive measure. Only the original finite-n
conditional AF/strict-cluster proofs from the ellipse lane are imported. -/
namespace KiwiLean.S0004.IID
open Set MeasureTheory Filter
open scoped ENNReal BigOperators Topology
noncomputable section

private def lowerFn (H J : ℝ→ℝ) (t q : ℝ) := t*midChord H J q-halfWidth H J q
private def widthFn (H J : ℝ→ℝ) (q : ℝ) := H q+J q

private lemma slab_graph {D : Set ℝ} (H J : ℝ→ℝ) (t : ℝ) {q : ℝ} (hq : q∈D) (y : ℝ) :
    (q,y)∈slab D H J t ↔ y∈Icc (lowerFn H J t q) (lowerFn H J t q+widthFn H J q) := by
  have eq : lowerFn H J t q+widthFn H J q=t*midChord H J q+halfWidth H J q := by
    unfold lowerFn widthFn halfWidth; ring
  rw [eq]; exact and_iff_right hq

/-- A nonzero chord-centre bend at any three interior projection points
forces a strict comparison of the actual n=k+4 iid convex-position
probabilities. The proof uses a full-dimensional neighborhood of *ordered*
abscissae which remains in the physical projection, not the single cluster. -/
theorem iid_steiner_strict (k : ℕ) {D : Set ℝ} (hd : Convex ℝ D) (hD : MeasurableSet D)
    {H J : ℝ→ℝ} (hHm : Measurable H) (hJm : Measurable J)
    (hH : ConcaveOn ℝ D H) (hJ : ConcaveOn ℝ D J)
    (hwidth : ∀q∈interior D,0<H q+J q) {a s b : ℝ} (ha : a∈interior D) (hb : b∈interior D)
    (hs : a<s) (hb' : s<b) (hbend : bend H J a s b≠0)
    (h0 : volume (slab D H J 0)≠0) (hfin : volume (slab D H J 0)≠⊤) :
    polygonProb (k+4) (slab D H J 1)<polygonProb (k+4) (slab D H J 0) := by
  let m := k+2
  let w := widthFn H J
  let lo := lowerFn H J
  let K := slab D H J
  have iab : Icc a b ⊆ interior D := hd.interior.ordConnected.out ha hb
  have hHD := hH.subset (iab.trans interior_subset) (convex_Icc ..)
  have hJD := hJ.subset (iab.trans interior_subset) (convex_Icc ..)
  obtain ⟨e,he,hgap⟩ := ((eventually_uniformCluster_strict k hs hb').and
    (strict_physical_cluster k H J hs hb' hHD hJD
      (by dsimp [halfWidth]; linarith [hwidth a ha]) (by dsimp [halfWidth]; linarith [hwidth b hb])
      (hwidth s (iab ⟨hs.le,hb'.le⟩)) hbend)).exists
  let z := uniformCluster k a s b e
  let x := absc m z
  have hx : StrictMono x := absc_strict he
  have ends : z 0=a ∧ z (m+1)=b := uniformCluster_ends k a s b e
  have inD (i) : x i∈interior D := by
    apply iab; rw [←ends.1,←ends.2]; exact ⟨he.monotone (Nat.zero_le _),he.monotone (by have H':=i.isLt; omega)⟩
  have hcH (q) (hq:q∈interior D) : ContinuousAt H q :=
    (hH.continuousOn_interior hq).continuousAt (isOpen_interior.mem_nhds hq)
  have hcJ (q) (hq:q∈interior D) : ContinuousAt J q :=
    (hJ.continuousOn_interior hq).continuousAt (isOpen_interior.mem_nhds hq)
  have hcontlo (t : ℝ) (i) : ContinuousAt (lo t) (x i) :=
    (continuousAt_const.mul (((hcH _ (inD i)).sub (hcJ _ (inD i))).div_const 2)).sub
      (((hcH _ (inD i)).add (hcJ _ (inD i))).div_const 2)
  have hwc (i) : ContinuousAt w (x i) := (hcH _ (inD i)).add (hcJ _ (inD i))
  have hw (i) : 0<w (x i) := hwidth _ (inD i)
  have endpoint (t : ℝ) (ht : t∈Icc (-1:ℝ) 1) :
      volume.real (labelledFibre (K t) x)=endpointAverage m z H J t := by
    have Hc : ConcaveOn ℝ (Icc (z 0) (z (m+1))) H := by simpa [ends.1,ends.2] using hHD
    have Jc : ConcaveOn ℝ (Icc (z 0) (z (m+1))) J := by simpa [ends.1,ends.2] using hJD
    rw [measureReal_def,labelledFibre_eq_endpointAverage z he D (fun i=>interior_subset (inD i)) H J
      (slab_measurable hD hHm hJm t) Hc Jc ht,ENNReal.toReal_ofReal]
    exact integral_nonneg (rectangleAssignment_nonneg ..)
  have ht1 : (1:ℝ)∈Icc (-1:ℝ) 1 := by constructor <;> norm_num
  have ht0 : (0:ℝ)∈Icc (-1:ℝ) 1 := by constructor <;> norm_num
  have gap : volume.real (labelledFibre (K 1) x)<volume.real (labelledFibre (K 0) x) := by
    rw [endpoint 1 ht1,endpoint 0 ht0]; exact hgap
  exact polygonProb_lt_of_one_fibre (slab_measurable hD hHm hJm 1) (slab_measurable hD hHm hJm 0)
    (slab_area_eq D hD H J hHm hJm 1) h0 hfin D x hx inD (lo 1) w (lo 0) w hw hw
    (hcontlo 1) hwc (hcontlo 0) hwc (fun _ hq=>slab_graph H J 1 hq) (fun _ hq=>slab_graph H J 0 hq)
    (labelledFibre_steiner hd hD hHm hJm hH hJ (by change 0<k+2; omega) ht1) gap

#print axioms iid_steiner_strict
end
end KiwiLean.S0004.IID
```

## Optional independent regression (not a kernel proof)

`audit_iid_bridge.py`, SHA-256 `8d44ed7047fd699ca5196dfcb2a771545f11716d85985add1db3d2a942282613`. Requires only the Python standard library.

```python
"""Independent, deterministic finite checks. No Lean claims are inferred from these tests."""
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random
import json
from math import sqrt


def turn(x,y,i,j,k):
    return (x[k]-x[i])*y[j]-(x[k]-x[j])*y[i]-(x[j]-x[i])*y[k]


def true_extreme(x,y):
    # Andrew's planar convex hull, deleting collinear edge points. Sort the
    # points afresh; do not use the orientation predicate or chain cells below.
    P=sorted(zip(x,y))
    def chain(P):
        ret=[]
        for p in P:
            while len(ret)>=2:
                a,b=ret[-2:]
                cross=(b[0]-a[0])*(p[1]-a[1])-(b[1]-a[1])*(p[0]-a[0])
                if cross>0: break
                ret.pop()
            ret.append(p)
        return ret
    return len(set(chain(P)[:-1]+chain(P[::-1])[:-1]))==len(P)


def sides(x,y):
    return all((all(turn(x,y,i,j,k)>0 for i in range(j) for k in range(j+1,len(x))) or
                all(turn(x,y,i,j,k)<0 for i in range(j) for k in range(j+1,len(x)))) for j in range(len(x)))


def flattened(x,y):
    # Multiply by positive endpoint separation to use exact integers, even
    # for a line with non-integral slope and unequal physical endpoint heights.
    return [(x[-1]-x[0])*h-(x[-1]-u)*y[0]-(u-x[0])*y[-1] for u,h in zip(x,y)]


def height_cell(x,z,S):
    m=len(z)-2
    for subset,sgn in ((S,1),(set(range(m))-set(S),-1)):
        inds=[0]+[j+1 for j in sorted(subset)]+[m+1]
        if any(sgn*z[j]<0 for j in inds): return False
        if any(sgn*turn(x,z,*inds[j:j+3])<0 for j in range(len(inds)-2)): return False
    return True


def gp(x,y): return all(turn(x,y,*I)!=0 for I in combinations(range(len(x)),3))

def check(x,y,exhaustive):
    z=flattened(x,y); alltrip=list(combinations(range(len(x)),3))
    assert all(turn(x,z,*I)==(x[-1]-x[0])*turn(x,y,*I) for I in alltrip)
    if not gp(x,y): return 0
    assert true_extreme(x,y)==sides(x,y)==sides(x,z)
    S={i for i in range(len(x)-2) if z[i+1]>0}
    assert not any(z[i]==0 for i in range(1,len(x)-1))
    assert height_cell(x,z,S)==sides(x,y)
    if exhaustive:
        A=[set(idx for idx,b in enumerate(bits) if b) for bits in product([0,1],repeat=len(S)+len(set(range(len(x)-2))-S))]
        assert sum(height_cell(x,z,s) for s in A)==int(sides(x,y))
    return 1

# Exact rational half-plane clipping for the m=2 ordinate fibre.
def clip(P,a,b,c):
    result=[]
    for i,p in enumerate(P):
        q=P[(i+1)%len(P)]; h=lambda v:a*v[0]+b*v[1]+c
        if h(p)>=0: result.append(p)
        if h(p)*h(q)<0:
            t=h(p)/(h(p)-h(q)); result.append(tuple(p[l]+t*(q[l]-p[l]) for l in (0,1)))
    return result

def area(P):
    return abs(sum((u[0]*P[(i+1)%len(P)][1]-u[1]*P[(i+1)%len(P)][0] for i,u in enumerate(P)),Q(0)))/2

def box(l,r,d,u): return [(Q(l),Q(d)),(Q(r),Q(d)),(Q(r),Q(u)),(Q(l),Q(u))]

def clipped(x,P,I,sgn):
    coeff=lambda b,c:sgn*turn(x,[0,b,c,0],*I)
    return clip(P,coeff(1,0),coeff(0,1),Q(0))

def cell_area(x,a,b):
    P=box(0,a,0,b)
    for I in [(0,1,2),(1,2,3)]: P=clipped(x,P,I,1)
    return area(P)

def test_fibre(x,U,V):
    # Independently integrate the true hull sign test: classify the two middle
    # vertices above/below every bracketing chord, INCLUDING opposite chain,
    # before clipping. Unlike the selected-chain product this sees all triples.
    true=Q(0)
    for d,e in product([-1,1],repeat=2):
        P=box(-V[0],U[0],-V[1],U[1]);
        for I,sgn in [((0,1,2),d),((0,1,3),d),((0,2,3),e),((1,2,3),e)]: P=clipped(x,P,I,sgn)
        true+=area(P)
    split=cell_area(x,*U)+cell_area(x,*V)+U[0]*V[1]+V[0]*U[1]
    assert true==split,(x,U,V,true,split)
    return true

def determinant(M):
    sign=Q(1)
    for i in range(len(M)):
        k=next((k for k in range(i,len(M)) if M[k][i]),None)
        if k is None: return Q(0)
        if k!=i: M[i],M[k]=M[k],M[i]; sign=-sign
        pivot=M[i][i];sign*=pivot
        for k in range(i+1,len(M)):
            rate=M[k][i]/pivot
            for j in range(i,len(M)): M[k][j]-=rate*M[i][j]
    return sign

def moving_jacobian(x):
    delta=x[-1]-x[0]
    return determinant([[Q(x[-1]-q,delta),Q(q-x[0],delta)]+[Q(r==col+1) for col in range(len(x)-2)] for r,q in enumerate(x)])

def run():
    rng=Random(20261223); G={}; ties=0
    for n in range(3,10):
        good=0
        for trial in range(3500):
            x=sorted(rng.sample(range(-24,25),n)); y=[rng.randint(-23,23) for _ in x]
            z=check(x,y,trial<150 or n<=4); good+=z; ties+=1-z
        G[n]=good
    # Degenerate ordinate with both endpoints on baseline: two assignments tie
    # and hull falsifies if a middle point is collinear on an edge. a.e. cannot
    # be promoted to equality of sets without extra assumptions.
    x=[0,1,2]; y=[7,10,13]; z=flattened(x,y)
    assert not true_extreme(x,y) and height_cell(x,z,set()) and height_cell(x,z,{0})
    fixtures=[]
    for z in [([0,1,2,3],(1,1),(1,1)),([0,2,5,11],(2,3),(4,1)),([2,5,6,13],(3,2),(1,4))]:
        fixtures.append(str(test_fibre(*z)))
    assert fixtures[0]=='3'
    for _ in range(1000):
        x=sorted(rng.sample(range(-11,12),4)); U=tuple(rng.randrange(1,8) for _ in range(2)); V=tuple(rng.randrange(1,8) for _ in range(2)); test_fibre(x,U,V)
    assert check([-2,5],[42,-6],True)==1
    jac=0
    for n in range(2,11):
        for _ in range(40):
            x=sorted(rng.sample(range(-100,101),n)); assert moving_jacobian(x)==(-1)**(n-2);jac+=1
    print(json.dumps({'seed':20261223,'nondegenerate_two_endpoints_empty_chain':True,'exact_moving_baseline_jacobians':jac,'independent_order_type_and_hull_by_n':G,'random_tied_triples_excluded':ties,'exact_conditional_area_tests':1003,'fixed_unnormalized_areas':fixtures,'conditional_square_fibre_probability':'3/4','degenerate_multiple_assignments_witness':True},indent=2))

if __name__=='__main__': run()
```

Exact deterministic output:

```json
{
  "seed": 20261223,
  "nondegenerate_two_endpoints_empty_chain": true,
  "exact_moving_baseline_jacobians": 360,
  "independent_order_type_and_hull_by_n": {
    "3": 3494,
    "4": 3474,
    "5": 3441,
    "6": 3375,
    "7": 3236,
    "8": 3140,
    "9": 2931
  },
  "random_tied_triples_excluded": 1409,
  "exact_conditional_area_tests": 1003,
  "fixed_unnormalized_areas": [
    "3",
    "209/12",
    "5045/336"
  ],
  "conditional_square_fibre_probability": "3/4",
  "degenerate_multiple_assignments_witness": true
}
```
