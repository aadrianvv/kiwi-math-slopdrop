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
