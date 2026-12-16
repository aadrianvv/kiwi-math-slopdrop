import KiwiLean.R398.ReachExterior
import Mathlib.Combinatorics.SetFamily.HarrisKleitman

/-! Harris positive association for the actual full-plane critical law,
restricted to increasing events with finite coordinate support. The
finite Harris–Kleitman inequality is applied to the family of open
subsets and then transported through the product restriction map. -/

namespace KiwiLean.R398.Arm

open Set MeasureTheory ProbabilityTheory
open KiwiLean.R404.Triangular
open scoped ENNReal Classical
noncomputable section

def SiteLocal (A : Set Site) (E : Set Config) : Prop :=
  ∀ ⦃ω ν : Config⦄, (∀ x ∈ A, ω x = ν x) → (ω ∈ E ↔ ν ∈ E)

theorem SiteLocal.mono {A B : Set Site} {E : Set Config}
    (loc : SiteLocal A E) (sub : A ⊆ B) : SiteLocal B E := by
  intro ω ν h
  exact loc (fun x hx => h x (sub hx))

theorem SiteLocal.inter {A B : Set Site} {E F : Set Config}
    (locE : SiteLocal A E) (locF : SiteLocal B F) : SiteLocal (A ∪ B) (E ∩ F) := by
  intro ω ν h
  exact and_congr (locE (fun x hx => h x (Or.inl hx))) (locF (fun x hx => h x (Or.inr hx)))

theorem SiteLocal.measurableSet {A : Set Site} {E : Set Config}
    (loc : SiteLocal A E) (fin : A.Finite) : MeasurableSet E := by
  obtain ⟨B,hB,h⟩ := cylinder_pullback (E := E) fin (fun ω ν h => loc (ω := ω) (ν := ν) h)
  rw [h]
  exact hB.preimage (Measurable.of_eval fun _ => measurable_pi_apply _)

private def fairBits (ι : Type*) [Fintype ι] : Measure (ι → Bool) :=
  Measure.pi (fun _ : ι => bernoulliMeasure true false critical)

private instance (ι : Type*) [Fintype ι] : IsProbabilityMeasure (fairBits ι) := by
  unfold fairBits
  infer_instance

private def bitsOf {ι : Type*} (s : Finset ι) (i : ι) : Bool := decide (i ∈ s)

private theorem bitsOf_mono {ι : Type*} : Monotone (@bitsOf ι) := by
  intro s t h i
  by_cases hi : i ∈ s
  · simp [bitsOf,hi,h hi]
  · simp [bitsOf,hi]

private theorem bitsOf_injective {ι : Type*} : Function.Injective (@bitsOf ι) := by
  intro s t h
  ext i
  have hh := congrFun h i
  simpa only [bitsOf,decide_eq_decide] using hh

private theorem bitsOf_surjective {ι : Type*} [Fintype ι] : Function.Surjective (@bitsOf ι) := by
  intro f
  refine ⟨Finset.univ.filter (fun i => f i = true),?_⟩
  funext i
  simp only [bitsOf,Finset.mem_filter,Finset.mem_univ,true_and]
  cases f i <;> simp

private def family {ι : Type*} [Fintype ι] (E : Set (ι → Bool)) : Finset (Finset ι) :=
  Finset.univ.filter (fun s => bitsOf s ∈ E)

private theorem family_upper {ι : Type*} [Fintype ι] {E : Set (ι → Bool)}
    (hE : IsUpperSet E) : IsUpperSet (family E : Set (Finset ι)) := by
  intro s t h hmem
  simp only [Finset.mem_coe,family,Finset.mem_filter,Finset.mem_univ,true_and] at hmem ⊢
  exact hE (bitsOf_mono h) hmem

private theorem family_inter {ι : Type*} [Fintype ι] (E F : Set (ι → Bool)) :
    family (E ∩ F) = family E ∩ family F := by
  ext s
  simp [family]

private theorem single_bit (b : Bool) : (bernoulliMeasure true false critical).real {b} = 1/2 := by
  cases b
  · rw [bernoulliMeasure_real_apply_of_notMem_of_mem critical (measurableSet_singleton _) (by simp) (by simp)]
    norm_num [critical]
  · rw [bernoulliMeasure_real_apply_of_mem_of_notMem critical (measurableSet_singleton _) (by simp) (by simp)]
    rfl

private theorem fairBits_singleton {ι : Type*} [Fintype ι] (x : ι → Bool) :
    (fairBits ι).real {x} = (1/2:ℝ)^Fintype.card ι := by
  rw [fairBits,measureReal_def,Measure.pi_singleton,ENNReal.toReal_prod]
  simp only [← measureReal_def,single_bit,Finset.prod_const,Finset.card_univ]

private theorem family_mass {ι : Type*} [Fintype ι] (E : Set (ι → Bool)) :
    (fairBits ι).real E = (family E).card / (2:ℝ)^Fintype.card ι := by
  have he : E = ⋃ s : family E, ({bitsOf s.val} : Set (ι → Bool)) := by
    ext x
    rw [mem_iUnion]
    constructor
    · intro hx
      obtain ⟨s,rfl⟩ := bitsOf_surjective x
      exact ⟨⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩,mem_singleton _⟩
    · rintro ⟨⟨s,hs⟩,rfl⟩
      exact (Finset.mem_filter.mp hs).2
  have hd : Pairwise (Function.onFun Disjoint (fun s : family E =>
      ({bitsOf s.val} : Set (ι → Bool)))) := by
    intro s t h
    exact disjoint_singleton.mpr (fun hh => h (Subtype.ext (bitsOf_injective hh)))
  calc
    _ = ∑ s : family E, (fairBits ι).real {bitsOf s.val} := by
      conv_lhs => rw [he]
      exact measureReal_iUnion_fintype hd (fun _ => measurableSet_singleton _)
    _ = _ := by
      simp only [fairBits_singleton,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,div_pow,one_pow]
      ring

private theorem finite_harris {ι : Type*} [Fintype ι] {E F : Set (ι → Bool)}
    (hE : IsUpperSet E) (hF : IsUpperSet F) :
    (fairBits ι).real E * (fairBits ι).real F ≤ (fairBits ι).real (E ∩ F) := by
  have h := (family_upper hE).le_card_inter_finset (family_upper hF)
  have hc : ((family E).card:ℝ)*((family F).card:ℝ) ≤
      (2:ℝ)^Fintype.card ι*((family E ∩ family F).card:ℝ) := by exact_mod_cast h
  rw [family_mass,family_mass,family_mass,family_inter,div_mul_div_comm]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have hh := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (2:ℝ)^Fintype.card ι)
  convert hh using 1; ring

private theorem finite_critical_restriction {A : Set Site} [Fintype A] :
    MeasurePreserving (fun ω : Config => fun x : A => ω x.val) (siteLaw critical) (fairBits A) := by
  refine ⟨Measurable.of_eval fun _ => measurable_pi_apply _,?_⟩
  rw [siteLaw,show (fun (ω : Config) (x : A) => ω x.val) = A.domRestrict by rfl,
    Measure.infinitePi_map_restrict',Measure.infinitePi_eq_pi]
  rfl

/-- Two increasing cylinder events positively correlate under the actual
critical product measure. The supports may overlap. -/
theorem critical_harris {A B : Set Site} (fA : A.Finite) (fB : B.Finite) {E F : Set Config}
    (hE : IsUpperSet E) (hF : IsUpperSet F) (e : SiteLocal A E) (f : SiteLocal B F) :
    (siteLaw critical).real E * (siteLaw critical).real F ≤ (siteLaw critical).real (E ∩ F) := by
  let S := A ∪ B
  let _ : Finite S := (fA.union fB).to_subtype
  let _ : Fintype S := Fintype.ofFinite S
  let ext : (S → Bool) → Config := fun x s => if hs : s ∈ S then x ⟨s,hs⟩ else false
  let proj : Config → (S → Bool) := fun ω s => ω s.val
  have hm : Monotone ext := by
    intro x y h s
    by_cases hs : s ∈ S
    · simpa only [ext,hs,dite_true] using h ⟨s,hs⟩
    · simp [ext,hs]
  have hE' : IsUpperSet (ext ⁻¹' E) := by intro x y h xy; exact hE (hm h) xy
  have hF' : IsUpperSet (ext ⁻¹' F) := by intro x y h xy; exact hF (hm h) xy
  have eE : proj ⁻¹' (ext ⁻¹' E) = E := by
    ext ω
    exact (e (ω := ω) (ν := ext (proj ω)) (fun s hs => by simp [ext,proj,show s ∈ S from Or.inl hs])).symm
  have eF : proj ⁻¹' (ext ⁻¹' F) = F := by
    ext ω
    exact (f (ω := ω) (ν := ext (proj ω)) (fun s hs => by simp [ext,proj,show s ∈ S from Or.inr hs])).symm
  have mp : MeasurePreserving proj (siteLaw critical) (fairBits S) := finite_critical_restriction
  have hpre (T : Set (S → Bool)) : (siteLaw critical).real (proj ⁻¹' T) = (fairBits S).real T :=
    mp.measureReal_preimage (Set.to_countable _).measurableSet.nullMeasurableSet
  rw [← eE,← eF,← preimage_inter,hpre,hpre,hpre]
  exact finite_harris hE' hF'

end
end KiwiLean.R398.Arm
