module

public import KiwiLean.P5a.SpreadAge
public import KiwiLean.P5a.SpreadFreeze
public import KiwiLean.P5a.SpreadMass
public import KiwiLean.P5a.SpreadConditional

/-! # Subprobability envelopes for each age

Freeze all trailing increments and use the good first sum only on
its bounded-density part. The terminal class uses its small total mass
instead. Both envelopes cost a geometric factor in the age. -/

@[expose] public section
namespace KiwiLean.P5a.Spread
open Filter MeasureTheory ProbabilityTheory Finset Real
open scoped ProbabilityTheory

set_option maxHeartbeats 1000000

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  {X : ℕ → Ω → ℝ} {a : ℤ → ℝ} {K n H M : ℕ} {A : Set (ℕ → ℝ)}

structure Component (X : ℕ → Ω → ℝ) (μ : Measure Ω) (L : ℕ) (G : Set (ℕ → ℝ))
    (B D : ℝ) : Prop where
  mark : Mark L G
  hB : 0 ≤ B
  hD : 0 ≤ D
  positive : 0 < μ.real (sample X ⁻¹' G)
  support : ∀ x ∈ G, |walk x L| ≤ B
  bound : ∀ y : ℝ, ∀ M : ℕ, 0 < M →
    μ.real {ω | sample X ω ∈ G ∧ y ≤ walk (sample X ω) L ∧
      walk (sample X ω) L < y + 1/(M:ℝ)} ≤ D/M

variable {L J k : ℕ} {G : Set (ℕ → ℝ)} {B D : ℝ}

private theorem position {s y x δ : ℝ} {z : ℤ} (hy : (z:ℝ) ≤ y) (hu : y+δ ≤ z+1)
    (hl : y ≤ s+x) (hr : s+x < y+δ) : |x + (⌊s-(z:ℝ)⌋:ℝ)| ≤ 1 := by
  obtain hf := Int.floor_le (s-(z:ℝ))
  obtain hg := Int.lt_floor_add_one (s-(z:ℝ))
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem regular (h : IID X μ) (hc : Component X μ L G B D)
    (hk : k ≠ J) (hM : 0 < M) :
    Envelope X μ (L*(k+1)) (age L J k G) M
      (fun j => D * localMass μ (sample X ⁻¹' bad L G k)
        (fun ω => walk (sample X ω) (L*k)) (B+1) j) := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  intro s z y hy hu
  let j := ⌊s-(z:ℝ)⌋
  let R (u : ℕ → ℝ) := walk u (L*k)
  let V := bad L G k ∩ {u | |R u + (j:ℝ)| ≤ B+1}
  have hmV : MeasurableSet V := (bad_mark hc.mark k).meas.inter
    (measurableSet_le (continuous_abs.measurable.comp ((measurable_walk (L*k)).add_const (j:ℝ))) measurable_const)
  let U := {p : (ℕ → ℝ) × (ℕ → ℝ) | p.2 ∈ G ∧ p.1 ∈ bad L G k ∧
    y ≤ s + (walk p.2 L + R p.1) ∧ s + (walk p.2 L + R p.1) < y + 1/(M:ℝ)}
  have hmU : MeasurableSet U := by
    have hm : Measurable (fun p : (ℕ → ℝ) × (ℕ → ℝ) => s + (walk p.2 L + R p.1)) :=
      (((measurable_walk L).comp measurable_snd).add ((measurable_walk (L*k)).comp
        measurable_fst)).const_add _
    exact (hc.mark.meas.preimage measurable_snd).inter
      (((bad_mark hc.mark k).meas.preimage measurable_fst).inter
        ((measurableSet_le measurable_const hm).inter (measurableSet_lt hm measurable_const)))
  have hp (u x x' : ℕ → ℝ) (he : ∀ i < L, x i = x' i) : (u,x) ∈ U ↔ (u,x') ∈ U := by
    have hw : walk x L = walk x' L := sum_congr rfl fun _ hi => he _ (mem_range.mp hi)
    simp only [U,Set.mem_ofPred_eq,hc.mark.agrees _ _ he,hw]
  have hv (u x) (hu' : (u,x) ∈ U) : u ∈ V := by
    obtain ⟨hg,hb,hl,hr⟩ := hu'
    have hh := abs_le.mp (position (x := walk x L + R u) hy hu hl hr)
    have hs := abs_le.mp (hc.support x hg)
    have hh' : |R u + (⌊s-(z:ℝ)⌋:ℝ)| ≤ B+1 :=
      abs_le.mpr ⟨by linarith only [hh.1,hs.2],by linarith only [hh.2,hs.1]⟩
    exact ⟨hb,hh'⟩
  have hb (u) (_ : u ∈ V) : μ.real {ω | (u,sample X ω) ∈ U} ≤ D/M := by
    refine le_trans (measureReal_mono ?_ (measure_ne_top μ _)) (hc.bound (y-s-R u) M hM)
    intro ω hω
    obtain ⟨hg,_,hl,hr⟩ := hω
    exact ⟨hg,by linarith,by linarith⟩
  refine le_trans (measureReal_mono ?_ (measure_ne_top μ _))
    ((freeze h hmV hmU hp hv hb).trans_eq ?_)
  · intro ω hω
    obtain ⟨hh,hl,hr⟩ := hω
    rw [age,ite_eq_right hk] at hh
    rw [Nat.mul_succ,Nat.add_comm,walk_add] at hl hr
    exact ⟨hh.1,hh.2,hl,hr⟩
  · change D/(M:ℝ) * μ.real (sample X ⁻¹' V) = D * μ.real (sample X ⁻¹' V) / M
    rw [div_mul_eq_mul_div]

private theorem terminal [IsProbabilityMeasure μ] (k : ℕ) :
    Envelope X μ (L*(k+1)) (age L k k G) 1
      (localMass μ (sample X ⁻¹' age L k k G) (fun ω => walk (sample X ω) (L*(k+1))) 1) := by
  intro s z y hy hu
  simp only [Nat.cast_one,div_one] at hu ⊢
  unfold localMass
  apply measureReal_mono _ (measure_ne_top μ _)
  rintro ω ⟨hm,hl,hr⟩
  exact ⟨hm,position hy hu hl hr⟩

theorem Component.envelopes (hc : Component X μ L G B D) (h : IID X μ)
    (J k : ℕ) (hM : 0 < M) (hlast : k = J → M = 1) :
    ∃ a : ℤ → ℝ, (∀ j, 0 ≤ a j) ∧ Summable a ∧
      (∑' j, a j) ≤ (D*(2*B+3)+3) * μ.real (sample X ⁻¹' Gᶜ)^k ∧
      Envelope X μ (L*(k+1)) (age L J k G) M a := by
  have : IsProbabilityMeasure μ := h.indep.isProbabilityMeasure
  have hd := hc.hD
  have hb := hc.hB
  have hq : 0 ≤ μ.real (sample X ⁻¹' Gᶜ) := measureReal_nonneg
  by_cases hk : k = J
  · have hm := hlast hk
    subst J
    subst M
    have ha := (age_mark hc.mark k k).meas.preimage h.sample_meas
    obtain ⟨hs,hu⟩ := local_mass (μ := μ) ha
      ((measurable_walk (L*(k+1))).comp h.sample_meas) (by norm_num : (0:ℝ) ≤ 1)
    have he : μ.real (sample X ⁻¹' age L k k G) = μ.real (sample X ⁻¹' Gᶜ)^k := by
      rw [age,ite_eq_left rfl,Set.univ_inter,Set.preimage_preimage,← bad_mass h hc.mark k]
      exact congrArg ENNReal.toReal ((h.shift_law L).measure_mem_eq (bad_mark hc.mark k).meas)
    rw [he] at hu
    exact ⟨_,fun _ => measureReal_nonneg,hs,hu.trans (mul_le_mul_of_nonneg_right
      (by linarith [show 0 ≤ D*(2*B+3) by positivity]) (by positivity)),terminal k⟩
  obtain ⟨hs,hu⟩ := local_mass (μ := μ) ((bad_mark hc.mark k).meas.preimage h.sample_meas)
    ((measurable_walk (L*k)).comp h.sample_meas) (by positivity : 0 ≤ B+1)
  rw [bad_mass h hc.mark k] at hu
  refine ⟨_,fun _ => mul_nonneg hd measureReal_nonneg,hs.mul_left D,?_,regular h hc hk hM⟩
  rw [tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left hu hd).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end KiwiLean.P5a.Spread
