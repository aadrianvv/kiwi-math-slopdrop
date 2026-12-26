import KiwiLean.S0009.GridCoins

/-! Disjoint successive blocks are independent copies of the initial block. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal

namespace Grid
variable {μ : Measure Path} [IsProbabilityMeasure μ]

variable {K m : ℕ}

private lemma independent_rows {Z : Fin K × Fin m → Path → ℝ}
    (hi : iIndepFun Z μ) (hm : ∀ i, Measurable (Z i)) :
    iIndepFun (fun (i : Fin K) (w : Path) (j : Fin m) => Z (i,j) w) μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s A
  induction s using Finset.induction_on with
  | empty => intro; simp
  | @insert i s h ih =>
    intro H
    let L := {p : Fin K × Fin m | p.1 = i}
    let R := {p : Fin K × Fin m | p.1 ∈ s}
    have hd : Disjoint L R := by
      rw [Set.disjoint_left]
      exact fun p (hp : p.1 = i) (hq : p.1 ∈ s) => h (hp ▸ hq)
    let l (x : L → ℝ) (j : Fin m) := x ⟨(i,j), rfl⟩
    let r (a : Fin K) (ha : a ∈ s) (x : R → ℝ) (j : Fin m) := x ⟨(a,j), ha⟩
    have hl : Measurable (l) := Measurable.of_eval fun _ => measurable_pi_apply _
    have hr (a) (ha) : Measurable (r a ha) := Measurable.of_eval fun _ => measurable_pi_apply _
    have hs (a) (ha : a ∈ s) := H a (Finset.mem_insert_of_mem ha)
    have e := (hi.indepFun_set L R hd hm).measure_inter_preimage_eq_mul
      (l ⁻¹' A i) (⋂ a, ⋂ ha : a ∈ s, r a ha ⁻¹' A a)
      (hl (H i (Finset.mem_insert_self _ _)))
      (MeasurableSet.iInter fun a => MeasurableSet.iInter fun ha => hr a ha (hs a ha))
    rw [Finset.set_biInter_insert, Finset.prod_insert h, ← ih hs]
    simp only [preimage_iInter] at e
    exact e

def raw (i m : ℕ) (w : Path) (j : Fin m) := coin (i*m+j.val) w

lemma measurable_raw (i m : ℕ) : Measurable (raw i m) :=
  Measurable.of_eval fun _ => measurable_coin _

lemma flat_inj : Function.Injective (fun p : Fin K × Fin m => p.1.val*m+p.2.val) := by
  rintro ⟨i,j⟩ ⟨a,b⟩ (e : i.val*m+j.val = a.val*m+b.val)
  have f : i = a := by
    apply Fin.ext
    rcases lt_trichotomy i.val a.val with h | h | h
    · have := Nat.mul_le_mul_right m h
      rw [Nat.succ_mul] at this
      omega
    · exact h
    · have := Nat.mul_le_mul_right m h
      rw [Nat.succ_mul] at this
      omega
  subst a
  exact Prod.ext rfl (Fin.ext (Nat.add_left_cancel e))

def normalize (v : Fin m → ℝ) : ℝ := (√(m:ℝ))⁻¹ * ∑ j, v j

lemma measurable_normalize : Measurable (normalize (m := m)) := by
  unfold normalize
  fun_prop

def block (m : ℕ) (i : Fin K) := normalize ∘ raw i.val m

lemma measurable_block (m : ℕ) (i : Fin K) : Measurable (block m i) :=
  measurable_normalize.comp (measurable_raw _ _)

lemma block_indep (S : Simple μ) (m : ℕ) : iIndepFun (block (K := K) m) μ :=
  (independent_rows ((independent S).precomp (flat_inj (K := K) (m := m)))
    (fun _ => measurable_coin _)).comp (fun _ => normalize) (fun _ => measurable_normalize)

lemma raw_law (S : Simple μ) (i m : ℕ) :
    μ.map (raw i m) = Measure.pi (fun _ : Fin m => μ.map (coin 0)) := by
  have E : Function.Injective (fun j : Fin m => i*m+j.val) :=
    fun _ _ e => Fin.ext (Nat.add_left_cancel e)
  have he := ((independent S).precomp E).map_fun_eq_pi_map
    (fun _ => (measurable_coin _).aemeasurable)
  refine he.trans ?_
  exact congrArg Measure.pi (funext fun _ => (coin_law S _).map_eq)

lemma block_map (S : Simple μ) (m : ℕ) (i : Fin K) :
    μ.map (block m i) = μ.map (normSum m) := by
  have h : normSum m = normalize ∘ raw 0 m := by
    funext w
    simp only [normSum, Function.comp_apply,normalize,raw, zero_mul, zero_add]
    rw [Fin.sum_univ_eq_sum_range (fun j => coin j w)]
  unfold block
  rw [h, ← Measure.map_map measurable_normalize (measurable_raw _ _),
    ← Measure.map_map measurable_normalize (measurable_raw _ _), raw_law S, raw_law S]

end Grid

end KiwiLean.S0009
