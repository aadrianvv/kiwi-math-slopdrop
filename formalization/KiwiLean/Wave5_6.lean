module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Wave 5.6: kernel-checked marked-cluster growth and divergence. The
conditional lemma below isolates the coefficient identity.
The companion module `KiwiLean.Wave5_6Identity` proves the signed
decomposition for the actual avoidance EGF and its reciprocal divergence. -/

namespace KiwiLean.Wave5_6

def pattern (i : ℕ) : ℕ := [2,5,4,1,6,3][i]?.getD 0

def hasPattern (f : ℕ → ℕ) (start : ℕ) : Prop :=
  ∀ i j : Fin 6, f (start+i.val) < f (start+j.val) ↔ pattern i.val < pattern j.val

def overlapOK (d : ℕ) : Prop :=
  ∀ i j : Fin (6-d), pattern (d+i.val) < pattern (d+j.val) ↔ pattern i.val < pattern j.val

instance (d : ℕ) : Decidable (overlapOK d) := by unfold overlapOK; infer_instance

theorem overlap_table (d : Fin 6) (hd : 0 < d.val) :
    overlapOK d.val ↔ d.val = 3 ∨ d.val = 5 := by
  fin_cases d
  · exact (Nat.lt_irrefl 0 hd).elim
  all_goals decide +kernel

theorem overlap_matches (f : ℕ → ℕ) (s d : ℕ) (hd : d < 6)
    (h1 : hasPattern f s) (h2 : hasPattern f (s+d)) : overlapOK d := by
  intro i j
  have hi : d + i.val < 6 := by omega
  have hj : d + j.val < 6 := by omega
  have hh := h1 ⟨d+i.val,hi⟩ ⟨d+j.val,hj⟩
  have hh' := h2 ⟨i.val,by omega⟩ ⟨j.val,by omega⟩
  change f (s+(d+i.val)) < f (s+(d+j.val)) ↔ _ at hh
  simp only [Nat.add_assoc] at hh'
  exact hh.symm.trans hh'

theorem permitted_shift (f : ℕ → ℕ) (s d : ℕ) (hd : d < 6) (hd0 : 0 < d)
    (h1 : hasPattern f s) (h2 : hasPattern f (s+d)) : d = 3 ∨ d = 5 :=
  (overlap_table ⟨d,hd⟩ hd0).mp (overlap_matches f s d hd h1 h2)

def repeating (n : ℕ) : ℕ := [3,6,5,2,7,4,1,8][n%8]?.getD 0

instance (s : ℕ) : Decidable (hasPattern repeating s) := by
  unfold hasPattern; infer_instance

theorem repeat_add (j s : ℕ) : repeating (8*j+s) = repeating s := by
  unfold repeating
  simp [Nat.add_mod]

theorem periodic_cluster_hits (j : ℕ) :
    hasPattern repeating (8*j) ∧ hasPattern repeating (8*j+3) := by
  have h0 : hasPattern repeating 0 := by decide +kernel
  have h3 : hasPattern repeating 3 := by decide +kernel
  constructor
  · intro i k
    simpa [repeat_add] using h0 i k
  · intro i k
    simpa only [Nat.add_assoc, repeat_add] using h3 i k

#print axioms periodic_cluster_hits

abbrev Word (n k : ℕ) := Fin n → Fin k
abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

def respects {n k : ℕ} (color : Word n k) (p : Perm n) : Prop :=
  ∀ i j, color i < color j → p i < p j

@[instance_reducible] def colorAction (n k : ℕ) : MulAction (Perm n) (Word n k) where
  smul p c := fun j => c (p.symm j)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

noncomputable def respectingCount {n k : ℕ} (color : Word n k) : ℕ := by
  classical
  exact Fintype.card {p : Perm n // respects color p}

theorem count_respecting_of_exists {n k : ℕ} (color : Word n k)
    (p : Perm n) (hp : respects color p) :
    n.factorial ≤ k^n * respectingCount color := by
  classical
  let _ := colorAction n k
  let O := MulAction.orbit (Perm n) color
  let S := MulAction.stabilizer (Perm n) color
  let instO : Fintype O := Fintype.ofFinite _
  let instS : Fintype S := Fintype.ofFinite _
  have horb : Fintype.card O ≤ k^n := by
    simpa [Word,Fintype.card_fun] using
      (Fintype.card_le_of_injective (fun x : O => x.val) Subtype.val_injective)
  let f (g : S) : {p : Perm n // respects color p} :=
    ⟨p * g.val⁻¹, by
      intro i j hij
      have hh := MulAction.mem_stabilizer_iff.mp g.property
      have hi : color (g.val.symm i) = color i := congrFun hh i
      have hj : color (g.val.symm j) = color j := congrFun hh j
      apply hp
      change color (g.val.symm i) < color (g.val.symm j)
      rw [hi,hj]
      exact hij⟩
  have hins : Function.Injective f := by
    intro a b eq
    apply Subtype.ext
    have hh := congrArg Subtype.val eq
    change p * a.val⁻¹ = p * b.val⁻¹ at hh
    exact inv_injective (mul_left_cancel hh)
  have hc : Fintype.card S ≤ respectingCount color :=
    Fintype.card_le_of_injective f hins
  have he : Fintype.card O * Fintype.card S = n.factorial := by
    simpa only [Fintype.card_perm,Fintype.card_fin] using
      (@MulAction.card_orbit_mul_card_stabilizer_eq_card_group (Perm n) (Word n k)
        _ (colorAction n k) color _ instO instS)
  exact he.symm.le.trans (Nat.mul_le_mul horb hc)

#print axioms count_respecting_of_exists

structure Tagged (n : ℕ) where
  read : Fin n

def taggedEquiv (n : ℕ) : Tagged n ≃ Fin n where
  toFun := Tagged.read
  invFun := Tagged.mk
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

theorem exists_color_sorted {n k : ℕ} (color : Word n k) : ∃ p : Perm n, respects color p := by
  let f (i : Tagged n) : Lex (Fin k × Fin n) := toLex (color i.read,i.read)
  have hf : Function.Injective f := by
    intro i j h
    apply (taggedEquiv n).injective
    exact congrArg Prod.snd (toLex.injective h)
  let _ := LinearOrder.lift' f hf
  let _ := Fintype.ofEquiv (Fin n) (taggedEquiv n).symm
  have hc : Fintype.card (Tagged n) = n := by
    rw [Fintype.card_congr (taggedEquiv n),Fintype.card_fin]
  let e := Fintype.orderIsoFinOfCardEq (Tagged n) hc
  refine ⟨(taggedEquiv n).symm.trans e.symm.toEquiv,?_⟩
  intro i j h
  have hh : Tagged.mk i < Tagged.mk j := Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)
  exact e.symm.strictMono hh

theorem count_respecting {n k : ℕ} (color : Word n k) :
    n.factorial ≤ k^n * respectingCount color := by
  obtain ⟨p,hp⟩ := exists_color_sorted color
  exact count_respecting_of_exists color p hp

#print axioms count_respecting

def colorSeq (i : ℕ) : Fin 8 :=
  (![2,5,4,1,6,3,0,7] : Fin 8 → Fin 8) ⟨i%8,Nat.mod_lt _ (by decide)⟩

theorem repeating_color (i : ℕ) : repeating i = (colorSeq i).val+1 := by
  let j : Fin 8 := ⟨i%8,Nat.mod_lt _ (by decide)⟩
  have hh (j : Fin 8) :
      [3,6,5,2,7,4,1,8][j.val]?.getD 0 = ((![2,5,4,1,6,3,0,7] : Fin 8 → Fin 8) j).val+1 := by
    fin_cases j <;> decide +kernel
  exact hh j

theorem pattern_inj : ∀ i j : Fin 6, pattern i.val = pattern j.val → i = j := by decide +kernel

def permSeq {n : ℕ} (p : Perm n) (i : ℕ) : ℕ :=
  if hi : i < n then (p ⟨i,hi⟩).val else 0

theorem inherits_match {n : ℕ} (p : Perm n) (hp : respects (fun i => colorSeq i.val) p)
    {s : ℕ} (hs : s+6 ≤ n) (hpat : hasPattern repeating s) :
    hasPattern (permSeq p) s := by
  intro i j
  have hbi : s+i.val < n := by omega
  have hbj : s+j.val < n := by omega
  have bound (i j : Fin 6) (h : pattern i.val < pattern j.val) :
      permSeq p (s+i.val) < permSeq p (s+j.val) := by
    have hc : colorSeq (s+i.val) < colorSeq (s+j.val) := by
      have hh := (hpat i j).mpr h
      rw [repeating_color,repeating_color] at hh
      exact Nat.lt_of_succ_lt_succ hh
    have hi : s+i.val < n := by omega
    have hj : s+j.val < n := by omega
    simpa [permSeq,hi,hj] using hp ⟨_,hi⟩ ⟨_,hj⟩ hc
  constructor
  · intro h
    rcases lt_trichotomy (pattern i.val) (pattern j.val) with hh | hh | hh
    · exact hh
    · have hEq := pattern_inj i j hh
      subst j
      exact False.elim (lt_irrefl _ h)
    · exact False.elim (lt_asymm h (bound j i hh))
  · exact bound i j

def validPeriodic {l : ℕ} (p : Perm (8*l+1)) : Prop :=
  ∀ j < l, hasPattern (permSeq p) (8*j) ∧ hasPattern (permSeq p) (8*j+3)

theorem respects_validPeriodic {l : ℕ} (p : Perm (8*l+1))
    (h : respects (fun i => colorSeq i.val) p) : validPeriodic p := by
  intro j hj
  have hh := periodic_cluster_hits j
  exact ⟨inherits_match p h (by omega) hh.1,inherits_match p h (by omega) hh.2⟩

noncomputable def periodicCount (l : ℕ) : ℕ := by
  classical
  exact Fintype.card {p : Perm (8*l+1) // validPeriodic p}

theorem marked_cluster_lower (l : ℕ) :
    (8*l+1).factorial ≤ 8^(8*l+1) * periodicCount l := by
  classical
  have he := count_respecting (fun i : Fin (8*l+1) => colorSeq i.val)
  refine he.trans (Nat.mul_le_mul_left _ ?_)
  exact Fintype.card_le_of_injective
    (fun p : {p : Perm (8*l+1) // respects (fun i => colorSeq i.val) p} =>
      (⟨p.val,respects_validPeriodic p.val p.property⟩ : {p : Perm (8*l+1) // validPeriodic p}))
    (fun _ _ h => Subtype.ext (congrArg (fun q : {p : Perm (8*l+1) // validPeriodic p} => q.val) h))

#print axioms marked_cluster_lower

theorem all_shifts_odd {s : List ℕ} (h : ∀ d ∈ s, d = 3 ∨ d = 5) :
    s.sum % 2 = s.length % 2 := by
  induction s with
  | nil => rfl
  | cons d t ih =>
    have hd := h d (by simp)
    have ht := ih (fun g hg => h g (by simp [hg]))
    simp only [List.sum_cons,List.length_cons]
    rw [Nat.add_mod d t.sum 2,Nat.add_mod t.length 1 2,ht]
    rcases hd with rfl | rfl <;> omega

/-- An exponential coefficient lower bound on 8l+1 prevents entire convergence.
    This analytic implication has no assumed singularity location. -/
theorem not_summable_at_nine (a : ℕ → ℝ)
    (h : ∀ l > 0, (1/8:ℝ)^(8*l+1) ≤ |a (8*l+1)|) :
    ¬ Summable (fun n => a n * (9:ℝ)^n) := by
  intro hs
  have ht := hs.tendsto_atTop_zero.abs
  have he : ∀ᶠ n in Filter.atTop, |a n*(9:ℝ)^n| < 1 := by
    exact (tendsto_order.mp ht).2 1 (by norm_num)
  rw [Filter.eventually_atTop] at he
  obtain ⟨N,hN⟩ := he
  let l := N+1
  let n := 8*l+1
  have hbig := hN n (by dsimp [n,l]; omega)
  have hlo : (1:ℝ) ≤ |a n*(9:ℝ)^n| := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ (9:ℝ)^n by positivity)]
    calc
      _ ≤ ((9:ℝ)/8)^n := one_le_pow₀ (by norm_num)
      _ = ((1/8:ℝ)^n)*(9:ℝ)^n := by rw [← mul_pow]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right (h l (by dsimp [l]; omega)) (by positivity)
  linarith

#print axioms not_summable_at_nine

abbrev MarkPlan (n : ℕ) := Σ k : Fin (n+1), Fin k.val → Fin 2

def gap (r : Fin 2) : ℕ := if r = 0 then 3 else 5

def span {n : ℕ} (a : MarkPlan n) (j : ℕ) : ℕ :=
  ∑ i : Fin a.1.val, if i.val < j then gap (a.2 i) else 0

def marked {n : ℕ} (p : Perm n) (a : MarkPlan n) : Prop :=
  6 + span a a.1.val = n ∧ ∀ j ≤ a.1.val, hasPattern (permSeq p) (span a j)

def periodicMarks (l : ℕ) : MarkPlan (8*l+1) :=
  ⟨⟨2*l-1, by omega⟩,fun i => if i.val % 2 = 0 then 0 else 1⟩

private def altGap (j : ℕ) : ℕ := if j%2 = 0 then 3 else 5

private theorem sum_altGap (j : ℕ) :
    (∑ i ∈ Finset.range j, altGap i) = 8*(j/2) + 3*(j%2) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Finset.sum_range_succ,ih]
    dsimp [altGap]
    split <;> omega

private theorem periodic_span (l j : ℕ) (hj : j ≤ 2*l-1) :
    span (periodicMarks l) j = 8*(j/2)+3*(j%2) := by
  unfold span periodicMarks
  let f (i : ℕ) := if i < j then altGap i else 0
  have hh (i : Fin (2*l-1)) :
      (if i.val < j then gap (if i.val%2=0 then 0 else 1) else 0) = f i.val := by
    unfold f altGap gap
    by_cases h : i.val%2=0 <;> simp [h]
  simp_rw [hh]
  rw [Fin.sum_univ_eq_sum_range f]
  have hsub : Finset.range j ⊆ Finset.range (2*l-1) := Finset.range_subset_range.mpr hj
  rw [← Finset.sum_subset hsub]
  · change (∑ i ∈ Finset.range j, f i) = _
    calc
      _ = ∑ i ∈ Finset.range j, altGap i := by
        exact Finset.sum_congr rfl fun i hi => ite_eq_left (Finset.mem_range.mp hi)
      _ = _ := sum_altGap j
  · intro i _ hi
    have hh : ¬ i<j := fun h => hi (Finset.mem_range.mpr h)
    simp [f,hh]

theorem periodic_is_marked {l : ℕ} (hl : 0 < l) {p : Perm (8*l+1)} (hp : validPeriodic p) :
    marked p (periodicMarks l) := by
  constructor
  · change 6 + span (periodicMarks l) (2*l-1) = _
    rw [periodic_span l _ le_rfl]
    omega
  · intro j hj
    change j ≤ 2*l-1 at hj
    rw [periodic_span l _ hj]
    have hb := hp (j/2) (by omega)
    have hmod : j%2=0 ∨ j%2=1 := by omega
    rcases hmod with h | h <;> simp [h,hb.1,hb.2]

noncomputable def clusterCount (n : ℕ) : ℕ := by
  classical
  exact Fintype.card {u : Perm n × MarkPlan n // marked u.1 u.2}

theorem cluster_count_lower {l : ℕ} (hl : 0 < l) :
    (8*l+1).factorial ≤ 8^(8*l+1)*clusterCount (8*l+1) := by
  classical
  refine (marked_cluster_lower l).trans (Nat.mul_le_mul_left _ ?_)
  exact Fintype.card_le_of_injective
    (fun p : {p : Perm (8*l+1) // validPeriodic p} =>
      (⟨(p.val,periodicMarks l),periodic_is_marked hl p.property⟩ :
        {u : Perm (8*l+1) × MarkPlan (8*l+1) // marked u.1 u.2}))
    (fun _ _ h => Subtype.ext (congrArg (fun q : {u : Perm (8*l+1) × MarkPlan (8*l+1) // marked u.1 u.2} =>
      q.val.1) h))

#print axioms cluster_count_lower

theorem finite_sum_odd {α : Type*} (s : Finset α) (f : α → ℕ)
    (hf : ∀ i ∈ s, f i % 2 = 1) :
    (∑ i ∈ s, f i) % 2 = s.card % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi]
    have hi' := hf i (Finset.mem_insert_self _ _)
    have hs := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    rw [Nat.add_mod (f i),Nat.add_mod s.card 1,hi',hs]
    omega

theorem marked_parity {n : ℕ} {p : Perm n} {a : MarkPlan n} (h : marked p a) :
    a.1.val % 2 = n%2 := by
  have hh (i : Fin a.1.val) : gap (a.2 i) % 2 = 1 := by unfold gap; split <;> decide
  have hspan : span a a.1.val % 2 = a.1.val%2 := by
    unfold span
    simp only [Fin.isLt,ite_true]
    simpa only [Finset.card_univ,Fintype.card_fin] using
      (finite_sum_odd Finset.univ (fun i : Fin a.1.val => gap (a.2 i)) (fun i _ => hh i))
  have hz := h.1
  omega

noncomputable def signedCluster (n : ℕ) : ℤ := by
  classical
  exact ∑ u : {u : Perm n × MarkPlan n // marked u.1 u.2},
    if u.val.2.1.val%2 = 0 then -1 else 1

theorem signedCluster_exact (n : ℕ) :
    signedCluster n = (clusterCount n : ℤ)*(if n%2=0 then -1 else 1) := by
  classical
  unfold signedCluster clusterCount
  have hh (u : {u : Perm n × MarkPlan n // marked u.1 u.2}) :
      u.val.2.1.val%2 = n%2 := marked_parity u.property
  simp only [hh,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

noncomputable def normalizedCluster (n : ℕ) : ℝ := (signedCluster n : ℝ)/(n.factorial:ℝ)

theorem normalizedCluster_abs (n : ℕ) : |normalizedCluster n| =
    (clusterCount n : ℝ)/(n.factorial : ℝ) := by
  have hp : (0:ℝ) ≤ (n.factorial:ℝ) := by positivity
  rw [normalizedCluster,signedCluster_exact,Int.cast_mul,abs_div,abs_mul,abs_of_nonneg hp]
  by_cases hn : n%2=0 <;> simp [hn]

theorem normalizedCluster_lower (l : ℕ) (hl : 0 < l) :
    (1/8:ℝ)^(8*l+1) ≤ |normalizedCluster (8*l+1)| := by
  let n := 8*l+1
  rw [normalizedCluster_abs]
  have hp : (0:ℝ) < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  have h8 : (0:ℝ) < (8:ℝ)^n := by positivity
  change (1/8:ℝ)^n ≤ (clusterCount n : ℝ)/(n.factorial:ℝ)
  rw [div_pow, one_pow, div_le_div_iff₀ h8 hp,one_mul]
  have hh := cluster_count_lower hl
  have he : (n.factorial:ℝ) ≤ (8:ℝ)^n * (clusterCount n : ℝ) := by exact_mod_cast hh
  simpa [mul_comm] using he

theorem cluster_series_not_summable :
    ¬ Summable fun n => normalizedCluster n * (9:ℝ)^n :=
  not_summable_at_nine _ normalizedCluster_lower

#print axioms cluster_series_not_summable

/-- Conditional only on the classical Goulden–Jackson coefficient identity.
    Coefficients in degrees zero and one are irrelevant for this obstruction. -/
theorem reciprocal_not_summable_of_cluster_identity (a : ℕ → ℝ)
    (h : ∀ n ≥ 2, a n = -normalizedCluster n) :
    ¬ Summable fun n => a n * (9:ℝ)^n := by
  apply not_summable_at_nine a
  intro l hl
  rw [h _ (by omega),abs_neg]
  exact normalizedCluster_lower l hl

#print axioms reciprocal_not_summable_of_cluster_identity
end KiwiLean.Wave5_6
