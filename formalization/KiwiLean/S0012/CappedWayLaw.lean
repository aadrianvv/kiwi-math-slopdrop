import KiwiLean.S0012.MarkerCount
import KiwiLean.S0012.Visibility
import KiwiLean.S0012.MarkerSurvival
import Mathlib.MeasureTheory.Measure.Real

/-! Exact-depth capped marker probability, directly on the iid Ulam table.
Its scalar recursion uses the real probability of the complement of an
actual product cylinder, and applies the quantitative survival bound. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical BigOperators
noncomputable section

def wayAt (B D n : ℕ) : Set Tree := {T | ∃ w : Address,w.length=n ∧ way B D T w}

theorem measurableSet_wayAt (B D n : ℕ) : MeasurableSet (wayAt B D n) := by
  simp only [wayAt,ofPred_exists]
  apply MeasurableSet.iUnion; intro w
  by_cases h : w.length=n
  · have he : {T : Tree | w.length=n ∧ way B D T w}={T : Tree | way B D T w} := by ext T;simp only [h,true_and]
    rw [he];exact measurableSet_way B D w
  · have he : {T : Tree | w.length=n ∧ way B D T w}=∅ := by ext T;simp [h]
    rw [he];exact MeasurableSet.empty

theorem wayAt_zero (B D : ℕ) : wayAt B D 0={T : Tree | T []=D} := by
  ext T; constructor
  · rintro ⟨w,hw,h⟩
    obtain rfl := List.length_eq_zero_iff.mp hw
    exact h
  · intro h; exact ⟨[],rfl,h⟩

def someChild (E : Set Tree) (k : ℕ) : Set (ℕ→Tree) :=
  (Set.pi (Finset.range k : Set ℕ) (fun _ => Eᶜ))ᶜ

theorem mem_someChild (E : Set Tree) (k : ℕ) (X : ℕ→Tree) :
    X∈someChild E k ↔ ∃ i<k, X i∈E := by simp [someChild,Set.mem_pi]

theorem measurableSet_someChild {E : Set Tree} (hE : MeasurableSet E) (k : ℕ) :
    MeasurableSet (someChild E k) :=
  (MeasurableSet.pi (Finset.countable_toSet _) (fun _ _ => hE.compl)).compl

theorem someChild_measure (ν : Measure ℕ) [IsProbabilityMeasure ν] {E : Set Tree}
    (hE : MeasurableSet E) (k : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => gw ν)).real (someChild E k) =
        1-(1-(gw ν).real E)^k := by
  have hp := MeasurableSet.pi (Finset.countable_toSet (Finset.range k)) (fun _ _ => hE.compl)
  rw [someChild,probReal_compl_eq_one_sub hp]
  congr 1
  change (Measure.infinitePi (fun _ : ℕ => gw ν) (Set.pi (Finset.range k : Set ℕ) (fun _ => Eᶜ))).toReal=_
  rw [Measure.infinitePi_pi _ (fun _ _ => hE.compl)]
  simp only [Finset.prod_const, Finset.card_range,ENNReal.toReal_pow]
  congr 1
  exact probReal_compl_eq_one_sub hE

def cappedMeanReal (ν : Measure ℕ) (B : ℕ) : ℝ :=
  ∑ k∈Finset.range (B+1),ν.real {k}*(k:ℝ)

theorem cappedMeanReal_eq (ν : Measure ℕ) [IsProbabilityMeasure ν] (B : ℕ) :
    (cappedMean ν B).toReal=cappedMeanReal ν B := by
  unfold cappedMean cappedMeanReal
  rw [tsum_eq_sum (s:=Finset.range (B+1))]
  · rw [ENNReal.toReal_sum]
    · apply Finset.sum_congr rfl; intro k hk
      have h : k≤B := by simpa using Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp [h,Measure.real,ENNReal.toReal_mul]
    · intro k hk
      apply ENNReal.mul_ne_top (measure_ne_top ν _)
      split <;> finiteness
  · intro k hk; have h : ¬k≤B := fun H => hk (Finset.mem_range.mpr (Nat.lt_succ_of_le H)); simp [h]

theorem wayAt_step (ν : Measure ℕ) [IsProbabilityMeasure ν] (B D n : ℕ) :
    (gw ν).real (wayAt B D (n+1)) =
      ∑ k∈Finset.range (B+1),ν.real {k}*(1-(1-(gw ν).real (wayAt B D n))^k) := by
  let E := wayAt B D n
  let A (k : ℕ) : Set Tree := {T | T []=k} ∩ forest [] ⁻¹' someChild E k
  have hmE := measurableSet_wayAt B D n
  have hmA k : MeasurableSet (A k) := (measurableSet_eq_fun (measurable_pi_apply []) measurable_const).inter
    ((measurable_forest []) (measurableSet_someChild hmE k))
  have hd : Set.PairwiseDisjoint (Finset.range (B+1) : Set ℕ) A := by
    intro x _ y _ hxy; apply Set.disjoint_left.mpr
    intro T hx hy; exact hxy (hx.1.symm.trans hy.1)
  have he : wayAt B D (n+1)=⋃ k∈Finset.range (B+1),A k := by
    ext T; constructor
    · rintro ⟨w,hw,h⟩
      cases w with
      | nil => simp at hw
      | cons i w =>
        apply Set.mem_iUnion₂.mpr
        exact ⟨T [],Finset.mem_range.mpr (Nat.lt_succ_of_le h.2.1),rfl,(mem_someChild _ _ _).mpr ⟨i,h.1,w,by simpa using hw,by simpa [forest] using h.2.2⟩⟩
    · intro h
      obtain ⟨k,hk,hA⟩ := Set.mem_iUnion₂.mp h
      obtain ⟨he,hX⟩ := hA
      obtain ⟨i,hi,w,hw,hW⟩ := (mem_someChild _ _ _).mp hX
      exact ⟨i::w,by simp [hw],by change i<T [] ∧ T []≤B ∧ way B D (below T [i]) w; rw [he]; exact ⟨hi,Nat.lt_succ_iff.mp (Finset.mem_range.mp hk),by simpa [forest] using hW⟩⟩
  rw [he,measureReal_biUnion_finset hd (fun k _ => hmA k)]
  apply Finset.sum_congr rfl; intro k _
  have hx : gw ν {T : Tree | T []=k}=ν {k} :=
    (root_preserving ν).measure_preimage (s:={k}) (measurableSet_singleton _).nullMeasurableSet
  have hs : MeasurableSet[coords (strictDesc [])ᶜ] {T : Tree | T []=k} :=
    root_coord_outside [] (measurableSet_singleton _)
  have hp := fresh_forest ν [] hs (measurableSet_someChild hmE k)
  change (gw ν (A k)).toReal=_
  rw [show gw ν (A k)=_ from hp,hx,ENNReal.toReal_mul]
  congr 1
  exact someChild_measure ν hmE k

theorem actual_capped_survival (ν : Measure ℕ) [IsProbabilityMeasure ν] (B D L : ℕ) :
    let a := cappedMeanReal ν B
    let p := ν.real {D}
    p*a^L*(1-B*p*∑ i∈Finset.range L,a^i)≤(gw ν).real (wayAt B D L) ∧
    (gw ν).real (wayAt B D L)≤p*a^L := by
  let a := cappedMeanReal ν B; let p := ν.real {D}; let z := fun n => (gw ν).real (wayAt B D n)
  have ha : 0≤a := Finset.sum_nonneg fun k _ => mul_nonneg measureReal_nonneg (Nat.cast_nonneg k)
  have hz : z 0=p := by
    dsimp [z,p]; rw [wayAt_zero]
    exact congrArg ENNReal.toReal ((root_preserving ν).measure_preimage (s:={D}) (measurableSet_singleton _).nullMeasurableSet)
  refine marker_survival_lower (B:=(B:ℝ)) measureReal_nonneg ha (Nat.cast_nonneg _) z hz (fun _ => measureReal_nonneg) ?_ ?_ L
  · intro n
    change (gw ν).real (wayAt B D (n+1))≤_
    rw [wayAt_step]
    change _≤(∑ k∈Finset.range (B+1),ν.real {k}*(k:ℝ))*z n
    rw [Finset.sum_mul]; apply Finset.sum_le_sum; intro k _
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (bernoulli_union_bounds measureReal_nonneg measureReal_le_one k).2 measureReal_nonneg
  · intro n
    change _≤(gw ν).real (wayAt B D (n+1))
    rw [wayAt_step]
    change (∑ k∈Finset.range (B+1),ν.real {k}*(k:ℝ))*z n*(1-(B:ℝ)*z n)≤_
    rw [Finset.sum_mul,Finset.sum_mul];apply Finset.sum_le_sum;intro k hk
    simp only [mul_assoc]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (bernoulli_capped_lower (r:=z n) (B:=(B:ℝ)) (k:=k) measureReal_nonneg measureReal_le_one
      (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) measureReal_nonneg

#print axioms actual_capped_survival
end
end KiwiLean.S0012
