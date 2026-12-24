module

public import KiwiLean.P6a.Poset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Nat.Choose.Basic

/-! The leading term of the order polynomial. Count injective assignments
by sorting their values. All remaining assignments are bounded by the
number of noninjective functions into the same range. -/

@[expose] public section
namespace KiwiLean.P6a
open Finset Filter
open scoped Topology Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] [PartialOrder V]

/-- At each fixed set of distinct values, monotone assignments are in
bijection with the rank assignments defining linear extensions. -/
private theorem orders_fiber {k : ℕ} (T : Finset ℕ) (ht : T ⊆ range (k+1))
    (hc : T.card = Fintype.card V) :
    (((orders V k).filter Function.Injective).filter fun f => univ.image f = T).card =
      extensions V := by
  let L := (orders V (Fintype.card V-1)).filter Function.Injective
  let e := T.orderIsoOfFin hc
  have bound (g : V → ℕ) (hg : g ∈ L) (i : V) : g i < Fintype.card V := by
    have hu := (mem_orders.mp (mem_filter.mp hg).1).2 i
    have hp : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
    omega
  let r (g : V → ℕ) (hg : g ∈ L) (i : V) : Fin (Fintype.card V) := ⟨g i,bound g hg i⟩
  let lift (g : V → ℕ) (hg : g ∈ L) (i : V) : ℕ := (e (r g hg i)).val
  symm
  change L.card = _
  apply card_bij lift
  · intro g hg
    obtain ⟨hmo,hinj⟩ := mem_filter.mp hg
    have hmono : Monotone (lift g hg) := by
      intro i j hij
      exact e.monotone (show r g hg i ≤ r g hg j from (mem_orders.mp hmo).1 hij)
    have hi : Function.Injective (lift g hg) := by
      intro i j h
      have he : r g hg i = r g hg j := e.injective (Subtype.ext h)
      exact hinj (congrArg Fin.val he)
    have hv (i : V) : lift g hg i ∈ T := (e _).property
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_orders.mpr ⟨hmono,?_⟩,hi⟩,?_⟩
    · exact fun i => Nat.le_of_lt_succ (mem_range.mp (ht (hv i)))
    · apply eq_of_subset_of_card_le (image_subset_iff.mpr fun i _ => hv i)
      rw [card_image_of_injective _ hi,card_univ,hc]
  · intro g hg g' hg' h
    funext i
    have he : r g hg i = r g' hg' i := e.injective (Subtype.ext (congrFun h i))
    exact congrArg Fin.val he
  · intro f hf
    obtain ⟨hf,hit⟩ := mem_filter.mp hf
    obtain ⟨hmo,hinj⟩ := mem_filter.mp hf
    have hv (i : V) : f i ∈ T := hit ▸ mem_image_of_mem f (mem_univ i)
    let w (i : V) : T := ⟨f i,hv i⟩
    let g (i : V) := (e.symm (w i)).val
    have hg : g ∈ L := by
      apply mem_filter.mpr
      refine ⟨mem_orders.mpr ⟨?_,?_⟩,?_⟩
      · intro i j hij
        exact e.symm.monotone (show w i ≤ w j from (mem_orders.mp hmo).1 hij)
      · exact fun i => Nat.le_sub_one_of_lt (e.symm (w i)).isLt
      · intro i j h
        have hw : w i = w j := e.symm.injective (Fin.ext h)
        exact hinj (congrArg Subtype.val hw)
    refine ⟨g,hg,?_⟩
    funext i
    exact congrArg Subtype.val (e.apply_symm_apply (w i))

/-- The order polynomial restricted to injective functions. -/
theorem injective_orders_card (V : Type) [Fintype V] [DecidableEq V] [PartialOrder V] (k : ℕ) :
    ((orders V k).filter Function.Injective).card =
      extensions V * (k+1).choose (Fintype.card V) := by
  let T := powersetCard (Fintype.card V) (range (k+1))
  let I := (orders V k).filter Function.Injective
  let g (f : V → ℕ) := univ.image f
  have h (f : V → ℕ) (hf : f ∈ I) : g f ∈ T := by
    obtain ⟨ho,hi⟩ := mem_filter.mp hf
    refine mem_powersetCard.mpr ⟨image_subset_iff.mpr fun i _ => ?_,?_⟩
    · exact mem_range.mpr (Nat.lt_succ_of_le ((mem_orders.mp ho).2 i))
    · rw [card_image_of_injective _ hi, card_univ]
  have e := sum_card_fiberwise_eq_card_filter I T g
  rw [filter_true_of_mem h] at e
  rw [← e]
  have hf (S : Finset ℕ) (hs : S ∈ T) : (I.filter fun f => g f = S).card = extensions V :=
    orders_fiber S (mem_powersetCard.mp hs).1 (mem_powersetCard.mp hs).2
  rw [sum_congr rfl hf, sum_const, smul_eq_mul, mul_comm, card_powersetCard, card_range]

private theorem injective_functions_card (V : Type) [Fintype V] [DecidableEq V] (k : ℕ) :
    ((Fintype.piFinset (fun _ : V => range (k+1))).filter Function.Injective).card =
      (k+1).descFactorial (Fintype.card V) := by
  have he : (univ : Finset (V ↪ Fin (k+1))).card = (k+1).descFactorial (Fintype.card V) := by
    rw [card_univ, Fintype.card_embedding_eq, Fintype.card_fin]
  rw [← he]
  symm
  apply card_bij (fun f _ i => (f i).val)
  · intro f _
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => mem_range.mpr (f i).isLt, ?_⟩
    exact fun _ _ h => f.injective (Fin.ext h)
  · intro f _ g _ he
    exact DFunLike.ext _ _ fun i => Fin.ext (congrFun he i)
  · intro f hf
    obtain ⟨hb,hi⟩ := mem_filter.mp hf
    let g : V ↪ Fin (k+1) :=
      ⟨fun i => ⟨f i,mem_range.mp (Fintype.mem_piFinset.mp hb i)⟩,
        fun _ _ h => hi (congrArg Fin.val h)⟩
    exact ⟨g,mem_univ _,rfl⟩

private theorem orders_bounds (V : Type) [Fintype V] [DecidableEq V] [PartialOrder V] (k : ℕ) :
    let n := Fintype.card V
    let m := extensions V * (k+1).choose n
    m ≤ (orders V k).card ∧ (orders V k).card + (k+1).descFactorial n ≤ m + (k+1)^n := by
  let T := Fintype.piFinset (fun _ : V => range (k+1))
  have hs : orders V k ⊆ T := by
    intro f hf
    exact Fintype.mem_piFinset.mpr fun i =>
      mem_range.mpr (Nat.lt_succ_of_le ((mem_orders.mp hf).2 i))
  have hnon := card_le_card (filter_subset_filter (fun f => ¬Function.Injective f) hs)
  have he := card_filter_add_card_filter_not (s := T) Function.Injective
  have he' := card_filter_add_card_filter_not (s := orders V k) Function.Injective
  have hc : T.card = (k+1)^(Fintype.card V) := by simp [T, Fintype.card_piFinset]
  rw [injective_functions_card V k, hc] at he
  rw [injective_orders_card] at he'
  dsimp only
  omega

/-- Each fixed-length falling factorial has leading coefficient one. -/
private theorem desc_limit (n : ℕ) :
    Tendsto (fun k : ℕ => ((k+1).descFactorial n : ℝ) / (k:ℝ)^n) atTop (𝓝 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hu : Tendsto (fun k : ℕ => 1 + (1-(n:ℝ))/(k:ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).add
        ((tendsto_const_nhds (x := (1-(n:ℝ)))).div_atTop tendsto_natCast_atTop_atTop)
    have hprod := hu.mul ih
    rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop n, eventually_gt_atTop 0] with k hk hk'
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one,
      pow_succ]
    have hpos : (0:ℝ) < k := by exact_mod_cast hk'
    field_simp
    ring

private theorem power_limit (n : ℕ) :
    Tendsto (fun k : ℕ => (((k+1:ℕ):ℝ)^n) / (k:ℝ)^n) atTop (𝓝 1) := by
  have ht := (tendsto_const_nhds (x := (1:ℝ))).add
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at ht
  have hp := ht.pow n
  rw [one_pow] at hp
  refine hp.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [Nat.cast_add,Nat.cast_one,← div_pow]
  congr 1
  have hpos : (0:ℝ) < k := by exact_mod_cast hk
  field_simp

/-- The order polynomial divided by the mesh size to the dimension tends to
the number of linear extensions divided by the factorial of the dimension. -/
theorem orders_limit (V : Type) [Fintype V] [DecidableEq V] [PartialOrder V] :
    Tendsto (fun k : ℕ => ((orders V k).card : ℝ) / (k:ℝ)^(Fintype.card V)) atTop
      (𝓝 ((extensions V : ℝ)/(Fintype.card V).factorial)) := by
  let n := Fintype.card V
  have hl : Tendsto (fun k : ℕ =>
      ((extensions V * (k+1).choose n : ℕ) : ℝ) / (k:ℝ)^n)
      atTop (𝓝 ((extensions V:ℝ)/n.factorial)) := by
    have hu := (desc_limit n).const_mul ((extensions V:ℝ)/n.factorial)
    rw [mul_one] at hu
    apply hu.congr'
    exact Eventually.of_forall fun k => by
      dsimp only
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, Nat.cast_mul,
        ← mul_div_assoc, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
  have hu := hl.add ((power_limit n).sub (desc_limit n))
  rw [sub_self,add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu ?_ ?_
  · intro k
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (orders_bounds V k).1) (by positivity)
  intro k
  have he : ((orders V k).card:ℝ) + (k+1).descFactorial n ≤
      ((extensions V * (k+1).choose n : ℕ) : ℝ) + ((k+1:ℕ):ℝ)^n := by
    exact_mod_cast (orders_bounds V k).2
  simp only [← sub_div, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [he]) (by positivity)

end
end KiwiLean.P6a
