import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-! # An adaptive collar for finitely many conditional crossing reads

Across k nested shrink/enlargement steps the total variation of each
monotone event is at most the conditioning mass. Consequently one
collar works for every read in a finite panel simultaneously, including
an arbitrary Boolean function of their answers. This applies when the
conditioning event is rare and depends on the very same configuration. -/
noncomputable section
namespace KiwiLean.R404.RingTransfer
open Set MeasureTheory Finset
open scoped BigOperators Classical
variable {Ω ι : Type*}

def different (E F : Set Ω) : Set Ω := {w | ¬ (w ∈ E ↔ w ∈ F)}

private def orient (E : ℕ → Set Ω) : ℕ → Set Ω :=
  if Monotone E then E else fun i => (E i)ᶜ

private theorem orient_mono (E : ℕ → Set Ω) (o : Monotone E ∨ Antitone E) :
    Monotone (orient E) := by
  by_cases h : Monotone E
  · simpa only [orient,ite_eq_left h] using h
  simp only [orient,ite_eq_right h]
  exact fun _ _ le => compl_subset_compl.mpr (o.resolve_left h le)

private theorem orient_meas [MeasurableSpace Ω] (E : ℕ → Set Ω) (m : ∀ i, MeasurableSet (E i)) (i : ℕ) :
    MeasurableSet (orient E i) := by
  unfold orient;split
  · exact m _
  exact (m _).compl

private theorem orient_gap (E : ℕ → Set Ω) (o : Monotone E ∨ Antitone E) (i : ℕ) :
    different (E i) (E (i+1)) = orient E (i+1) \ orient E i := by
  by_cases h : Monotone E
  · have sub := h (Nat.le_succ i)
    simp only [orient,ite_eq_left h]
    ext x;change (¬(_ ↔ _)) ↔ _ ∧ _
    constructor
    · intro n
      by_cases yes : x ∈ E (i+1)
      · exact ⟨yes,fun hx => n ⟨fun _ => yes,fun _ => hx⟩⟩
      exact False.elim (n ⟨fun hx => sub hx,fun hx => False.elim (yes hx)⟩)
    rintro ⟨yes,no⟩ iff;exact no (iff.mpr yes)
  have sub := o.resolve_left h (Nat.le_succ i)
  simp only [orient,ite_eq_right h]
  ext x;change (¬(_ ↔ _)) ↔ (x ∉ E (i+1)) ∧ ¬ (x ∉ E i)
  constructor
  · intro n
    exact ⟨fun yes => n ⟨fun _ => yes,fun _ => sub yes⟩,
      fun no => n ⟨fun hx => False.elim (no hx),fun hx => sub hx⟩⟩
  rintro ⟨no,yes⟩ iff;exact yes (fun hx => no (iff.mp hx))

theorem simultaneous_collar [MeasurableSpace Ω] [Fintype ι] (μ : Measure Ω) [IsFiniteMeasure μ]
    (G : Set Ω) (E : ι → ℕ → Set Ω) (m : ∀ j i, MeasurableSet (E j i))
    (o : ∀ j, Monotone (E j) ∨ Antitone (E j)) (k : ℕ) (kp : 0 < k) :
    ∃ i < k, μ.real (G ∩ ⋃ j, different (E j i) (E j (i+1))) ≤
      (Fintype.card ι : ℝ) * μ.real G / k := by
  let f (i : ℕ) := ∑ j : ι, μ.real (G ∩ orient (E j) i)
  have localBound (i : ℕ) :
      μ.real (G ∩ ⋃ j, different (E j i) (E j (i+1))) ≤ f (i+1)-f i := by
    rw [inter_iUnion]
    refine (measureReal_iUnion_fintype_le _).trans_eq ?_
    dsimp only [f]
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [orient_gap (E j) (o j)]
    let U := orient (E j) i
    let V := orient (E j) (i+1)
    have sub : U ⊆ V := orient_mono _ (o j) (Nat.le_succ i)
    have e1 : G ∩ V ∩ U = G ∩ U := by rw [inter_assoc,inter_eq_right.mpr sub]
    have e2 : (G ∩ V) \ U = G ∩ (V \ U) := by ext x;exact and_assoc
    have q := measureReal_inter_add_sdiff (μ:=μ) (s:=G ∩ V) (orient_meas _ (m j) i)
    rw [e1,e2] at q
    linarith only [q]
  have tot : f k-f 0 ≤ (Fintype.card ι : ℝ)*μ.real G := by
    have cap : f k ≤ ∑ _j : ι, μ.real G := sum_le_sum fun _ _ => measureReal_mono inter_subset_left
    have low : 0 ≤ f 0 := sum_nonneg fun _ _ => measureReal_nonneg
    simp only [sum_const,card_univ,nsmul_eq_mul] at cap
    linarith
  by_contra! h
  have big := Finset.sum_lt_sum_of_nonempty (show (Finset.range k).Nonempty from ⟨0, Finset.mem_range.mpr kp⟩)
    (fun i hi => (h i (mem_range.mp hi)).trans_le (localBound i))
  have kk : (0:ℝ) < k := by exact_mod_cast kp
  have tel (m : ℕ) : ∑ i ∈ Finset.range m, (f (i+1)-f i) = f m-f 0 := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ,ih];ring
  simp only [sum_const,card_range,nsmul_eq_mul] at big
  rw [tel] at big
  rw [mul_div_cancel₀ _ kk.ne'] at big
  exact big.not_ge tot

#print axioms simultaneous_collar
end KiwiLean.R404.RingTransfer
