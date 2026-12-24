module

public import KiwiLean.P5a.Allocation

/-!
# Freshness of the allocated trees

A successful choice of the block of ranks b+1 through b+c only reads values
outside that block. The statement of independence concerns the entire tuple of
trees, even when queries use only a generation count extracted from each tree.
-/

@[expose] public section

namespace KiwiLean.P5a.Query.Window

open Finset MeasureTheory ProbabilityTheory

variable {k m h i b c : ℕ} {δ u : ℝ} (w : Window k m h δ)

/-- The c ranks immediately following the b reserved ranks in row i. -/
def allocated (i b c : ℕ) : Fin c ↪ Grid where
  toFun j := (i,b+j.val+1)
  inj' := fun _ _ he => Fin.ext (Nat.add_left_cancel (Nat.succ.inj (congrArg Prod.snd he)))

/-- The successful split allocates exactly these ranks in row i. -/
def allocationEvent (u : ℝ) (i b c : ℕ) : Set (Grid → ℕ) :=
  {x | w.good u x ∧ w.reserve u x i = b ∧ w.child u x i = c}

theorem measurable_allocationEvent (u : ℝ) (i b c : ℕ) :
    MeasurableSet (w.allocationEvent u i b c) :=
  (w.measurable_good u).inter
    ((measurableSet_eq_fun (w.measurable_reserve u i) measurable_const).inter
      (measurableSet_eq_fun (w.measurable_child u i) measurable_const))

/-- Changing every allocated tree in this block leaves all query answers and
all active counts unchanged. -/
theorem allocated_invariance (hu : u ≤ m / (100 * (k : ℝ))) (hi : i < k)
    {x y : Grid → ℕ} (hx : x ∈ w.allocationEvent u i b c)
    (he : ∀ p, p ∉ Set.range (allocated i b c) → x p = y p) :
    w.curve x = w.curve y ∧ ∀ j, w.count u x j = w.count u y j := by
  obtain ⟨hg, hr, hc⟩ := hx
  rw [child, ite_eq_left hg] at hc
  have hcnt : w.count u x i = b + c := by
    have hbr := w.reserve_le hg (w.tolerance_le hu) hi
    omega
  have hrun : w.schedule.plan.run (scanLength h) y =
      w.schedule.plan.run (scanLength h) x := by
    apply w.schedule.plan.run_congr
    intro j hj p hp
    apply he
    rintro ⟨l,rfl⟩
    have h₁ : w.reserve u x i < b+l.val+1 := by omega
    have h₂ : b+l.val+1 ≤ w.count u x i := by omega
    exact w.allocated_unqueried (p := allocated i b c l) hg hu h₁ h₂ ⟨j,hj,hp⟩
  have hcurve : w.curve x = w.curve y := by simp only [curve, chosen, hrun]
  refine ⟨hcurve, ?_⟩
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [count_step, count_step, ← ih, ← hcurve]
    unfold reservedGeneration
    refine sum_congr rfl fun l hl => he (j,l.val+1) ?_
    have hle : l.val < w.reserve u x j := (mem_filter.mp hl).2
    rintro ⟨t,ht⟩
    change (i,b+t.val+1) = (j,l.val+1) at ht
    obtain ⟨rfl, heq⟩ := Prod.mk.inj ht
    omega

theorem allocated_stable (hu : u ≤ m / (100 * (k : ℝ))) (hi : i < k)
    {x y : Grid → ℕ} (hx : x ∈ w.allocationEvent u i b c)
    (he : ∀ p, p ∉ Set.range (allocated i b c) → x p = y p) :
    y ∈ w.allocationEvent u i b c := by
  obtain ⟨hcurve,hcnt⟩ := w.allocated_invariance hu hi hx he
  obtain ⟨hg,hr,hc⟩ := hx
  have hg' : w.good u y := by
    intro j hj
    rw [← hcnt, ← hcurve]
    exact hg j hj
  have hr' : w.reserve u y i = b := by
    unfold reserve
    rw [← hcnt, ← hcurve]
    exact hr
  refine ⟨hg',hr',?_⟩
  rw [child, ite_eq_left hg, hr] at hc
  rw [child, ite_eq_left hg', hr', ← hcnt, hc]

variable {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Grid → Ω → α} {f : α → ℕ}

omit [MeasurableSpace α] in
theorem allocation_unread (hu : u ≤ m / (100 * (k : ℝ))) (hi : i < k) (b c : ℕ)
    (f : α → ℕ) :
    Unread ({x : Grid → α | f ∘ x ∈ w.allocationEvent u i b c}.indicator (fun _ => (1 : ℕ)))
      (fun _ => allocated i b c) := by
  intro x y he
  have iff : f ∘ x ∈ w.allocationEvent u i b c ↔ f ∘ y ∈ w.allocationEvent u i b c :=
    ⟨fun hx => w.allocated_stable hu hi hx (fun p hp => congrArg f (he p hp)),
      fun hy => w.allocated_stable hu hi hy (fun p hp => congrArg f (he p hp).symm)⟩
  classical
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, iff]

theorem measurable_allocation {β : Type*} [MeasurableSpace β] {Y : Grid → β → α}
    (hm : ∀ p, Measurable (Y p)) (hf : Measurable f) (u : ℝ) (i b c : ℕ) :
    MeasurableSet {ω | f ∘ array Y ω ∈ w.allocationEvent u i b c} :=
  (w.measurable_allocationEvent u i b c).preimage
    (show Measurable (fun ω => f ∘ array Y ω) from
      Measurable.of_eval fun p => hf.comp (hm p))

variable [Nonempty α]

/-- Independence in event form, without assuming identical marginal laws. -/
theorem allocation_factor (hu : u ≤ m / (100 * (k : ℝ))) (hi : i < k) (b c : ℕ)
    (hm : ∀ p, Measurable (X p)) (hind : iIndepFun X μ) (hf : Measurable f)
    {A : Set (Fin c → α)} (hA : MeasurableSet A) :
    let G := {ω | f ∘ array X ω ∈ w.allocationEvent u i b c}
    μ (G ∩ (fun ω j => X (allocated i b c j) ω) ⁻¹' A) =
      μ G * μ ((fun ω j => X (allocated i b c j) ω) ⁻¹' A) := by
  intro G
  let S := {x : Grid → α | f ∘ x ∈ w.allocationEvent u i b c}
  let U := S.indicator (fun _ => (1 : ℕ))
  have hS : MeasurableSet S := (w.measurable_allocationEvent u i b c).preimage
    (show Measurable (fun x : Grid → α => f ∘ x) from
      Measurable.of_eval fun p => hf.comp (measurable_pi_apply p))
  have he : (U ∘ array X) ⁻¹' {1} = G := by
    classical
    ext ω
    simp [U,S,G,Set.indicator_apply]
  rw [← he]
  exact (w.allocation_unread hu hi b c f).fixed (measurable_const.indicator hS) hm hind 1 hA

/-- On an iid array, the whole allocated tuple is independent of its selection
indicator and has the same law as any fixed tuple of distinct trees. -/
theorem allocation_indep (hu : u ≤ m / (100 * (k : ℝ))) (hi : i < k) (b c : ℕ)
    (hm : ∀ p, Measurable (X p)) (hind : iIndepFun X μ)
    (hl : ∀ p q, IdentDistrib (X p) (X q) μ μ) (hf : Measurable f) (e : Fin c ↪ Grid) :
    let G := {ω | f ∘ array X ω ∈ w.allocationEvent u i b c}
    let Y := fun ω j => X (allocated i b c j) ω
    IndepFun (G.indicator (fun _ => (1 : ℝ))) Y μ ∧
      IdentDistrib Y (fun ω j => X (e j) ω) μ μ := by
  intro G Y
  let S := {x : Grid → α | f ∘ x ∈ w.allocationEvent u i b c}
  let U := S.indicator (fun _ => (1 : ℕ))
  have hS : MeasurableSet S := (w.measurable_allocationEvent u i b c).preimage
    (show Measurable (fun x : Grid → α => f ∘ x) from
      Measurable.of_eval fun p => hf.comp (measurable_pi_apply p))
  obtain ⟨hI,hD⟩ := (w.allocation_unread hu hi b c f).fresh
    (measurable_const.indicator hS) hm hind hl e
  have he : G.indicator (fun _ => (1 : ℝ)) =
      (fun n : ℕ => (n : ℝ)) ∘ (U ∘ array X) := by
    classical
    funext ω
    simp [U, S, G, Set.indicator_apply]
  rw [he]
  exact ⟨hI.comp (measurable_of_countable _) measurable_id, hD⟩

/-- Integrate any score of the allocated forest. In particular, the score may
be computed from the entire trees even though only counts determined the split. -/
theorem allocation_integral (hu : u ≤ m / (100 * (k : ℝ))) (hi : i < k) (b c : ℕ)
    (hm : ∀ p, Measurable (X p)) (hind : iIndepFun X μ)
    (hl : ∀ p q, IdentDistrib (X p) (X q) μ μ) (hf : Measurable f) (e : Fin c ↪ Grid)
    {score : (Fin c → α) → ℝ} (hs : Measurable score) :
    let G := {ω | f ∘ array X ω ∈ w.allocationEvent u i b c}
    (∫ ω, G.indicator (fun y => score (fun j => X (allocated i b c j) y)) ω ∂μ) =
      μ.real G * ∫ ω, score (fun j => X (e j) ω) ∂μ := by
  intro G
  let Y := fun ω j => X (allocated i b c j) ω
  have hG : MeasurableSet G := w.measurable_allocation hm hf u i b c
  obtain ⟨hI,hD⟩ := w.allocation_indep hu hi b c hm hind hl hf e
  have hI' : IndepFun (G.indicator (fun _ => (1 : ℝ))) (score ∘ Y) μ :=
    hI.comp measurable_id hs
  have hy : Measurable Y := Measurable.of_eval fun _ => hm _
  have hprod := hI'.integral_mul_eq_mul_integral
    (measurable_const.indicator hG).aestronglyMeasurable (hs.comp hy).aestronglyMeasurable
  have hmul : G.indicator (fun _ => (1 : ℝ)) * (score ∘ Y) = G.indicator (score ∘ Y) := by
    funext ω
    simp only [Pi.mul_apply, ← Set.indicator_mul_left, one_mul]
  rw [hmul, integral_indicator_const _ hG, smul_eq_mul, mul_one,
      (hD.comp hs).integral_eq] at hprod
  exact hprod

end KiwiLean.P5a.Query.Window
