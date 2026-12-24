import KiwiLean.R404.FiniteBernoulliRusso

/-! Block resampling for finite Bernoulli boards. Refilling an arbitrary
union of blocks costs at most the sum of their individual pivotal
probabilities. The initial comparison can be localized to a strict
subset of the board, keeping the exterior colours fixed. -/

noncomputable section
namespace KiwiLean.R404.Block
open Set MeasureTheory
open scoped Classical

variable {α : Type*}
abbrev Board (α : Type*) := α → Bool

def refill (B : Set α) (x y : Board α) : Board α :=
  fun i => if i ∈ B then y i else x i

def swing (A : Set (Board α)) (B : Set α) : Set (Board α) :=
  {x | (∃ y, refill B x y ∈ A) ∧ ∃ y, refill B x y ∉ A}

theorem swing_mono (A : Set (Board α)) {B C : Set α} (h : B ⊆ C) :
    swing A B ⊆ swing A C := by
  rintro x ⟨⟨y,hy⟩,⟨z,hz⟩⟩
  have eq (u : Board α) : refill C x (refill B x u) = refill B x u := by
    funext i
    by_cases hi : i ∈ B
    · simp [refill,hi,h hi]
    simp [refill,hi]
  exact ⟨⟨_,(eq y).symm ▸ hy⟩,⟨_,(eq z).symm ▸ hz⟩⟩

def swap (B : Set α) (u : Board α × Board α) :=
  (refill B u.1 u.2, refill B u.2 u.1)

private theorem involutive (B : Set α) : Function.Involutive (swap B) := by
  rintro ⟨x,y⟩
  apply Prod.ext <;> funext i <;> by_cases hi : i ∈ B <;> simp [swap,refill,hi]

variable [Fintype α] (p : Icc (0:ℝ) 1)

def pairWeight (u : Board α × Board α) := colorWeight p.val u.1 * colorWeight p.val u.2

theorem pair_nonneg (u : Board α × Board α) : 0 ≤ pairWeight p u :=
  mul_nonneg (colorWeight_nonneg p.2.1 p.2.2 _) (colorWeight_nonneg p.2.1 p.2.2 _)

theorem swap_weight (B : Set α) (S : Set (Board α × Board α)) :
    eventWeight (pairWeight p) (swap B ⁻¹' S) = eventWeight (pairWeight p) S := by
  let e := (involutive B).toPerm _
  have eq : pairWeight (α := α) p ∘ e = pairWeight p := by
    ext u
    change pairWeight p (swap B u) = _
    unfold pairWeight colorWeight
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i ∈ B <;> simp [swap,refill,hi,mul_comm]
  have h := eventWeight_preimage_equiv e (pairWeight p) S
  rw [eq] at h
  exact h

theorem pair_prod (A B : Set (Board α)) :
    eventWeight (pairWeight p) (A ×ˢ B) =
      (finiteColorLaw p).real A * (finiteColorLaw p).real B := by
  simp only [finiteColorLaw_real_as_weight,eventWeight,Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ B <;> simp [pairWeight,hx,hy]

def loss (A : Set (Board α)) (B : Set α) :=
  eventWeight (pairWeight p) {u | u.1 ∈ A ∧ refill B u.1 u.2 ∉ A}

theorem loss_le_swing (A : Set (Board α)) (B : Set α) :
    loss p A B ≤ (finiteColorLaw p).real (swing A B) := by
  have eq := pair_prod p (swing A B) univ
  rw [probReal_univ,mul_one] at eq
  refine le_trans (eventWeight_mono (pair_nonneg p) ?_) eq.le
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  have same : refill B x x = x := by ext; simp [refill]
  exact ⟨⟨⟨x,same.symm ▸ hx⟩,⟨y,hy⟩⟩,mem_univ _⟩

theorem loss_union (A : Set (Board α)) (B C : Set α) :
    loss p A (B ∪ C) ≤ loss p A B + loss p A (C \ B) := by
  unfold loss
  rw [← swap_weight p B {u | u.1 ∈ A ∧ refill (C \ B) u.1 u.2 ∉ A}]
  unfold eventWeight
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro u _
  have eq : refill (C \ B) (swap B u).1 (swap B u).2 = refill (B ∪ C) u.1 u.2 := by
    funext i
    by_cases hi : i ∈ B <;> by_cases hj : i ∈ C <;> simp [swap,refill,hi,hj]
  have hn := pair_nonneg p u
  simp only [mem_preimage,mem_ofPred_eq,eq]
  split_ifs <;> first | linarith | tauto

theorem loss_cover {ι : Type*} (A : Set (Board α)) (S : Finset ι) (D : ι → Set α) :
    loss p A (⋃ i ∈ S, D i) ≤ ∑ i ∈ S, (finiteColorLaw p).real (swing A (D i)) := by
  induction S using Finset.induction_on with
  | empty =>
    have e (x y : Board α) : refill ∅ x y = x := by ext; simp [refill]
    simp [loss,eventWeight,e]
  | @insert i S hi ih =>
    have eq : (⋃ j ∈ insert i S, D j) = (⋃ j ∈ S, D j) ∪ D i := by
      ext z
      simp only [mem_iUnion,Finset.mem_insert,mem_union]
      grind
    rw [Finset.sum_insert hi,eq,add_comm]
    exact (loss_union p A _ _).trans (add_le_add ih ((loss_le_swing p A _).trans
      (measureReal_mono (swing_mono A sdiff_subset))))

def sectionMass (A : Set (Board α)) (B : Set α) (x : Board α) :=
  (finiteColorLaw p).real (refill B x ⁻¹' A)

theorem section_sum (A : Set (Board α)) (B : Set α) (f : Board α → ℝ)
    (fixed : ∀ x y, f (refill B x y) = f x) :
    ∑ x, colorWeight p.val x * sectionMass p A B x * f x =
      ∑ x, if x ∈ A then colorWeight p.val x * f x else 0 := by
  let e := (involutive B).toPerm _
  have norm : ∑ x : Board α, colorWeight p.val x = 1 := by
    simpa [eventWeight] using ((finiteColorLaw_real_as_weight p (univ : Set (Board α))).symm.trans
      probReal_univ)
  let g := fun u : Board α × Board α => if u.1 ∈ A then pairWeight p u * f u.1 else 0
  trans ∑ u, g (e u)
  · rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    rw [sectionMass,finiteColorLaw_real_as_weight,eventWeight,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y _
    have eq : pairWeight p (e (x,y)) = pairWeight p (x,y) := by
      change pairWeight p (swap B (x,y)) = _
      unfold pairWeight colorWeight
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ B <;> simp [swap,refill,hi,mul_comm]
    unfold g
    rw [eq]
    change _ = if refill B x y ∈ A then _ * f (refill B x y) else 0
    rw [fixed]
    simp only [mem_preimage]
    split <;> simp [pairWeight]
  rw [Equiv.sum_comp e g,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x ∈ A
  · simp only [g,hx,ite_true,pairWeight,← Finset.sum_mul,← Finset.mul_sum,norm,mul_one]
  simp [g,hx]

theorem section_avg (A : Set (Board α)) (B : Set α) :
    ∑ x, colorWeight p.val x * sectionMass p A B x = (finiteColorLaw p).real A := by
  rw [finiteColorLaw_real_as_weight]
  simpa only [eventWeight,mul_one] using section_sum p A B (fun _ => 1) (fun _ _ => rfl)

theorem loss_formula (A : Set (Board α)) (B : Set α) :
    loss p A B = ∑ x, colorWeight p.val x * sectionMass p A B x * sectionMass p Aᶜ B x := by
  have fix (x y : Board α) : sectionMass p Aᶜ B (refill B x y) = sectionMass p Aᶜ B x := by
    have eq : refill B (refill B x y) = refill B x := by
      funext z i
      by_cases hi : i ∈ B <;> simp [refill,hi]
    rw [sectionMass,eq]
    rfl
  rw [section_sum p A B _ fix,loss,eventWeight,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x ∈ A
  · rw [ite_eq_left hx,sectionMass,finiteColorLaw_real_as_weight,eventWeight,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    simp [pairWeight,hx,mul_ite]
  simp [hx]

#print axioms loss_formula
#print axioms loss_cover
end KiwiLean.R404.Block
