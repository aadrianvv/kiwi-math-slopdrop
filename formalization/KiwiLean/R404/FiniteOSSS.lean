import KiwiLean.R404.FiniteBernoulliRusso

/-! A finite OSSS inequality for product colourings. At any partial reading
where both answers are possible, the algorithm may choose a new coordinate
whose query event holds for *every* completion. Recursion on the unread
set avoids encoding the order of the rest of the exploration. -/

noncomputable section
namespace KiwiLean.R404.OSSS
open Set Function MeasureTheory
open scoped Classical

variable {α : Type*}

abbrev Bits (α : Type*) := α → Bool

/-- Two inputs agreeing on all sites that have already been read. -/
def Agree (R : Finset α) (x y : Bits α) : Prop := ∀ j ∉ R, x j = y j

/-- The family Q bounds the queries of a decision procedure for the event A. -/
def Explores (A : Set (Bits α)) (Q : α → Set (Bits α)) : Prop :=
  ∀ (R : Finset α) (x y : Bits α), x ∈ A → y ∉ A → Agree R x y →
    ∃ i ∈ R, ∀ z, Agree R x z → z ∈ Q i

private def mix (R : Finset α) (x y : Bits α) : Bits α :=
  fun i => if i ∈ R then x i else y i

/-- Exchange the two samples on the unread sites. -/
private def swap (R : Finset α) (u : Bits α × Bits α) : Bits α × Bits α :=
  (mix R u.2 u.1, mix R u.1 u.2)

private theorem swap_involutive (R : Finset α) : Involutive (swap R) := by
  rintro ⟨x,y⟩
  apply Prod.ext <;> funext i <;> by_cases hi : i ∈ R <;> simp [swap,mix,hi]

private theorem mixed_agree (R : Finset α) (x y : Bits α) : Agree R x (mix R y x) :=
  fun _ hi => (ite_eq_right hi).symm

private theorem pivotal_of_mix {A : Set (Bits α)} {R : Finset α} {i : α}
    {x y : Bits α} (old : mix R x y ∈ A) (new : mix (R.erase i) x y ∉ A) :
    mix R x y ∈ pivotal A i := by
  have diff : mix R x y i ≠ mix (R.erase i) x y i := by
    intro same
    apply new
    suffices eq : mix (R.erase i) x y = mix R x y by rwa [eq]
    funext j
    by_cases h : j = i
    · exact h.symm ▸ same.symm
    · simp [mix,h]
  have eq : flipAt i (mix R x y) = mix (R.erase i) x y := by
    funext j
    by_cases h : j = i
    · subst j
      rw [flipAt, update_self]
      revert diff
      cases mix R x y i <;> cases mix (R.erase i) x y i <;> decide
    · simp [flipAt,h,mix]
  exact fun iff => new (eq ▸ iff.mp old)

variable [Fintype α] (p : Icc (0:ℝ) 1)

private def pairWeight (u : Bits α × Bits α) :=
  colorWeight p.val u.1 * colorWeight p.val u.2

private theorem pair_prod (S T : Set (Bits α)) :
    eventWeight (pairWeight p) (S ×ˢ T) =
      eventWeight (colorWeight p.val) S * eventWeight (colorWeight p.val) T := by
  unfold eventWeight
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ T <;> simp [pairWeight,hx,hy]

private theorem swap_weight (R : Finset α) (S : Set (Bits α × Bits α)) :
    eventWeight (pairWeight p) (swap R ⁻¹' S) = eventWeight (pairWeight p) S := by
  let e := (swap_involutive R).toPerm _
  have eq : pairWeight (α := α) p ∘ e = pairWeight p := by
    ext u
    change pairWeight p (swap R u) = _
    unfold pairWeight colorWeight
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i ∈ R <;> simp [swap,mix,hi,mul_comm]
  have h := eventWeight_preimage_equiv e (pairWeight p) S
  rw [eq] at h
  exact h

private theorem mass_split {β : Type*} [Fintype β] (w : β → ℝ)
    (S : Set β) (bit : β → Bool) :
    eventWeight w {x | x ∈ S ∧ bit x = true} +
      eventWeight w {x | x ∈ S ∧ bit x = false} = eventWeight w S := by
  unfold eventWeight
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  cases h : bit x <;> simp [h]

private def disagreement (A S : Set (Bits α)) (R : Finset α) : Set (Bits α × Bits α) :=
  {u | u.1 ∈ S ∧ u.1 ∈ A ∧ mix R u.1 u.2 ∉ A}

private theorem next_mass (A S : Set (Bits α)) (R : Finset α)
    (stable : ∀ x ∈ S, ∀ z, Agree R x z → z ∈ S) (i : α) :
    eventWeight (pairWeight p) (disagreement A S (R.erase i)) ≤
      eventWeight (pairWeight p) (disagreement A S R) +
      eventWeight (colorWeight p.val) S * eventWeight (colorWeight p.val) (pivotal A i) := by
  rw [← pair_prod, ← swap_weight p R (S ×ˢ pivotal A i)]
  unfold eventWeight
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro u _
  have nn : 0 ≤ pairWeight p u := mul_nonneg
    (colorWeight_nonneg p.2.1 p.2.2 _) (colorWeight_nonneg p.2.1 p.2.2 _)
  have incl (h : u ∈ disagreement A S (R.erase i)) (miss : u ∉ disagreement A S R) :
      u ∈ swap R ⁻¹' (S ×ˢ pivotal A i) := by
    exact ⟨stable u.1 h.1 _ (mixed_agree R _ _),
      pivotal_of_mix (by_contra fun no => miss ⟨h.1,h.2.1,no⟩) h.2.2⟩
  by_cases h : u ∈ disagreement A S (R.erase i)
  · rw [ite_eq_left h]
    by_cases h' : u ∈ disagreement A S R
    · rw [ite_eq_left h']
      split <;> linarith
    · rw [ite_eq_right h', ite_eq_left (incl h h'), zero_add]
  · rw [ite_eq_right h]
    split_ifs <;> linarith

private theorem terminal_mass (A S : Set (Bits α)) (R : Finset α)
    (stable : ∀ x ∈ S, ∀ z, Agree R x z → z ∈ S)
    (done : ¬ ∃ x ∈ S, x ∈ A ∧ ∃ y ∈ S, y ∉ A) :
    eventWeight (colorWeight p.val) (S ∩ A) * eventWeight (colorWeight p.val) Aᶜ =
      eventWeight (pairWeight p) (disagreement A S R) := by
  rw [← pair_prod, ← swap_weight p R]
  congr 1
  ext u
  let v := mix R u.2 u.1
  have eq : Agree R u.1 v := mixed_agree R _ _
  have same : v ∈ S ↔ u.1 ∈ S :=
    ⟨fun h => stable _ h _ (fun j hj => (eq j hj).symm),fun h => stable _ h _ eq⟩
  change ((v ∈ S ∧ v ∈ A) ∧ mix R u.1 u.2 ∉ A) ↔
    (u.1 ∈ S ∧ u.1 ∈ A ∧ mix R u.1 u.2 ∉ A)
  constructor
  · rintro ⟨⟨hs,ha⟩,hm⟩
    exact ⟨same.mp hs,by_contra fun no => done ⟨v,hs,ha,u.1,same.mp hs,no⟩,hm⟩
  · rintro ⟨hs,ha,hm⟩
    exact ⟨⟨same.mpr hs,by_contra fun no => done ⟨u.1,hs,ha,v,same.mpr hs,no⟩⟩,hm⟩

private theorem osss_aux {A : Set (Bits α)} {Q : α → Set (Bits α)} (tree : Explores A Q)
    (R : Finset α) (S : Set (Bits α))
    (same : ∀ x ∈ S, ∀ y ∈ S, Agree R x y)
    (stable : ∀ x ∈ S, ∀ z, Agree R x z → z ∈ S) :
    eventWeight (colorWeight p.val) (S ∩ A) * eventWeight (colorWeight p.val) Aᶜ ≤
      eventWeight (pairWeight p) (disagreement A S R) +
      ∑ i ∈ R, eventWeight (colorWeight p.val) (S ∩ Q i) *
        eventWeight (colorWeight p.val) (pivotal A i) := by
  induction R using Finset.strongInductionOn generalizing S with
  | _ R ih =>
    by_cases split : ∃ x ∈ S, x ∈ A ∧ ∃ y ∈ S, y ∉ A
    · obtain ⟨x,hx,ax,y,hy,ay⟩ := split
      obtain ⟨i,hi,read⟩ := tree R x y ax ay (same _ hx _ hy)
      let T := fun b : Bool => {z | z ∈ S ∧ z i = b}
      have step (b : Bool) := ih (R.erase i) (Finset.erase_ssubset hi) (T b)
        (by
          intro a ha c hc j hj
          by_cases h : j = i
          · subst j
            exact ha.2.trans hc.2.symm
          · exact same a ha.1 c hc.1 j (fun mem => hj (Finset.mem_erase.mpr ⟨h,mem⟩)))
        (by
          intro a ha z hz
          exact ⟨stable a ha.1 z (fun j hj => hz j (fun hm => hj (Finset.mem_of_mem_erase hm))),
            (hz i (Finset.notMem_erase i R)).symm.trans ha.2⟩)
      let w := colorWeight (α := α) p.val
      have separate (B : Set (Bits α)) :
          eventWeight w (T true ∩ B) + eventWeight w (T false ∩ B) = eventWeight w (S ∩ B) := by
        simpa only [T, ofPred_and, inter_assoc, inter_left_comm, inter_comm, ofPred_mem_eq] using
          mass_split w (S ∩ B) (fun u => u i)
      have disagree :
          eventWeight (pairWeight p) (disagreement A (T true) (R.erase i)) +
            eventWeight (pairWeight p) (disagreement A (T false) (R.erase i)) =
          eventWeight (pairWeight p) (disagreement A S (R.erase i)) := by
        simpa only [disagreement,T,mem_ofPred_eq,and_assoc,and_left_comm,and_comm] using
          mass_split (pairWeight p) (disagreement A S (R.erase i)) (fun u => u.1 i)
      dsimp only [w] at separate
      have both := add_le_add (step true) (step false)
      rw [← add_mul, separate A, add_add_add_comm, disagree, ← Finset.sum_add_distrib] at both
      simp_rw [← add_mul, separate] at both
      have all_read : S ∩ Q i = S := inter_eq_self_of_subset_left
        (fun z hz => read z (same x hx z hz))
      rw [← Finset.add_sum_erase _ _ hi, all_read, ← add_assoc]
      exact both.trans (add_le_add_left (next_mass p A S R stable i) _)
    · rw [terminal_mass p A S R stable split]
      apply le_add_of_nonneg_right
      exact Finset.sum_nonneg fun _ _ => mul_nonneg
        (eventWeight_nonneg (colorWeight_nonneg p.2.1 p.2.2) _)
        (eventWeight_nonneg (colorWeight_nonneg p.2.1 p.2.2) _)

/-- Finite OSSS with the pivotal probability as an upper bound on the
probability of a change upon resampling a single coordinate. -/
theorem finite_osss {A : Set (Bits α)} {Q : α → Set (Bits α)} (tree : Explores A Q) :
    (finiteColorLaw p).real A * (finiteColorLaw p).real Aᶜ ≤
      ∑ i, (finiteColorLaw p).real (Q i) * (finiteColorLaw p).real (pivotal A i) := by
  have init : disagreement A univ Finset.univ = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro u hu
    have eq : mix Finset.univ u.1 u.2 = u.1 := by ext; simp [mix]
    exact hu.2.2 (eq.symm ▸ hu.2.1)
  have h := osss_aux p tree Finset.univ univ
    (fun _ _ _ _ j hj => (hj (Finset.mem_univ j)).elim) (fun _ _ _ _ => trivial)
  have zero : eventWeight (pairWeight (α := α) p) ∅ = 0 := by simp [eventWeight]
  simp only [univ_inter,init,zero,zero_add] at h
  simp only [finiteColorLaw_real_as_weight]
  exact h

#print axioms finite_osss
end KiwiLean.R404.OSSS
