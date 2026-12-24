import KiwiLean.R404.FiniteBernoulliBK

/-! A coordinate interchange for two increasing events. At an
intermediate stage they share only part of the coordinates. A
decreasing condition on the first colouring survives the argument. -/
noncomputable section
namespace KiwiLean.R404.MonotoneSwap
open Set Function
open scoped Classical

variable {α : Type*}
abbrev Sample (α : Type*) := (α → Bool) × (α → Bool)

def trade (i : α) (x : Sample α) : Sample α :=
  (update x.1 i (x.2 i),update x.2 i (x.1 i))

theorem trade_inv (i : α) : Involutive (trade i) := by
  rintro ⟨x,y⟩
  simp [trade]

def mix (D : Finset α) (x : Sample α) : α → Bool :=
  fun i => if i ∈ D then x.1 i else x.2 i

def trial (D : Finset α) (A B C : Set (α → Bool)) : Set (Sample α) :=
  {x | x.1 ∈ B ∧ ∃ W V : Set α, (∀ i ∈ D, i ∈ W → i ∉ V) ∧
    ColorForces W x.1 A ∧ ColorForces V (mix D x) C}

variable {A B C : Set (α → Bool)} {i : α} {D : Finset α} {x : Sample α}

private theorem mix_trade (off : i ∉ D) (x : Sample α) :
    mix D (trade i x) = mix (insert i D) x := by
  funext j
  by_cases eq : j = i
  · simp [eq,mix,off,trade]
  simp [mix,trade,eq]

private theorem rise (order : x.2 i = true → x.1 i = true) :
    colorBelow x.1 (trade i x).1 := by
  intro j hj
  by_cases eq : j = i
  · subst j; simpa only [trade,update_self] using order (by simpa only [trade,update_self] using hj)
  simpa only [trade,update_of_ne eq] using hj

private theorem next (off : i ∉ D) (hb : DownwardColors B) (hc : IncreasingColors C)
    (yes : x ∈ trial (insert i D) A B C) :
    x ∈ trial D A B C ∨ trade i x ∈ trial D A B C := by
  obtain ⟨block,W,V,dis,a,c⟩ := yes
  have rest : ∀ j ∈ D, j ∈ W → j ∉ V :=
    fun j hj => dis j (Finset.mem_insert_of_mem hj)
  by_cases vi : i ∈ V
  case neg =>
    left
    refine ⟨block,W,V,rest,a,?_⟩
    intro w hw
    apply c
    intro j hj
    have ne : j ≠ i := fun e => vi (e ▸ hj)
    rw [hw hj]
    simp [mix,ne]
  by_cases up : x.1 i = true → x.2 i = true
  · left
    refine ⟨block,W,V,rest,a,c.of_colorBelow hc ?_⟩
    intro j hj
    by_cases ne : j = i
    · subst j; simpa [mix,off] using up (by simpa [mix] using hj)
    simpa [mix,ne] using hj
  right
  have down : x.2 i = true → x.1 i = true := fun h => (up (fun _ => h)).elim
  refine ⟨hb block (rise down),W,V,rest,?_,by rwa [mix_trade off]⟩
  intro w hw
  apply a
  intro j hj
  have ne : j ≠ i := fun e => dis i (Finset.mem_insert_self _ _) (e ▸ hj) vi
  rw [hw hj]
  exact update_of_ne ne _ _

private theorem both (off : i ∉ D) (ha : IncreasingColors A)
    (hc : IncreasingColors C) (yes : x ∈ trial (insert i D) A B C)
    (also : trade i x ∈ trial (insert i D) A B C) :
    x ∈ trial D A B C := by
  by_cases down : x.2 i = true → x.1 i = true
  · obtain ⟨_,W,V,dis,a,c⟩ := also
    refine ⟨yes.1,W,V,fun j hj => dis j (Finset.mem_insert_of_mem hj),
      a.of_colorBelow ha (rise down),?_⟩
    rwa [←mix_trade off,trade_inv] at c
  obtain ⟨b,W,V,dis,a,c⟩ := yes
  refine ⟨b,W,V,fun j hj => dis j (Finset.mem_insert_of_mem hj),a,c.of_colorBelow hc ?_⟩
  intro j hj
  by_cases eq : j = i
  · subst j
    have up : x.2 i = true := Bool.eq_true_of_not_eq_false
      (fun z => down (fun h => (Bool.false_ne_true (z.symm.trans h)).elim))
    simp [mix,off,up]
  simpa [mix,eq] using hj

theorem indicator (off : i ∉ D) (ha : IncreasingColors A) (hb : DownwardColors B)
    (hc : IncreasingColors C) (x : Sample α) (w : ℝ) (hw : 0 ≤ w) :
    (if x ∈ trial (insert i D) A B C then w else 0) +
      (if trade i x ∈ trial (insert i D) A B C then w else 0) ≤
    (if x ∈ trial D A B C then w else 0) + (if trade i x ∈ trial D A B C then w else 0) := by
  have H := next (A:=A) (x:=x) off hb hc
  have K := next (A:=A) (x:=trade i x) off hb hc
  have P := both (B:=B) (x:=x) off ha hc
  have Q := both (B:=B) (x:=trade i x) off ha hc
  rw [trade_inv] at K Q
  split_ifs <;> first | linarith | tauto

variable [Fintype α]

theorem start (A B C : Set (α → Bool)) :
    trial Finset.univ A B C = (disjointColorOccurrence A C ∩ B) ×ˢ univ := by
  have eq (x : Sample α) : mix Finset.univ x = x.1 := by funext j; simp [mix]
  ext x
  simp only [trial,eq,mem_ofPred_eq,mem_prod,disjointColorOccurrence,mem_inter_iff,
    mem_univ,and_true,disjoint_left,Finset.mem_univ,forall_const]
  exact and_comm

omit [Fintype α] in
theorem finish (A B C : Set (α → Bool)) : trial ∅ A B C = (A ∩ B) ×ˢ C := by
  have eq (x : Sample α) : mix ∅ x = x.2 := by funext j; simp [mix]
  ext x
  constructor
  · rintro ⟨h,W,V,_,a,c⟩
    rw [eq] at c
    exact ⟨⟨a (eqOn_refl _ _),h⟩,c (eqOn_refl _ _)⟩
  rintro ⟨⟨a,b⟩,c⟩
  refine ⟨b,univ,univ,by simp,?_,?_⟩
  · intro y hy
    rwa [show y = x.1 from funext (fun i => hy (mem_univ i))]
  rw [eq]
  intro y hy
  rwa [show y = x.2 from funext (fun i => hy (mem_univ i))]

theorem stages {Ω : Type*} [Fintype Ω] (X : Ω → Sample α) (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (perm : ∀ i, ∃ e : Equiv.Perm Ω, ∀ x, X (e x) = trade i (X x) ∧ w (e x) = w x)
    (ha : IncreasingColors A) (hb : DownwardColors B) (hc : IncreasingColors C) :
    eventWeight w (X ⁻¹' ((disjointColorOccurrence A C ∩ B) ×ˢ univ)) ≤
      eventWeight w (X ⁻¹' ((A ∩ B) ×ˢ C)) := by
  let T (D : Finset α) := X ⁻¹' trial D A B C
  have stage (D : Finset α) : eventWeight w (T D) ≤ eventWeight w (T ∅) := by
    induction D using Finset.induction_on with
    | empty => exact le_rfl
    | @insert i D off ih =>
      apply le_trans _ ih
      obtain ⟨e,prop⟩ := perm i
      let F (d : Finset α) (x : Ω) : ℝ := if x ∈ T d then w x else 0
      have total : ∑ x, (F (insert i D) x + F (insert i D) (e x)) ≤
          ∑ x, (F D x + F D (e x)) := by
        apply Finset.sum_le_sum
        intro x _
        simp only [F,T,mem_preimage,(prop x).1,(prop x).2]
        exact indicator off ha hb hc _ _ (hw x)
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Equiv.sum_comp e (F D),Equiv.sum_comp e (F (insert i D))] at total
      change ∑ x, F (insert i D) x ≤ ∑ x, F D x
      linarith only [total]
  simpa only [T,start,finish] using stage Finset.univ

#print axioms stages
end KiwiLean.R404.MonotoneSwap
