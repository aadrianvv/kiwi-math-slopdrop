module

public import KiwiLean.Wave4_3
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! Wave 4.3: leaf-address semantics and exact unrestricted asymptotic
inducibility. The host is encoded recursively by its children; the Q4
event is tested on actual distinct leaf addresses by their first split. -/

namespace KiwiLean.Wave4_3.Bridge
noncomputable section

def tripleDistinct {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, if i ≠ j ∧ i ≠ k ∧ j ≠ k then p i*p j*p k else 0

/-- Inclusion-exclusion for three draws belonging to distinct root branches. -/
theorem tripleDistinct_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) :
    tripleDistinct p = 6 * nodeTerm Finset.univ p := by
  classical
  have pointwise (i j k : ι) :
      (if i ≠ j ∧ i ≠ k ∧ j ≠ k then p i*p j*p k else 0) =
        p i*p j*p k -
          ((if i = j then p i*p j*p k else 0) + (if i = k then p i*p j*p k else 0)
            + (if j = k then p i*p j*p k else 0)) +
          2*(if i = j ∧ i = k then p i*p j*p k else 0) := by
    have hh (A B C : Prop) [Decidable A] [Decidable B] [Decidable C] (h1 : A → B → C) (h2 : A → C → B) (h3 : B → C → A)
        (r : ℝ) :
        (if ¬ A ∧ ¬ B ∧ ¬ C then r else 0) =
          r - ((if A then r else 0)+(if B then r else 0)+(if C then r else 0)) +
            2*(if A ∧ B then r else 0) := by
      by_cases a : A <;> by_cases b : B <;> by_cases c : C
      all_goals first
        | exact (c (h1 a b)).elim
        | exact (b (h2 a c)).elim
        | exact (a (h3 b c)).elim
        | simp [a,b,c]; try ring
    exact hh (i=j) (i=k) (j=k) (fun a b => a.symm.trans b)
      (fun a c => a.trans c) (fun b c => b.trans c.symm) _
  have allS : (∑ i, ∑ j, ∑ k, p i*p j*p k) = (∑ i, p i)^3 := by
    simp only [← Finset.mul_sum, mul_assoc]
    simp only [← Finset.sum_mul]
    ring
  have ijS : (∑ i, ∑ j, ∑ k, if i = j then p i*p j*p k else 0) =
      (∑ i, p i)*(∑ i, (p i)^2) := by
    have hh (i : ι) : (∑ j, ∑ k, if i = j then p i*p j*p k else 0) =
        (p i)^2*(∑ k, p k) := by
      rw [Finset.sum_eq_single i]
      · simp only [ite_true, ← Finset.mul_sum, pow_two]
      · intro j _ hj
        simp [hj.symm]
      · simp
    simp_rw [hh]
    rw [← Finset.sum_mul, mul_comm]
  have ikS : (∑ i, ∑ j, ∑ k, if i = k then p i*p j*p k else 0) =
      (∑ i, p i)*(∑ i, (p i)^2) := by
    have hh (i j : ι) : (∑ k, if i = k then p i*p j*p k else 0) = (p i)^2*p j := by
      rw [Finset.sum_eq_single i]
      · simp only [ite_true]
        ring
      · intro k _ hk; simp [hk.symm]
      · simp
    simp_rw [hh, ← Finset.mul_sum, ← Finset.sum_mul]
    exact mul_comm _ _
  have jkS : (∑ i, ∑ j, ∑ k, if j = k then p i*p j*p k else 0) =
      (∑ i, p i)*(∑ i, (p i)^2) := by
    have hh (i j : ι) : (∑ k, if j = k then p i*p j*p k else 0) = p i*(p j)^2 := by
      rw [Finset.sum_eq_single j]
      · simp only [ite_true]
        ring
      · intro k _ hk; simp [hk.symm]
      · simp
    simp only [hh, ← Finset.mul_sum, ← Finset.sum_mul]
  have dS : (∑ i, ∑ j, ∑ k, if i = j ∧ i = k then p i*p j*p k else 0) = ∑ i, (p i)^3 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i]
      · simp only [true_and, ite_true]
        ring
      · intro k _ hk; simp [hk.symm]
      · simp
    · intro j _ hj; simp [hj.symm]
    · simp
  unfold tripleDistinct nodeTerm powerSum
  simp_rw [pointwise]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib]
  simp only [← Finset.mul_sum]
  simp only [← Finset.mul_sum] at allS
  rw [allS, ijS, ikS, jkS, dS]
  simp only [pow_one]
  ring


theorem distinctFraction_eq (n : ℕ) (hn : 4 ≤ n) :
    distinctFraction n = (Fintype.card (Fin 4 ↪ Fin n) : ℝ) / (n:ℝ)^4 := by
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [Fintype.card_embedding_eq]
  simp only [Fintype.card_fin, Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero,
    Nat.cast_mul, mul_one]
  rw [Nat.cast_sub (show 3 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega),
    Nat.cast_sub (show 1 ≤ n by omega)]
  unfold distinctFraction
  push_cast
  field_simp


def singletonOutside {ι : Type*} [Fintype ι] [DecidableEq ι] (p v : ι → ℝ) : ℝ :=
  ∑ _slot : Fin 4, ∑ i, ∑ j, if j ≠ i then (p i)^3*v i*p j else 0

/-- Root copies with three leaves inside one branch and one leaf outside. -/
theorem singletonOutside_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (p v : ι → ℝ)
    (ht : ∑ i, p i = 1) :
    singletonOutside p v = 4*(∑ i, (1-p i)*(p i)^3*v i) := by
  unfold singletonOutside
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hh (j : ι) : (if j ≠ i then (p i)^3*v i*p j else 0) =
      (p i)^3*v i*(if j ≠ i then p j else 0) := by
    by_cases h : j = i <;> simp [h]
  simp only [hh, ← Finset.mul_sum]
  have h : (∑ j, if j ≠ i then p j else 0) = 1-p i := by
    calc
      _ = ∑ j, (p j - if j = i then p j else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : j = i <;> simp [h]
      _ = _ := by simp [Finset.sum_sub_distrib,ht]
  rw [h]
  ring


/-- Leaf addresses of a rooted tree, labeled by the successive branch choices. -/
def Leaf : MassTree → Type
  | .leaf => PUnit
  | .node n _ _ _ c => Σ i : Fin n, Leaf (c i)

@[instance_reducible] def leafFintype (T : MassTree) : Fintype (Leaf T) := by
  induction T with
  | leaf => exact inferInstanceAs (Fintype PUnit)
  | node n p hp ht c ih =>
    letI : ∀ i, Fintype (Leaf (c i)) := ih
    exact inferInstanceAs (Fintype (Σ i : Fin n, Leaf (c i)))

attribute [local instance] leafFintype

def leafWeight : (T : MassTree) → Leaf T → ℝ
  | .leaf, _ => 1
  | .node _ p _ _ c, ⟨i,l⟩ => p i * leafWeight (c i) l

theorem leafWeight_nonneg (T : MassTree) (l : Leaf T) : 0 ≤ leafWeight T l := by
  induction T with
  | leaf => exact zero_le_one
  | node n p hp ht c ih =>
    obtain ⟨i,l⟩ := l
    exact mul_nonneg (hp i) (ih i l)

theorem leafWeight_sum (T : MassTree) : ∑ l : Leaf T, leafWeight T l = 1 := by
  induction T with
  | leaf =>
    change (∑ _l : PUnit, (1:ℝ)) = 1
    simp
  | node n p hp ht c ih =>
    change (∑ l : Σ i : Fin n, Leaf (c i), p l.1 * leafWeight (c l.1) l.2) = 1
    rw [Fintype.sum_sigma]
    simp_rw [← Finset.mul_sum,ih,mul_one]
    exact ht


/-- Shape recognizer on three actual leaf addresses. Equal-address draws fail,
    since they ultimately reach the leaf case. Unary paths are suppressed. -/
def starEvent : (T : MassTree) → Leaf T → Leaf T → Leaf T → Prop
  | .leaf, _, _, _ => False
  | .node _ _ _ _ c, ⟨i,a⟩, ⟨j,b⟩, ⟨k,d⟩ =>
      if hj : j = i then
        if hk : k = i then starEvent (c i) a (hj ▸ b) (hk ▸ d) else False
      else k ≠ i ∧ k ≠ j

attribute [local instance] Classical.propDecidable

def starProb (T : MassTree) : ℝ :=
  ∑ a : Leaf T, ∑ b : Leaf T, ∑ d : Leaf T,
    if starEvent T a b d then leafWeight T a * leafWeight T b * leafWeight T d else 0

theorem star_prob_leaf : starProb .leaf = 0 := by
  simp [starProb,starEvent]

def branchCross {n : ℕ} (p : Fin n → ℝ) (i j k : Fin n) : ℝ :=
  if i ≠ j ∧ i ≠ k ∧ j ≠ k then p i*p j*p k else 0

/-- All scores for a single prescribed ordered pattern of three branch indices. -/
theorem conditional_star_sum {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i)
    (ht : ∑ i, p i = 1) (c : Fin n → MassTree) (i j k : Fin n) :
    (∑ a : Leaf (c i), ∑ b : Leaf (c j), ∑ d : Leaf (c k),
      if starEvent (.node n p hp ht c) ⟨i,a⟩ ⟨j,b⟩ ⟨k,d⟩ then
        leafWeight (.node n p hp ht c) ⟨i,a⟩ *
        leafWeight (.node n p hp ht c) ⟨j,b⟩ *
        leafWeight (.node n p hp ht c) ⟨k,d⟩ else 0) =
    (if i = j ∧ i = k then (p i)^3 * starProb (c i) else 0) + branchCross p i j k := by
  by_cases hj : j = i
  · subst j
    by_cases hk : k = i
    · subst k
      simp [starEvent,leafWeight,branchCross,starProb]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      split <;> (simp_all; try ring)
    · simp [starEvent,hk,branchCross,Ne.symm hk]
  · have hj' := Ne.symm hj
    by_cases hk : k = i
    · subst k
      simp [starEvent,branchCross,hj,hj']
    · by_cases hkj : k = j
      · subst k
        simp [starEvent,branchCross,hj,hj']
      · have hk' := Ne.symm hk
        have hkj' := Ne.symm hkj
        simp [starEvent,branchCross,hj,hk,hkj,hj',hk',hkj',leafWeight]
        have factor (a : Leaf (c i)) (b : Leaf (c j)) (d : Leaf (c k)) :
            p i * leafWeight (c i) a * (p j * leafWeight (c j) b) *
                (p k * leafWeight (c k) d) =
              (p i*p j*p k) * leafWeight (c i) a *
                leafWeight (c j) b * leafWeight (c k) d := by ring
        simp_rw [factor]
        simp only [← Finset.mul_sum,leafWeight_sum,mul_one]


/-- Reindex three sigma-type sums by branch indices first. -/
theorem sum_addr3 {ι : Type*} [Fintype ι] (A : ι → Type*) [∀ i, Fintype (A i)]
    (f : (Sigma A) → (Sigma A) → (Sigma A) → ℝ) :
    (∑ a, ∑ b, ∑ c, f a b c) =
    ∑ i, ∑ j, ∑ k, ∑ a : A i, ∑ b : A j, ∑ c : A k, f ⟨i,a⟩ ⟨j,b⟩ ⟨k,c⟩ := by
  simp_rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (A j))) (t := (Finset.univ : Finset ι))]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (A i))) (t := (Finset.univ : Finset ι))]

private theorem triple_same_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℝ) :
    (∑ i, ∑ j, ∑ k, if i = j ∧ i = k then f i else 0) = ∑ i, f i := by
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [hk.symm]
    · simp
  · intro j _ hj; simp [hj.symm]
  · simp

theorem star_prob_node {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i)
    (ht : ∑ i, p i = 1) (c : Fin n → MassTree) :
    starProb (.node n p hp ht c) = threeAt Finset.univ p (fun i => starProb (c i)) := by
  let T := MassTree.node n p hp ht c
  change (∑ a : (Σ i, Leaf (c i)), ∑ b : (Σ i, Leaf (c i)), ∑ d : (Σ i, Leaf (c i)),
      if starEvent T a b d then leafWeight T a * leafWeight T b * leafWeight T d else 0) = _
  rw [sum_addr3 (fun i => Leaf (c i)) (fun a b d =>
    if starEvent T a b d then leafWeight T a * leafWeight T b * leafWeight T d else 0)]
  dsimp only [T]
  simp_rw [conditional_star_sum p hp ht c,Finset.sum_add_distrib]
  rw [triple_same_sum]
  have hc : (∑ i, ∑ j, ∑ k, branchCross p i j k) = tripleDistinct p := rfl
  rw [hc,tripleDistinct_eq]
  rfl

theorem star_semantics (T : MassTree) : starProb T = T.v := by
  induction T with
  | leaf => exact star_prob_leaf
  | node n p hp ht c ih =>
    rw [star_prob_node]
    simp_rw [ih]
    rfl

#print axioms star_semantics

/-- The subshape of four leaves, after suppressing unary paths, is Q4 iff all
    four continue into the same branch and form Q4 there, or one of the four
    leaves is outside the branch of the three whose shape is a 3-star. -/
def qEvent : (T : MassTree) → Leaf T → Leaf T → Leaf T → Leaf T → Prop
  | .leaf, _, _, _, _ => False
  | .node _ _ _ _ c, ⟨i,a⟩, ⟨j,b⟩, ⟨k,d⟩, ⟨l,e⟩ =>
      (∃ (hj : j = i) (hk : k = i) (hl : l = i),
        qEvent (c i) a (hj ▸ b) (hk ▸ d) (hl ▸ e)) ∨
      (i ≠ j ∧ ∃ (hk : k = j) (hl : l = j), starEvent (c j) b (hk ▸ d) (hl ▸ e)) ∨
      (j ≠ i ∧ ∃ (hk : k = i) (hl : l = i), starEvent (c i) a (hk ▸ d) (hl ▸ e)) ∨
      (k ≠ i ∧ ∃ (hj : j = i) (hl : l = i), starEvent (c i) a (hj ▸ b) (hl ▸ e)) ∨
      (l ≠ i ∧ ∃ (hj : j = i) (hk : k = i), starEvent (c i) a (hj ▸ b) (hk ▸ d))

def qProb (T : MassTree) : ℝ :=
  ∑ a : Leaf T, ∑ b : Leaf T, ∑ d : Leaf T, ∑ e : Leaf T,
    if qEvent T a b d e then leafWeight T a * leafWeight T b * leafWeight T d * leafWeight T e else 0

theorem q_prob_leaf : qProb .leaf = 0 := by
  simp [qProb,qEvent]


def eventMass3 {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (a : A → ℝ) (b : B → ℝ) (c : C → ℝ) (E : A → B → C → Prop) : ℝ :=
  ∑ x, ∑ y, ∑ z, if E x y z then a x*b y*c z else 0

def eventMass4 {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (a : A → ℝ) (b : B → ℝ) (c : C → ℝ) (d : D → ℝ) (E : A → B → C → D → Prop) : ℝ :=
  ∑ w, ∑ x, ∑ y, ∑ z, if E w x y z then a w*b x*c y*d z else 0

theorem eventMass4_scale {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (a : A → ℝ) (b : B → ℝ) (c : C → ℝ) (d : D → ℝ) (E : A → B → C → D → Prop)
    (u v w z : ℝ) :
    eventMass4 (fun i => u*a i) (fun i => v*b i) (fun i => w*c i) (fun i => z*d i) E =
      (u*v*w*z) * eventMass4 a b c d E := by
  unfold eventMass4
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  by_cases h : E i j k l <;> (simp only [h,ite_true,ite_false,mul_zero]; try ring)

theorem eventMass4_drop_first {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (a : A → ℝ) (b : B → ℝ) (c : C → ℝ) (d : D → ℝ) (E : B → C → D → Prop)
    (h : ∑ i, a i = 1) :
    eventMass4 a b c d (fun _ x y z => E x y z) = eventMass3 b c d E := by
  unfold eventMass4 eventMass3
  have he (i : A) (j : B) (k : C) (l : D) :
      (if E j k l then a i*b j*c k*d l else 0) =
        a i * (if E j k l then b j*c k*d l else 0) := by
    by_cases hh : E j k l <;> simp [hh,mul_assoc]
  simp_rw [he, ← Finset.mul_sum, ← Finset.sum_mul, h, one_mul]


theorem eventMass4_swap12 {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (a : A → ℝ) (b : B → ℝ) (c : C → ℝ) (d : D → ℝ) (E : A → B → C → D → Prop) :
    eventMass4 a b c d E = eventMass4 b a c d (fun x w y z => E w x y z) := by
  unfold eventMass4
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  by_cases hh : E j i k l <;> (simp only [hh,ite_true,ite_false]; try ring)

theorem eventMass4_swap23 {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (a : A → ℝ) (b : B → ℝ) (c : C → ℝ) (d : D → ℝ) (E : A → B → C → D → Prop) :
    eventMass4 a b c d E = eventMass4 a c b d (fun w y x z => E w x y z) := by
  unfold eventMass4
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  by_cases hh : E i k j l <;> (simp only [hh,ite_true,ite_false]; try ring)

theorem eventMass4_swap34 {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (a : A → ℝ) (b : B → ℝ) (c : C → ℝ) (d : D → ℝ) (E : A → B → C → D → Prop) :
    eventMass4 a b c d E = eventMass4 a b d c (fun w x z y => E w x y z) := by
  unfold eventMass4
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  by_cases hh : E i j l k <;> (simp only [hh,ite_true,ite_false]; try ring)

theorem eventMass4_drop_second {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (a : A → ℝ) (b : B → ℝ) (c : C → ℝ) (d : D → ℝ) (E : A → C → D → Prop)
    (h : ∑ i, b i = 1) :
    eventMass4 a b c d (fun w _ y z => E w y z) = eventMass3 a c d E := by
  rw [eventMass4_swap12]
  exact eventMass4_drop_first b a c d E h

theorem eventMass4_drop_third {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (a : A → ℝ) (b : B → ℝ) (c : C → ℝ) (d : D → ℝ) (E : A → B → D → Prop)
    (h : ∑ i, c i = 1) :
    eventMass4 a b c d (fun w x _ z => E w x z) = eventMass3 a b d E := by
  rw [eventMass4_swap23]
  exact eventMass4_drop_second a c b d E h

theorem eventMass4_drop_fourth {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (a : A → ℝ) (b : B → ℝ) (c : C → ℝ) (d : D → ℝ) (E : A → B → C → Prop)
    (h : ∑ i, d i = 1) :
    eventMass4 a b c d (fun w x y _ => E w x y) = eventMass3 a b c E := by
  rw [eventMass4_swap34]
  exact eventMass4_drop_third a b d c E h


theorem eventMass4_false {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (a : A → ℝ) (b : B → ℝ) (c : C → ℝ) (d : D → ℝ) :
    eventMass4 a b c d (fun _ _ _ _ => False) = 0 := by
  simp [eventMass4]

def qBranch (n : ℕ) (p : Fin n → ℝ) (c : Fin n → MassTree)
    (i j k l : Fin n) : ℝ :=
  (if j = i ∧ k = i ∧ l = i then (p i)^4*qProb (c i) else 0) +
  (if i ≠ j ∧ k = j ∧ l = j then p i*(p j)^3*starProb (c j) else 0) +
  (if j ≠ i ∧ k = i ∧ l = i then p j*(p i)^3*starProb (c i) else 0) +
  (if k ≠ i ∧ j = i ∧ l = i then p k*(p i)^3*starProb (c i) else 0) +
  (if l ≠ i ∧ j = i ∧ k = i then p l*(p i)^3*starProb (c i) else 0)

theorem conditional_q_sum {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i)
    (ht : ∑ i, p i = 1) (c : Fin n → MassTree) (i j k l : Fin n) :
    eventMass4 (fun a => leafWeight (.node n p hp ht c) ⟨i,a⟩)
      (fun b => leafWeight (.node n p hp ht c) ⟨j,b⟩)
      (fun d => leafWeight (.node n p hp ht c) ⟨k,d⟩)
      (fun e => leafWeight (.node n p hp ht c) ⟨l,e⟩)
      (fun a b d e => qEvent (.node n p hp ht c) ⟨i,a⟩ ⟨j,b⟩ ⟨k,d⟩ ⟨l,e⟩) =
      qBranch n p c i j k l := by
  simp only [leafWeight]
  rw [eventMass4_scale]
  unfold qBranch
  by_cases hj : j = i
  · subst j
    by_cases hk : k = i
    · subst k
      by_cases hl : l = i
      · subst l
        simp [qEvent,qProb,eventMass4,pow_succ,mul_assoc]
      · simp [qEvent,hl]
        rw [eventMass4_drop_fourth _ _ _ _ _ (leafWeight_sum _)]
        change p i*p i*p i*p l*starProb (c i) = _
        ring
    · by_cases hl : l = i
      · subst l
        simp [qEvent,hk]
        rw [eventMass4_drop_third _ _ _ _ _ (leafWeight_sum _)]
        change p i*p i*p k*p i*starProb (c i) = _
        ring
      · simp [qEvent,hk,hl,eventMass4_false]
  · have hi := Ne.symm hj
    by_cases hk : k = i
    · subst k
      by_cases hl : l = i
      · subst l
        simp [qEvent,hj,hi]
        rw [eventMass4_drop_second _ _ _ _ _ (leafWeight_sum _)]
        change p i*p j*p i*p i*starProb (c i) = _
        ring
      · simp [qEvent,hj,hi,hl,eventMass4_false]
    · by_cases hkj : k = j
      · subst k
        by_cases hlj : l = j
        · subst l
          simp [qEvent,hj,hi]
          rw [eventMass4_drop_first _ _ _ _ _ (leafWeight_sum _)]
          change p i*p j*p j*p j*starProb (c j) = _
          ring
        · simp [qEvent,hj,hi,hlj,eventMass4_false]
      · simp [qEvent,hj,hi,hk,hkj,eventMass4_false]


theorem sum_addr4 {ι : Type*} [Fintype ι] (A : ι → Type*) [∀ i, Fintype (A i)]
    (f : (Sigma A) → (Sigma A) → (Sigma A) → (Sigma A) → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) =
    ∑ i, ∑ j, ∑ k, ∑ l, ∑ a : A i, ∑ b : A j, ∑ c : A k, ∑ d : A l,
      f ⟨i,a⟩ ⟨j,b⟩ ⟨k,c⟩ ⟨l,d⟩ := by
  simp_rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm (s := (Finset.univ : Finset (A i))) (t := (Finset.univ : Finset ι))]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (A j))) (t := (Finset.univ : Finset ι))]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (A i))) (t := (Finset.univ : Finset ι))]
  apply Finset.sum_congr rfl
  intro k _
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (A k))) (t := (Finset.univ : Finset ι)),
    Finset.sum_comm (s := (Finset.univ : Finset (A j))) (t := (Finset.univ : Finset ι)),
    Finset.sum_comm (s := (Finset.univ : Finset (A i))) (t := (Finset.univ : Finset ι))]

private theorem collapse_copy {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)
    (P : Prop) [Decidable P] (r : ℝ) :
    (∑ j, if j = i ∧ P then r else 0) = if P then r else 0 := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

private theorem one_off_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p v : ι → ℝ) (ht : ∑ i, p i = 1) :
    (∑ i, ∑ j, if j ≠ i then p j*(p i)^3*v i else 0) =
      ∑ i, (1-p i)*(p i)^3*v i := by
  apply Finset.sum_congr rfl
  intro i _
  have hh (j : ι) : (if j ≠ i then p j*(p i)^3*v i else 0) =
      (p i)^3*v i*(if j ≠ i then p j else 0) := by
    by_cases h : j = i
    · simp [h]
    · simp [h]
      ring
  simp only [hh,← Finset.mul_sum]
  have h : (∑ j, if j ≠ i then p j else 0) = 1-p i := by
    calc
      _ = ∑ j, (p j - if j = i then p j else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : j = i <;> simp [h]
      _ = _ := by simp [Finset.sum_sub_distrib,ht]
  rw [h]
  ring


private theorem collapse_end {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)
    (P : Prop) [Decidable P] (r : ℝ) :
    (∑ j, if P ∧ j = i then r else 0) = if P then r else 0 := by
  simpa only [and_comm] using collapse_copy i P r

theorem qBranch_sum (n : ℕ) (p : Fin n → ℝ) (c : Fin n → MassTree) (ht : ∑ i, p i = 1) :
    (∑ i, ∑ j, ∑ k, ∑ l, qBranch n p c i j k l) =
      fourAt Finset.univ p (fun i => starProb (c i)) (fun i => qProb (c i)) := by
  let v := fun i => starProb (c i)
  let q := fun i => qProb (c i)
  let term := ∑ i, (1-p i)*(p i)^3*v i
  have h0 : (∑ i, ∑ j, ∑ k, ∑ l, if j = i ∧ k = i ∧ l = i then (p i)^4*q i else 0) =
      ∑ i, (p i)^4*q i := by
    simp only [← and_assoc, collapse_end, collapse_end, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h1 : (∑ i, ∑ j, ∑ k, ∑ l, if i ≠ j ∧ k = j ∧ l = j then p i*(p j)^3*v j else 0) = term := by
    simp only [← and_assoc,collapse_end]
    rw [Finset.sum_comm]
    exact one_off_sum p v ht
  have h2 : (∑ i, ∑ j, ∑ k, ∑ l, if j ≠ i ∧ k = i ∧ l = i then p j*(p i)^3*v i else 0) = term := by
    simp only [← and_assoc,collapse_end]
    exact one_off_sum p v ht
  have h3 : (∑ i, ∑ j, ∑ k, ∑ l, if k ≠ i ∧ j = i ∧ l = i then p k*(p i)^3*v i else 0) = term := by
    simp only [← and_assoc,collapse_end]
    calc
      _ = ∑ i, ∑ k, ∑ j, if k ≠ i ∧ j = i then p k*(p i)^3*v i else 0 := by
        exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = _ := by
        simp only [collapse_end]
        exact one_off_sum p v ht
  have h4 : (∑ i, ∑ j, ∑ k, ∑ l, if l ≠ i ∧ j = i ∧ k = i then p l*(p i)^3*v i else 0) = term := by
    calc
      _ = ∑ i, ∑ l, ∑ j, ∑ k, if l ≠ i ∧ j = i ∧ k = i then p l*(p i)^3*v i else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        calc
          _ = ∑ j, ∑ l, ∑ k, if l ≠ i ∧ j = i ∧ k = i then p l*(p i)^3*v i else 0 := by
            exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
      _ = _ := by
        simp only [← and_assoc,collapse_end]
        exact one_off_sum p v ht
  simp only [qBranch,Finset.sum_add_distrib]
  change ((∑ i, ∑ j, ∑ k, ∑ l, if j = i ∧ k = i ∧ l = i then (p i)^4*q i else 0) + _ + _ + _ + _) = _
  rw [h0,h1,h2,h3,h4]
  change (∑ i, (p i)^4*q i) + term + term + term + term = (∑ i, (p i)^4*q i) + 4*term
  ring

theorem q_prob_node {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i)
    (ht : ∑ i, p i = 1) (c : Fin n → MassTree) :
    qProb (.node n p hp ht c) = fourAt Finset.univ p (fun i => starProb (c i)) (fun i => qProb (c i)) := by
  let T := MassTree.node n p hp ht c
  change (∑ a : (Σ i, Leaf (c i)), ∑ b : (Σ i, Leaf (c i)), ∑ d : (Σ i, Leaf (c i)),
      ∑ e : (Σ i, Leaf (c i)),
      if qEvent T a b d e then leafWeight T a * leafWeight T b * leafWeight T d * leafWeight T e else 0) = _
  rw [sum_addr4 (fun i => Leaf (c i)) (fun a b d e =>
    if qEvent T a b d e then leafWeight T a * leafWeight T b * leafWeight T d * leafWeight T e else 0)]
  change (∑ i, ∑ j, ∑ k, ∑ l, eventMass4 (fun a => leafWeight T ⟨i,a⟩)
      (fun b => leafWeight T ⟨j,b⟩) (fun d => leafWeight T ⟨k,d⟩)
      (fun e => leafWeight T ⟨l,e⟩)
      (fun a b d e => qEvent T ⟨i,a⟩ ⟨j,b⟩ ⟨k,d⟩ ⟨l,e⟩)) = _
  dsimp only [T]
  simp_rw [conditional_q_sum p hp ht c]
  exact qBranch_sum n p c ht

theorem q_semantics (T : MassTree) : qProb T = T.q := by
  induction T with
  | leaf => exact q_prob_leaf
  | node n p hp ht c ih =>
    rw [q_prob_node]
    simp_rw [ih,star_semantics]
    rfl

theorem weighted_q4_upper (T : MassTree) : qProb T ≤ 1/2 := by rw [q_semantics]; exact T.q_le_half

#print axioms q_semantics
#print axioms weighted_q4_upper

def D3 {A : Type*} (a b c : A) : Prop := a ≠ b ∧ a ≠ c ∧ b ≠ c
def D4 {A : Type*} (a b c d : A) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

private theorem sigma_ne {I : Type*} {A : I → Type*} {i j : I} (h : i ≠ j) (a : A i) (b : A j) :
    (⟨i,a⟩ : Sigma A) ≠ ⟨j,b⟩ :=
  fun e => h (congrArg Sigma.fst e)

@[local simp] private theorem sigma_ne_same {I : Type*} {A : I → Type*} {i : I} (a b : A i) :
    ((⟨i,a⟩ : Sigma A) ≠ ⟨i,b⟩) ↔ a ≠ b :=
  not_congr sigma_mk_injective.eq_iff

theorem star_distinct (T : MassTree) (a b d : Leaf T) (h : starEvent T a b d) : D3 a b d := by
  induction T with
  | leaf => exact False.elim h
  | node n p hp ht c ih =>
    obtain ⟨i,a⟩ := a
    obtain ⟨j,b⟩ := b
    obtain ⟨k,d⟩ := d
    by_cases hj : j = i
    · subst j
      by_cases hk : k = i
      · subst k
        obtain ⟨hab,had,hbd⟩ := ih i a b d (by simpa [starEvent] using h)
        exact ⟨fun h => hab (sigma_mk_injective (β := fun j : Fin n => Leaf (c j)) h),fun h => had (sigma_mk_injective (β := fun j : Fin n => Leaf (c j)) h),
          fun h => hbd (sigma_mk_injective (β := fun j : Fin n => Leaf (c j)) h)⟩
      · simp [starEvent,hk] at h
    · have h' : k ≠ i ∧ k ≠ j := by simpa [starEvent,hj] using h
      exact ⟨sigma_ne (Ne.symm hj) _ _,sigma_ne (Ne.symm h'.1) _ _,sigma_ne (Ne.symm h'.2) _ _⟩

theorem q_distinct (T : MassTree) (a b d e : Leaf T) (h : qEvent T a b d e) : D4 a b d e := by
  induction T with
  | leaf => exact False.elim h
  | node n p hp ht c ih =>
    obtain ⟨i,a⟩ := a
    obtain ⟨j,b⟩ := b
    obtain ⟨k,d⟩ := d
    obtain ⟨l,e⟩ := e
    simp only [qEvent] at h
    rcases h with ⟨hj,hk,hl,h⟩ | ⟨h,hk,hl,hs⟩ |
      ⟨h,hk,hl,hs⟩ | ⟨h,hj,hl,hs⟩ | ⟨h,hj,hk,hs⟩
    · subst j
      subst k
      subst l
      change qEvent (c i) a b d e at h
      obtain ⟨hab,had,hae,hbd,hbe,hde⟩ := ih i a b d e h
      exact ⟨fun h => hab (sigma_mk_injective (β := fun j : Fin n => Leaf (c j)) h), fun h => had (sigma_mk_injective (β := fun j : Fin n => Leaf (c j)) h),
        fun h => hae (sigma_mk_injective (β := fun j : Fin n => Leaf (c j)) h), fun h => hbd (sigma_mk_injective (β := fun j : Fin n => Leaf (c j)) h),
        fun h => hbe (sigma_mk_injective (β := fun j : Fin n => Leaf (c j)) h), fun h => hde (sigma_mk_injective (β := fun j : Fin n => Leaf (c j)) h)⟩
    · subst k
      subst l
      change starEvent (c j) b d e at hs
      obtain ⟨hbd,hbe,hde⟩ := star_distinct _ _ _ _ hs
      exact ⟨sigma_ne h _ _, sigma_ne h _ _, sigma_ne h _ _,
        fun h => hbd (sigma_mk_injective (β := fun j : Fin n => Leaf (c j)) h), fun h => hbe (sigma_mk_injective (β := fun j : Fin n => Leaf (c j)) h),
        fun h => hde (sigma_mk_injective (β := fun j : Fin n => Leaf (c j)) h)⟩
    · subst k
      subst l
      change starEvent (c i) a d e at hs
      obtain ⟨had,hae,hde⟩ := star_distinct _ _ _ _ hs
      exact ⟨sigma_ne (Ne.symm h) _ _, fun h => had (sigma_mk_injective (β := fun j : Fin n => Leaf (c j)) h),
        fun h => hae (sigma_mk_injective (β := fun j : Fin n => Leaf (c j)) h),
        sigma_ne h _ _, sigma_ne h _ _, fun h => hde (sigma_mk_injective (β := fun j : Fin n => Leaf (c j)) h)⟩
    · subst j
      subst l
      change starEvent (c i) a b e at hs
      obtain ⟨hab,hae,hbe⟩ := star_distinct _ _ _ _ hs
      exact ⟨fun h => hab (sigma_mk_injective (β := fun j : Fin n => Leaf (c j)) h), sigma_ne (Ne.symm h) _ _,
        fun h => hae (sigma_mk_injective (β := fun j : Fin n => Leaf (c j)) h), sigma_ne (Ne.symm h) _ _,
        fun h => hbe (sigma_mk_injective (β := fun j : Fin n => Leaf (c j)) h), sigma_ne h _ _⟩
    · subst j
      subst k
      change starEvent (c i) a b d at hs
      obtain ⟨hab,had,hbd⟩ := star_distinct _ _ _ _ hs
      exact ⟨fun h => hab (sigma_mk_injective (β := fun j : Fin n => Leaf (c j)) h), fun h => had (sigma_mk_injective (β := fun j : Fin n => Leaf (c j)) h),
        sigma_ne (Ne.symm h) _ _, fun h => hbd (sigma_mk_injective (β := fun j : Fin n => Leaf (c j)) h),
        sigma_ne (Ne.symm h) _ _, sigma_ne (Ne.symm h) _ _⟩

#print axioms q_distinct

/-- Rooted topological host, without weights. Unary nodes may be suppressed;
    the upper bound also holds when they are retained. -/
inductive Host : Type
  | leaf
  | node (n : ℕ) (hn : 0 < n) (child : Fin n → Host)

def Host.leaves : Host → ℕ
  | .leaf => 1
  | .node _ _ c => ∑ i, (c i).leaves

theorem Host.leaves_pos (H : Host) : 0 < H.leaves := by
  induction H with
  | leaf => exact Nat.zero_lt_one
  | node n hn c ih =>
    let i : Fin n := ⟨0,hn⟩
    change 0 < ∑ j, (c j).leaves
    exact (ih i).trans_le (Finset.single_le_sum (f := fun j => (c j).leaves) (fun j _ => Nat.zero_le _) (Finset.mem_univ i))

def Host.withMass : Host → MassTree
  | .leaf => .leaf
  | .node n hn c =>
    let N := (Host.node n hn c).leaves
    .node n (fun i => ((c i).leaves : ℝ)/(N:ℝ))
      (fun i => by have hN := (Host.node n hn c).leaves_pos; positivity)
      (by
        have hN : (N:ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (Host.node n hn c).leaves_pos)
        simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum]
        rw [show (∑ i, (c i).leaves) = N by rfl]
        exact mul_inv_cancel₀ hN)
      (fun i => (c i).withMass)

theorem Host.card_leaf (H : Host) : Fintype.card (Leaf H.withMass) = H.leaves := by
  induction H with
  | leaf =>
    change Fintype.card PUnit = 1
    simp
  | node n hn c ih =>
    change Fintype.card (Σ i : Fin n, Leaf (c i).withMass) = ∑ i, (c i).leaves
    rw [Fintype.card_sigma]
    simp_rw [ih]

theorem Host.uniform (H : Host) (l : Leaf H.withMass) :
    leafWeight H.withMass l = 1/(H.leaves : ℝ) := by
  induction H with
  | leaf =>
    change PUnit at l
    cases l
    norm_num [Host.withMass,Host.leaves,leafWeight]
    rfl
  | node n hn c ih =>
    obtain ⟨i,l⟩ := l
    change ((c i).leaves : ℝ)/((Host.node n hn c).leaves:ℝ) *
      leafWeight (c i).withMass l = _
    rw [ih]
    have hn' : ((c i).leaves:ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (c i).leaves_pos)
    field_simp


abbrev Quad (T : MassTree) := Leaf T × Leaf T × Leaf T × Leaf T

def successful (T : MassTree) : Finset (Quad T) :=
  Finset.univ.filter fun a => qEvent T a.1 a.2.1 a.2.2.1 a.2.2.2

def successfulEmbedding (T : MassTree) (a : {x // x ∈ successful T}) : Fin 4 ↪ Leaf T where
  toFun := ![a.val.1,a.val.2.1,a.val.2.2.1,a.val.2.2.2]
  inj' := by
    have h : qEvent T a.val.1 a.val.2.1 a.val.2.2.1 a.val.2.2.2 := by
      simpa [successful] using a.property
    obtain ⟨hab,had,hae,hbd,hbe,hde⟩ := q_distinct _ _ _ _ _ h
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

theorem successfulEmbedding_inj (T : MassTree) : Function.Injective (successfulEmbedding T) := by
  intro a b h
  have hh (i : Fin 4) := DFunLike.congr_fun h i
  apply Subtype.ext
  exact Prod.ext (hh 0) (Prod.ext (hh 1) (Prod.ext (hh 2) (hh 3)))

theorem successful_le_distinct (T : MassTree) :
    (successful T).card ≤ Fintype.card (Fin 4 ↪ Leaf T) := by
  classical
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ (successfulEmbedding_inj T)

theorem Host.qProb_count (H : Host) :
    qProb H.withMass = ((successful H.withMass).card : ℝ)/(H.leaves : ℝ)^4 := by
  have hn : (H.leaves : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt H.leaves_pos)
  unfold qProb successful
  rw [Finset.card_filter]
  simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have h (a b c d : Leaf H.withMass) :
      (if qEvent H.withMass a b c d then
         leafWeight H.withMass a*leafWeight H.withMass b*leafWeight H.withMass c*leafWeight H.withMass d
       else 0) =
      (if qEvent H.withMass a b c d then (1:ℝ) else 0) / (H.leaves:ℝ)^4 := by
    rw [H.uniform,H.uniform,H.uniform,H.uniform]
    by_cases h : qEvent H.withMass a b c d
    · simp [h]
      field_simp
    · simp [h]
  simp only [h,div_eq_mul_inv,← Finset.sum_mul]

/-- The probability for four ordered distinct leaves. Symmetric ordered
    sampling agrees with uniform unordered four-subsets. -/
def Host.density (H : Host) : ℝ :=
  ((successful H.withMass).card : ℝ)/Fintype.card (Fin 4 ↪ Leaf H.withMass)

theorem Host.density_le (H : Host) (hn : 4 ≤ H.leaves) :
    H.density ≤ 1/2 + 6/(H.leaves : ℝ) := by
  have Hcard : Fintype.card (Fin 4 ↪ Leaf H.withMass) = H.leaves.descFactorial 4 := by
    rw [Fintype.card_embedding_eq,Fintype.card_fin,H.card_leaf]
  have hp : (0:ℝ) < Fintype.card (Fin 4 ↪ Leaf H.withMass) := by
    rw [Hcard]
    exact_mod_cast (Nat.descFactorial_pos.mpr hn)
  have he : distinctFraction H.leaves =
      (Fintype.card (Fin 4 ↪ Leaf H.withMass) : ℝ)/(H.leaves : ℝ)^4 := by
    rw [distinctFraction_eq _ hn,Hcard,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin]
  apply density_upper_with_correction H.withMass hn
  · unfold Host.density; positivity
  · exact (div_le_one hp).mpr (by exact_mod_cast successful_le_distinct H.withMass)
  · rw [he, Host.density, ← q_semantics, H.qProb_count]
    have hn' : (H.leaves:ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt H.leaves_pos)
    field_simp [ne_of_gt hp]

#print axioms Host.density_le

def hostStar (n : ℕ) (hn : 0 < n) : Host := .node n hn (fun _ => .leaf)

@[simp] theorem hostStar_leaves (n : ℕ) (hn : 0 < n) :
    (hostStar n hn).leaves = n := by simp [hostStar,Host.leaves]

theorem hostStar_mass (n : ℕ) (hn : 0 < n) :
    (hostStar n hn).withMass = star n hn := by
  have hh : (Host.node n hn (fun _ => .leaf)).leaves = n := hostStar_leaves n hn
  simp [hostStar,Host.withMass,star,Host.leaves] 

def hostTwoStars (n : ℕ) (hn : 0 < n) : Host :=
  .node 2 (by decide) (fun _ => hostStar n hn)

@[simp] theorem hostTwoStars_leaves (n : ℕ) (hn : 0 < n) :
    (hostTwoStars n hn).leaves = 2*n := by
  simp [hostTwoStars,Host.leaves,two_mul]

theorem hostTwoStars_mass (n : ℕ) (hn : 0 < n) :
    (hostTwoStars n hn).withMass = twoStars n hn := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
  have he : (Host.node 2 (by decide) (fun _ => hostStar n hn)).leaves = 2*n := hostTwoStars_leaves n hn
  simp only [hostTwoStars,Host.withMass,hostStar_leaves,he,Nat.cast_mul,Nat.cast_ofNat,hostStar_mass,twoStars]
  congr 1
  funext _
  field_simp

theorem Host.qProb_le_density (H : Host) (hn : 4 ≤ H.leaves) :
    qProb H.withMass ≤ H.density := by
  classical
  rw [H.qProb_count,Host.density]
  have Hcard : Fintype.card (Fin 4 ↪ Leaf H.withMass) = H.leaves.descFactorial 4 := by
    rw [Fintype.card_embedding_eq,Fintype.card_fin,H.card_leaf]
  have hp : (0:ℝ) < Fintype.card (Fin 4 ↪ Leaf H.withMass) := by
    rw [Hcard]
    exact_mod_cast (Nat.descFactorial_pos.mpr hn)
  apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) hp
  have hh := Fintype.card_le_of_injective (fun f : Fin 4 ↪ Leaf H.withMass => (f : Fin 4 → Leaf H.withMass))
    (fun a b h => DFunLike.ext' h)
  simpa [Fintype.card_fun,H.card_leaf] using (show (Fintype.card (Fin 4 ↪ Leaf H.withMass) : ℝ) ≤
    Fintype.card (Fin 4 → Leaf H.withMass) by exact_mod_cast hh)

theorem tail_lower (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ H : Host, max 4 N ≤ H.leaves ∧ 1/2-ε < H.density := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max (max 4 N : ℝ) (3/(2*ε)))
  have hnN : max 4 N < n := by
    have hh := (le_max_left (max 4 N : ℝ) (3/(2*ε))).trans_lt hn
    exact_mod_cast hh
  have hn0 : 0 < n := by omega
  let H := hostTwoStars n hn0
  have hN : max 4 N ≤ H.leaves := by
    simp only [H,hostTwoStars_leaves]
    omega
  have h4 : 4 ≤ H.leaves := (le_max_left _ _).trans hN
  refine ⟨H,hN,(?_ : 1/2-ε < qProb H.withMass).trans_le (H.qProb_le_density h4)⟩
  rw [q_semantics]
  simp only [H,hostTwoStars_mass,twoStars_q]
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn0
  have hf : 3/(n:ℝ) < 2*ε := by
    apply (div_lt_iff₀ hn').mpr
    have he := (div_lt_iff₀ (show 0 < 2*ε by positivity)).mp
      ((le_max_right (max 4 N : ℝ) _).trans_lt hn)
    linarith
  have hpos : (0:ℝ) ≤ 2/(n:ℝ)^2 := by positivity
  linarith

theorem tail_upper (ε : ℝ) (hε : 0 < ε) :
    ∃ N ≥ 4, ∀ H : Host, N ≤ H.leaves → H.density ≤ 1/2+ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (6/ε)
  refine ⟨max 4 n, le_max_left _ _, ?_⟩
  intro H hH
  have h4 : 4 ≤ H.leaves := (le_max_left _ _).trans hH
  have hp : 0 < (H.leaves:ℝ) := by exact_mod_cast H.leaves_pos
  have hing : (n:ℝ) ≤ H.leaves := by exact_mod_cast ((le_max_right 4 n).trans hH)
  have hnum : 6/(H.leaves:ℝ) ≤ ε := (div_le_iff₀ hp).mpr
    (by have hh := (div_lt_iff₀ hε).mp (hn.trans_le hing); linarith)
  exact (H.density_le h4).trans (by linarith)

/-- Exact unrestricted asymptotic inducibility, expressed as matching tail
    upper bounds and witnesses on arbitrarily large rooted hosts. -/
theorem unrestricted_half :
    (∀ ε : ℝ, 0 < ε → ∃ N ≥ 4, ∀ H : Host, N ≤ H.leaves → H.density ≤ 1/2+ε) ∧
    (∀ (N : ℕ) (ε : ℝ), 0 < ε → ∃ H : Host, max 4 N ≤ H.leaves ∧ 1/2-ε < H.density) :=
  ⟨tail_upper,tail_lower⟩

#print axioms unrestricted_half

theorem star_swap12 (T : MassTree) (a b d : Leaf T) :
    starEvent T a b d ↔ starEvent T b a d := by
  induction T with
  | leaf => exact Iff.rfl
  | node n p hp ht c ih =>
    obtain ⟨i,a⟩ := a
    obtain ⟨j,b⟩ := b
    obtain ⟨k,d⟩ := d
    by_cases hj : j = i
    · subst j
      by_cases hk : k = i
      · subst k
        simpa [starEvent] using ih i a b d
      · simp [starEvent,hk]
    · simp [starEvent,hj,Ne.symm hj,and_comm]

theorem star_swap23 (T : MassTree) (a b d : Leaf T) :
    starEvent T a b d ↔ starEvent T a d b := by
  induction T with
  | leaf => exact Iff.rfl
  | node n p hp ht c ih =>
    obtain ⟨i,a⟩ := a
    obtain ⟨j,b⟩ := b
    obtain ⟨k,d⟩ := d
    by_cases hj : j = i
    · subst j
      by_cases hk : k = i
      · subst k
        simpa [starEvent] using ih i a b d
      · simp [starEvent,hk]
    · by_cases hk : k = i
      · subst k
        simp [starEvent,hj]
      · simp [starEvent,hj,hk,ne_comm]


set_option maxHeartbeats 1200000 in
theorem q_swap12 (T : MassTree) (a b d e : Leaf T) :
    qEvent T a b d e ↔ qEvent T b a d e := by
  induction T with
  | leaf => exact Iff.rfl
  | node n p hp ht c ih =>
    obtain ⟨i,a⟩ := a
    obtain ⟨j,b⟩ := b
    obtain ⟨k,d⟩ := d
    obtain ⟨l,e⟩ := e
    by_cases hj : j = i <;> by_cases hk : k = i <;> by_cases hl : l = i <;>
      by_cases hkj : k = j <;> by_cases hlj : l = j <;> by_cases hlk : l = k <;>
      subst_vars <;> simp_all [qEvent,star_swap12,star_swap23,Ne.symm]

set_option maxHeartbeats 1200000 in
theorem q_swap23 (T : MassTree) (a b d e : Leaf T) :
    qEvent T a b d e ↔ qEvent T a d b e := by
  induction T with
  | leaf => exact Iff.rfl
  | node n p hp ht c ih =>
    obtain ⟨i,a⟩ := a
    obtain ⟨j,b⟩ := b
    obtain ⟨k,d⟩ := d
    obtain ⟨l,e⟩ := e
    by_cases hj : j = i <;> by_cases hk : k = i <;> by_cases hl : l = i <;>
      by_cases hkj : k = j <;> by_cases hlj : l = j <;> by_cases hlk : l = k <;>
      subst_vars <;> simp_all [qEvent,star_swap12,star_swap23,Ne.symm]

set_option maxHeartbeats 1200000 in
theorem q_swap34 (T : MassTree) (a b d e : Leaf T) :
    qEvent T a b d e ↔ qEvent T a b e d := by
  induction T with
  | leaf => exact Iff.rfl
  | node n p hp ht c ih =>
    obtain ⟨i,a⟩ := a
    obtain ⟨j,b⟩ := b
    obtain ⟨k,d⟩ := d
    obtain ⟨l,e⟩ := e
    by_cases hj : j = i <;> by_cases hk : k = i <;> by_cases hl : l = i <;>
      by_cases hkj : k = j <;> by_cases hlj : l = j <;> by_cases hlk : l = k <;>
      subst_vars <;> simp_all [qEvent,star_swap12,star_swap23,Ne.symm]


def slots (T : MassTree) (w : Fin 4 → Leaf T) : Prop := qEvent T (w 0) (w 1) (w 2) (w 3)

theorem slots_invariant (T : MassTree) (σ : Equiv.Perm (Fin 4)) (w : Fin 4 → Leaf T) :
    slots T (w ∘ σ) ↔ slots T w := by
  let S : Set (Equiv.Perm (Fin 4)) := Set.range fun i : Fin 3 => Equiv.swap i.castSucc i.succ
  have hσ : σ ∈ Submonoid.closure S := by
    change σ ∈ Submonoid.closure (Set.range fun i : Fin 3 => Equiv.swap i.castSucc i.succ)
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]
    trivial
  have hh : ∀ w : Fin 4 → Leaf T, slots T (w ∘ σ) ↔ slots T w := by
    refine Submonoid.closure_induction (motive := fun (e : Equiv.Perm (Fin 4)) _ =>
      ∀ w : Fin 4 → Leaf T, slots T (w ∘ e) ↔ slots T w) ?_ ?_ ?_ hσ
    · rintro e ⟨i,rfl⟩ w
      fin_cases i
      · change slots T (w ∘ Equiv.swap (0:Fin 4) 1) ↔ slots T w
        simp only [slots,Function.comp_apply]
        rw [show (Equiv.swap (0:Fin 4) 1) 0 = 1 by decide, show (Equiv.swap (0:Fin 4) 1) 1 = 0 by decide, show (Equiv.swap (0:Fin 4) 1) 2 = 2 by decide, show (Equiv.swap (0:Fin 4) 1) 3 = 3 by decide]
        exact (q_swap12 T _ _ _ _).symm
      · change slots T (w ∘ Equiv.swap (1:Fin 4) 2) ↔ slots T w
        simp only [slots,Function.comp_apply]
        rw [show (Equiv.swap (1:Fin 4) 2) 0 = 0 by decide, show (Equiv.swap (1:Fin 4) 2) 1 = 2 by decide, show (Equiv.swap (1:Fin 4) 2) 2 = 1 by decide, show (Equiv.swap (1:Fin 4) 2) 3 = 3 by decide]
        exact (q_swap23 T _ _ _ _).symm
      · change slots T (w ∘ Equiv.swap (2:Fin 4) 3) ↔ slots T w
        simp only [slots,Function.comp_apply]
        rw [show (Equiv.swap (2:Fin 4) 3) 0 = 0 by decide, show (Equiv.swap (2:Fin 4) 3) 1 = 1 by decide, show (Equiv.swap (2:Fin 4) 3) 2 = 3 by decide, show (Equiv.swap (2:Fin 4) 3) 3 = 2 by decide]
        exact (q_swap34 T _ _ _ _).symm
    · intro w
      rfl
    · intro a b _ _ ha hb w
      exact (hb (w ∘ a)).trans (ha w)
  exact hh w

#print axioms slots_invariant

/-- The event depends only on the four-element subset, not the chosen ordering. -/
theorem slots_of_equal_image (T : MassTree) (a b : Fin 4 ↪ Leaf T)
    (h : Set.range a = Set.range b) : slots T b ↔ slots T a := by
  let A := Equiv.ofInjective a a.injective
  let B := Equiv.ofInjective b b.injective
  let σ : Equiv.Perm (Fin 4) := B.trans ((Set.equivOfEq h.symm).trans A.symm)
  have he (x : Fin 4) : a (σ x) = b x := by
    have hh := A.apply_symm_apply ((Set.equivOfEq h.symm) (B x))
    exact congrArg Subtype.val hh
  have he' : (a : Fin 4 → Leaf T) ∘ σ = b := funext he
  rw [← he']
  exact slots_invariant T σ a

#print axioms slots_of_equal_image
end
end KiwiLean.Wave4_3.Bridge
