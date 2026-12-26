import Mathlib.MeasureTheory.Measure.Real

/-! A finite stopped walk is a word in the up/down alphabet. For
concatenation, count arrivals rather than visits. In particular,
arrivals at the initial position are genuine returns. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter MeasureTheory
open scoped Topology

abbrev Word := List Bool

def step (b : Bool) : ℤ := if b then 1 else -1

def tip : Word → ℤ
  | [] => 0
  | b::w => step b + tip w

@[simp] lemma tip_nil : tip [] = 0 := rfl
@[simp] lemma tip_cons (b : Bool) (w : Word) : tip (b::w) = step b + tip w := rfl
@[simp] lemma tip_append (u v : Word) : tip (u++v) = tip u + tip v := by
  induction u with
  | nil => simp
  | cons b u ih => simp [ih,add_assoc]

def shifted (S : Set ℤ) (a : ℤ) : Set ℤ := {z | a+z ∈ S}

@[simp] lemma shifted_zero (S : Set ℤ) : shifted S 0 = S := by ext;simp [shifted]
@[simp] lemma shifted_shifted (S : Set ℤ) (a b : ℤ) :
    shifted (shifted S a) b = shifted S (a+b) := by ext;simp [shifted,add_assoc]

@[simp] lemma shifted_singleton (z a : ℤ) : shifted {z} a = {z-a} := by
  ext b
  simp only [shifted,mem_ofPred_eq,mem_singleton_iff]
  omega

open Classical in
def arrivals : Word → Set ℤ → ℕ
  | [],_ => 0
  | b::w,S => (if step b ∈ S then 1 else 0) + arrivals w (shifted S (step b))

def localCount (w : Word) (z : ℤ) := arrivals w {z}

@[simp] lemma arrivals_nil (S : Set ℤ) : arrivals [] S = 0 := rfl
@[simp] lemma arrivals_cons (b : Bool) (w : Word) (S : Set ℤ) [Decidable (step b ∈ S)] :
    arrivals (b::w) S = (if step b ∈ S then 1 else 0) + arrivals w (shifted S (step b)) := by
  simp [arrivals]

@[simp] lemma arrivals_append (u v : Word) (S : Set ℤ) :
    arrivals (u++v) S = arrivals u S + arrivals v (shifted S (tip u)) := by
  classical
  induction u generalizing S with
  | nil => simp
  | cons b u ih => simp [ih,add_assoc]

@[simp] lemma localCount_append (u v : Word) (z : ℤ) :
    localCount (u++v) z = localCount u z + localCount v (z-tip u) := by
  simp [localCount]

lemma arrivals_snoc (w : Word) (b : Bool) (S : Set ℤ)
    [Decidable (tip (w++[b]) ∈ S)] :
    arrivals (w++[b]) S = arrivals w S + if tip (w++[b]) ∈ S then 1 else 0 := by
  classical
  by_cases q : tip w + step b ∈ S <;> simp [shifted,q]

lemma arrivals_last {w : Word} {S : Set ℤ} (h : w ≠ []) (p : tip w ∈ S) :
    0 < arrivals w S := by
  classical
  induction w using List.reverseRecOn with
  | nil => contradiction
  | append_singleton w b _ =>
    rw [arrivals_snoc,ite_eq_left p]
    exact Nat.succ_pos _

lemma arrivals_pair (w : Word) {a b : ℤ} (ne : a ≠ b) :
    arrivals w {a,b} = localCount w a + localCount w b := by
  classical
  unfold localCount
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w j ih =>
    rw [arrivals_snoc,arrivals_snoc,arrivals_snoc,ih]
    simp only [mem_insert_iff,mem_singleton_iff]
    split_ifs <;> grind

def Stop (A : Set Word) : Prop := ∀ u v : Word, u ∈ A → u++v ∈ A → v = []

lemma Stop.subset {A B : Set Word} (h : Stop A) (q : B ⊆ A) : Stop B :=
  fun _ _ a b => h _ _ (q a) (q b)

def Tick (S : Set ℤ) (k : ℕ) : Set Word :=
  {w | arrivals w S = k ∧ (w = [] ∨ tip w ∈ S)}

lemma tick_stop (S : Set ℤ) (k : ℕ) : Stop (Tick S k) := by
  intro u v a b
  by_contra e
  have P : tip v ∈ shifted S (tip u) := by
    change tip u + tip v ∈ S
    rw [←tip_append]
    exact b.2.resolve_left (by simp [e])
  have B := b.1
  rw [arrivals_append,a.1] at B
  have := arrivals_last e P
  omega

lemma tick_split {S : Set ℤ} {k : ℕ} {w : Word} (h : k ≤ arrivals w S) :
    ∃ u ∈ Tick S k, ∃ v, u++v = w := by
  classical
  induction w using List.reverseRecOn with
  | nil =>
    rw [arrivals_nil] at h
    exact ⟨[],⟨by simp [Nat.eq_zero_of_le_zero h],Or.inl rfl⟩,[],rfl⟩
  | append_singleton w b ih =>
    by_cases q : k ≤ arrivals w S
    · obtain ⟨u,hu,v,rfl⟩ := ih q
      exact ⟨u,hu,v++[b],by simp⟩
    refine ⟨w++[b],?_,[],by simp⟩
    rw [arrivals_snoc] at h
    split at h
    · exact ⟨by rw [arrivals_snoc,ite_eq_left (by assumption)];omega,Or.inr (by assumption)⟩
    omega

end KiwiLean.S0009
