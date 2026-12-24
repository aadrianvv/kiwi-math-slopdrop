import KiwiLean.R412.MarginTrial

/-!
# R412: the executable center comparison for rational distance tables

Each query scans just the supplied list. The maximization proof uses
a real pseudometric only to bridge the finite trial count. The output
runner has no dependence on that pseudometric or any source of
classical choices.
-/

set_option autoImplicit false
open Finset
namespace KiwiLean.R412.Shifts.Exact

variable {X : Type*} {M : ℕ}

def peak (f : X → ℚ) (x : X) : List X → X
  | [] => x
  | y :: l =>
    let z := peak f x l
    if f z ≤ f y then y else z

lemma peak_max (f : X → ℚ) (x : X) {l : List X} {y : X} (hy : y ∈ l) :
    f y ≤ f (peak f x l) := by
  induction l with
  | nil => simp at hy
  | cons z l ih =>
    simp only [peak]
    rcases List.mem_cons.mp hy with rfl|hy
    · split <;> first | exact le_rfl | exact le_of_not_ge (by assumption)
    · split
      · exact (ih hy).trans (by assumption)
      exact ih hy

def scoreQ (d : X → X → ℚ) (p : ℚ) (u : Trial X M) (x b : X) :=
  p * (↑(M+4 - Nat.log 2 (u b).val) : ℚ) - d x b

def best (d : X → X → ℚ) (p : ℚ) (v : List X) (u : Trial X M) (x : X) :=
  peak (scoreQ d p u x) x v

def Scores (d : X → X → ℚ) (D : PseudoMetricSpace X) :=
  ∀ x y, (d x y : ℝ) = pdist D x y

variable {d : X → X → ℚ} {D : PseudoMetricSpace X} {p : ℚ} {v : List X} {u : Trial X M}

lemma scoreQ_eq (H : Scores d D) (p : ℚ) (u : Trial X M) (x b : X) :
    (scoreQ d p u x b : ℝ) = score D p u x b := by
  simp [scoreQ,score,level,H _ _]

lemma best_max (H : Scores d D) (hv : ∀ x, x ∈ v) (p : ℚ) (u : Trial X M) (x b : X) :
    score D p u x b ≤ score D p u x (best d p v u x) := by
  rw [← scoreQ_eq H,← scoreQ_eq H]
  exact_mod_cast peak_max (scoreQ d p u x) x (hv b)

lemma best_distance (H : Scores d D) (hv : ∀ x, x ∈ v) (hp : 0 ≤ (p:ℝ))
    (h : valid u) (x : X) : pdist D x (best d p v u x) ≤ (p:ℝ)*M := by
  have hw := best_max H hv p u x x
  have hl : (level (u (best d p v u x)) : ℝ) ≤ M := by exact_mod_cast level_le h _
  unfold score at hw
  rw [pdist_zero] at hw
  linarith [mul_nonneg hp (Nat.cast_nonneg (α := ℝ) (level (u x))),
    mul_le_mul_of_nonneg_left hl hp]

lemma lead_const (H : Scores d D) (hv : ∀ x, x ∈ v) (hp : 0 ≤ (p:ℝ)) {x : X}
    (h : lead D p u x) {y : X} (hy : pdist D x y ≤ p) :
    best d p v u y = best d p v u x := by
  obtain ⟨b,hb⟩ := h
  have hh (z : X) (hz : pdist D x z ≤ p) : best d p v u z = b := by
    by_contra hn
    have hc := hb _ hn
    have hw := best_max H hv p u z b
    have ht := pdist_tri D z x b
    rw [pdist_sym D z x] at ht
    unfold score at hc hw
    linarith [pdist_tri D x z (best d p v u z)]
  exact (hh y hy).trans (hh x (by rw [pdist_zero]; exact hp)).symm

variable [Fintype X]

open scoped Classical in
lemma best_near (H : Scores d D) (hv : ∀ x, x ∈ v) (p : ℚ) (u : Trial X M) (x : X) :
    (univ.filter fun y => pdist D x y ≤ p).image (best d p v u) ⊆ near D p u x := by
  intro b hb
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  have hd := (mem_filter.mp hy).2
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro c
  have hw := best_max H hv p u y c
  have ht := pdist_tri D y x c
  rw [pdist_sym D y x] at ht
  unfold score at hw ⊢
  linarith [pdist_tri D x y (best d p v u y)]

#print axioms lead_const
#print axioms best_near
end KiwiLean.R412.Shifts.Exact
