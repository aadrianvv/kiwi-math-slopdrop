import KiwiLean.R412.LPArithmetic
import KiwiLean.R412.RationalRanges

/-!
# R412: arithmetic on a common rational grid

A denominator and a magnitude bound are tracked separately. Sums
and comparisons do not increase the denominator. This is important
at a level boundary: repeated calls to a general rational subtraction
bound would give spurious exponential bit growth.
-/

set_option autoImplicit false
open Finset
namespace KiwiLean.R412.Bump.Exact
open Adaptive Adaptive.Rescale

def MeshRat (d b : ℕ) (x : ℚ) := Clears d x ∧ |x| ≤ (2:ℚ)^b

namespace MeshRat
variable {X : Type*} {d e a b n : ℕ} {x y : ℚ} {S : Finset X} {f : X → ℚ}

theorem short (hx : MeshRat d a x) (hd : 0 < d) (hb : d ≤ 2^b) : Short (b+a) x := by
  obtain ⟨z,hz⟩ := hx.1
  exact Short.combine ((ExactLP.denominator_of_int hd hz).trans hb) hx.2

theorem clear (S : Finset X) (f : X → ℚ) (hf : ∀ i ∈ S, Short a (f i)) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 2^(a*S.card) ∧ ∀ i ∈ S, MeshRat d a (f i) := by
  refine ⟨∏ i ∈ S, (f i).den,prod_pos (fun i _ => (f i).den_pos),?_,?_⟩
  · rw [pow_mul]
    simpa using prod_le_prod (s := S) (f := fun i => (f i).den)
      (g := fun _ => 2^a) (fun i hi => (hf i hi).1)
  exact fun i hi => ⟨Clears.bump ⟨_,Rat.mul_den_eq_num _⟩ (dvd_prod_of_mem _ hi),
    (hf i hi).bound⟩

lemma zero : MeshRat d a 0 := ⟨Clears.zero d,by simp⟩

lemma mono (hx : MeshRat d a x) (h : a ≤ b) : MeshRat d b x :=
  ⟨hx.1,hx.2.trans (pow_le_pow_right₀ (by norm_num) h)⟩

lemma widen (hx : MeshRat d a x) (h : d ∣ e) : MeshRat e a x :=
  ⟨hx.1.bump h,hx.2⟩

lemma twice (hx : MeshRat d a x) : MeshRat (d*d) a x := hx.widen (dvd_mul_right ..)

lemma add (hx : MeshRat d a x) (hy : MeshRat d a y) : MeshRat d (a+1) (x+y) := by
  refine ⟨hx.1.add hy.1,(abs_add_le ..).trans ?_⟩
  rw [pow_succ,mul_two]
  exact add_le_add hx.2 hy.2

lemma sub (hx : MeshRat d a x) (hy : MeshRat d a y) : MeshRat d (a+1) (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add ⟨hy.1.neg,by rw [abs_neg]; exact hy.2⟩

lemma mul (hx : MeshRat d a x) (hy : MeshRat e b y) : MeshRat (d*e) (a+b) (x*y) := by
  refine ⟨hx.1.mul hy.1,?_⟩
  rw [abs_mul,pow_add]
  exact mul_le_mul hx.2 hy.2 (abs_nonneg _) (by positivity)

lemma absolute (hx : MeshRat d a x) : MeshRat d a |x| := by
  rcases abs_choice x with h|h
  · rwa [h]
  rw [h]
  exact ⟨hx.1.neg,by rw [abs_neg]; exact hx.2⟩

lemma smaller (hx : MeshRat d a x) (hy : MeshRat d a y) : MeshRat d a (min x y) := by
  rcases le_total x y with h|h
  · rwa [min_eq_left h]
  rwa [min_eq_right h]

lemma inf (h : S.Nonempty) (hf : ∀ i ∈ S, MeshRat d a (f i)) : MeshRat d a (S.inf' h f) := by
  obtain ⟨i,hi,he⟩ := S.exists_mem_eq_inf' h f
  rw [he]
  exact hf i hi

lemma sup (h : S.Nonempty) (hf : ∀ i ∈ S, MeshRat d a (f i)) : MeshRat d a (S.sup' h f) := by
  obtain ⟨i,hi,he⟩ := S.exists_mem_eq_sup' h f
  rw [he]
  exact hf i hi

lemma sum (h : S.card ≤ n) (hf : ∀ i ∈ S, MeshRat d a (f i)) :
    MeshRat d (a+n) (∑ i ∈ S, f i) := by
  refine ⟨Clears.sum S (fun i hi => (hf i hi).1),(abs_sum_le_sum_abs ..).trans ?_⟩
  refine (sum_le_sum (fun i hi => (hf i hi).2)).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_comm,pow_add]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h.trans Nat.lt_two_pow_self.le) (by positivity)

end MeshRat
#print axioms MeshRat.clear
#print axioms MeshRat.sum
end KiwiLean.R412.Bump.Exact
