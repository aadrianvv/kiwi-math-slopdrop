import KiwiLean.P25b.RankRecords

/-! R408 §4. Normalize all active rank records with a single unit at
the new endpoint. Earlier records factor through later records by
multipliers drawn from the earlier palettes. Thus normalizing a further
record subject to all previous choices is a finite family of problems. -/
noncomputable section
namespace KiwiLean.P25b.Normalize
open Finset
open scoped Classical
set_option autoImplicit false

variable {M U : Type*} [Monoid M] [Group U]

omit [Monoid M] in
/-- Choose multipliers uniformly over a finite set of constraints. -/
theorem finite_choices {K V : Type*} [Finite K] [Nonempty V] (f : K → V → M)
    (test : K → V → Prop) :
    ∃ B : Finset M, ∀ k, (∃ v, test k v) → ∃ v, test k v ∧ f k v ∈ B := by
  let _ := Fintype.ofFinite K
  choose v hv using (show ∀ k, ∃ v, (∃ w, test k w) → test k v from by
    intro k
    by_cases h : ∃ w, test k w
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    exact ⟨Classical.arbitrary V,fun h' => (h h').elim⟩)
  exact ⟨univ.image (fun k => f k (v k)),fun k ex =>
    ⟨v k,hv k ex,mem_image_of_mem _ (mem_univ k)⟩⟩

def Fits (A : ℕ → Finset M) (n : ℕ) (x : ℕ → M) :=
  ∀ i, i < n → x i ∈ A i

def Factors (A : ℕ → Finset M) (n : ℕ) (x : ℕ → M) :=
  ∀ i j, i < j → j < n → ∃ d ∈ A i, x i = d * x j

def Normalizes (φ : U →* M) (good : M → Prop) (n : ℕ) (A : ℕ → Finset M) :=
  (∀ i, i < n → 1 ∈ A i) ∧
  ∀ x : ℕ → M, (∀ i, i < n → good (x i)) → Factors A n x →
    ∃ u : U, Fits A n (fun i => x i * φ u)

theorem simultaneous (φ : U →* M) (good : M → Prop) (T : Finset M)
    (orbits : ∀ x, good x → ∃ u, x * φ u ∈ T) (n : ℕ) :
    ∃ A, Normalizes φ good n A := by
  induction n with
  | zero =>
    exact ⟨fun _ => ∅,fun _ h => by omega,fun _ _ _ => ⟨1,fun _ h => by omega⟩⟩
  | succ n ih =>
    obtain ⟨A,one,norm⟩ := ih
    let V := ∀ i : Fin n, ↥(A i)
    let K := ↥T × V × V
    let value (k : K) (v : U) := k.1.val * φ v
    let test (k : K) (v : U) := ∀ i : Fin n, (k.2.1 i).val * value k v = (k.2.2 i).val
    obtain ⟨B,hB⟩ := finite_choices value test
    let P (i : ℕ) := if i < n then A i else insert 1 B
    refine ⟨P,?_,?_⟩
    · intro i _
      unfold P
      split
      · exact one i (by assumption)
      exact mem_insert_self ..
    intro x gx fact
    have old : Factors A n x := by
      intro i j ij jn
      have h := fact i j ij (by omega)
      rwa [show P i = A i from ite_eq_left (by omega)] at h
    obtain ⟨u,hu⟩ := norm x (fun i hi => gx _ (by omega)) old
    have dm : ∀ i : Fin n, ∃ d : ↥(A i), x i = d.val * x n := by
      intro i
      obtain ⟨d,hd,e⟩ := fact i n i.isLt (by omega)
      rw [show P i = A i from ite_eq_left i.isLt] at hd
      exact ⟨⟨d,hd⟩,e⟩
    choose d hd using dm
    obtain ⟨w,hw⟩ := orbits (x n) (gx n (by omega))
    let k : K := (⟨_,hw⟩,d,fun i => ⟨_,hu i i.isLt⟩)
    have possible : test k (w⁻¹*u) := by
      intro i
      change (d i).val * (x n * φ w * φ (w⁻¹*u)) = x i * φ u
      rw [mul_assoc, ← map_mul, mul_inv_cancel_left, ← mul_assoc, ← hd]
    obtain ⟨v,hv,mem⟩ := hB k ⟨_,possible⟩
    refine ⟨w*v,?_⟩
    intro i hi
    change x i * φ (w*v) ∈ P i
    rw [map_mul,← mul_assoc]
    rcases (show i ≤ n by omega).eq_or_lt with rfl|lt
    · rw [show P i = insert 1 B from ite_eq_right (by omega)]
      exact mem_insert_of_mem mem
    rw [show P i = A i from ite_eq_left lt]
    have eq : (d ⟨i,lt⟩).val * (x n * φ w * φ v) = x i * φ u := hv ⟨i,lt⟩
    rw [← mul_assoc,← mul_assoc,← hd] at eq
    rw [eq]
    exact hu i lt

#print axioms simultaneous
end KiwiLean.P25b.Normalize
