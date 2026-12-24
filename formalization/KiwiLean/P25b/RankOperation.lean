import KiwiLean.P25b.RankUnits

/-! R408 §4. Finite normalization of operations, with the parent
coordinates prescribed. Pick the child units jointly, retaining both
the finite operation palette and the record bounds on every branch. -/
noncomputable section
namespace KiwiLean.P25b.Normalize
open Finset
open scoped Classical
set_option autoImplicit false

variable {M U O I : Type*} [Monoid M] [Group U]

structure Ready (A : ℕ → Finset M) (n : ℕ) (x : ℕ → M) : Prop where
  fits : Fits A n x
  factors : Factors A n x

variable {φ : U →* M} {R : Scale M} {A : ℕ → Finset M} {n : ℕ}

theorem start (norm : Normalizes φ R.good n A) : Ready A n (fun _ => 1) :=
  ⟨norm.1,fun i _ ij jn => ⟨1,norm.1 i (ij.trans jn),(one_mul _).symm⟩⟩

theorem Ready.advance {x : ℕ → M} (h : Ready A n x) (norm : Normalizes φ R.good n A)
    {e : M} (he : Fits A n (fun i => x i * e)) : Ready A n (R.step x e) := by
  constructor
  · intro i hi
    rw [Scale.step]
    split
    · exact he i hi
    exact norm.1 _ hi
  intro i j ij jn
  have fit : R.step x e i ∈ A i := by
    rw [Scale.step]
    split
    · exact he i (ij.trans jn)
    exact norm.1 i (ij.trans jn)
  by_cases k : R.keep x e j
  · have l : R.keep x e i := fun t le => k t (le.trans ij.le)
    obtain ⟨d,hd,eq⟩ := h.factors i j ij jn
    exact ⟨d,hd,by rw [Scale.step,Scale.step,ite_eq_left k,ite_eq_left l,eq,mul_assoc]⟩
  exact ⟨_,fit,by rw [show R.step x e j = 1 from ite_eq_right k,mul_one]⟩

/-- Input changes at a node. The fixed finite set I indexes the children. -/
structure Inputs (φ : U →* M) (O I : Type*) where
  edge : O → I → M
  change : O → (I → U) → O
  comp : ∀ o w v, change (change o w) v = change o (w*v)
  move : ∀ o w i, edge (change o w) i = edge o i * φ (w i)

namespace Inputs
variable (B : Inputs φ O I)

/-- A finite family of parent instructions and normalized records
determines finitely many possible new operations. -/
theorem finite_updates [Finite I] (T : Finset O) (A : ℕ → Finset M) (n : ℕ) :
    ∃ P : Finset O, ∀ o, (∃ w, B.change o w ∈ T) →
      ∀ x : ℕ → M, Fits A n x → ∀ u, (∀ a, Fits A n (fun i => x i * B.edge (B.change o u) a)) →
        ∃ v, B.change o v ∈ P ∧ ∀ a, Fits A n (fun i => x i * B.edge (B.change o v) a) := by
  let V := ∀ i : Fin n, ↥(A i)
  let K := ↥T × V
  let f (k : K) (v : I → U) := B.change k.1.val v
  let test (k : K) (v : I → U) :=
    ∀ a, ∀ i : Fin n, (k.2 i).val * B.edge (f k v) a ∈ A i
  obtain ⟨P,hP⟩ := finite_choices f test
  refine ⟨P,?_⟩
  rintro o ⟨w,hw⟩ x hx u hu
  let k : K := (⟨_,hw⟩,fun i => ⟨_,hx i i.isLt⟩)
  have possible : test k (w⁻¹*u) := by
    intro a i
    change x i * B.edge (B.change (B.change o w) (w⁻¹*u)) a ∈ _
    rw [B.comp,mul_inv_cancel_left]
    exact hu a i i.isLt
  obtain ⟨v,hv,mem⟩ := hP k ⟨_,possible⟩
  refine ⟨w*v,?_⟩
  rw [← B.comp]
  exact ⟨mem,fun a i hi => hv a ⟨i,hi⟩⟩

theorem local_step [Finite I] (T : Finset O) (norm : Normalizes φ R.good n A) :
    ∃ P : Finset O, ∀ o, (∃ w, B.change o w ∈ T) →
      ∀ x : ℕ → M, Ready A n x → (∀ a i, i < n → R.good (x i * B.edge o a)) →
      ∃ v, B.change o v ∈ P ∧ ∀ a, Ready A n (R.step x (B.edge (B.change o v) a)) := by
  obtain ⟨P,hP⟩ := B.finite_updates T A n
  refine ⟨P,?_⟩
  intro o orbit x ready good
  have child (a : I) : ∃ u, Fits A n (fun i => x i * (B.edge o a * φ u)) := by
    have facts : Factors A n (fun i => x i * B.edge o a) := by
      intro i j ij jn
      obtain ⟨d,hd,eq⟩ := ready.factors i j ij jn
      exact ⟨d,hd,by simp only [eq,mul_assoc]⟩
    obtain ⟨u,hu⟩ := norm.2 _ (good a) facts
    exact ⟨u,fun i hi => by simpa only [mul_assoc] using hu i hi⟩
  choose u hu using child
  obtain ⟨v,hv,all⟩ := hP o orbit x ready.fits u (fun a => by rw [B.move]; exact hu a)
  exact ⟨v,hv,fun a => ready.advance norm (all a)⟩

#print axioms local_step
end Inputs
end KiwiLean.P25b.Normalize
