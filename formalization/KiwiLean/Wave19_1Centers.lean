module

public import KiwiLean.Wave19_1

@[expose] public section
namespace KiwiLean.Wave19_1
noncomputable section
open Finset
open scoped Classical

variable {H : Type*} [Group H]

def translate (g : H) (A : Finset H) := A.map (Equiv.mulLeft g).toEmbedding

@[simp] theorem mem_translate {g i : H} {A : Finset H} : i ∈ translate g A ↔ g⁻¹*i ∈ A := by
  simp [translate]

private theorem translate_mul (g k : H) (A : Finset H) :
    translate g (translate k A) = translate (g*k) A := by
  ext i
  simp [mul_assoc]

def pick (A : Finset H) : H :=
  if 1 ∈ A then 1 else if h : A.Nonempty then h.choose else 1

private theorem pick_mem {A : Finset H} (h : A.Nonempty) : pick A ∈ A := by
  unfold pick
  split_ifs with h₁
  · exact h₁
  · exact h.choose_spec

def vote (A : Finset H) (g : H) := g * pick (translate g⁻¹ A)

private theorem vote_mem {A : Finset H} (h : A.Nonempty) (g : H) : vote A g ∈ A := by
  have hm := pick_mem ((show (translate g⁻¹ A).Nonempty from h.map))
  simpa only [mem_translate,inv_inv,vote] using hm

private theorem vote_self {A : Finset H} {i : H} (hi : i ∈ A) : vote A i = i := by
  have h : 1 ∈ translate i⁻¹ A := by simpa using hi
  simp [vote,pick,h]

private theorem vote_translate (k g : H) (A : Finset H) :
    vote (translate k A) (k*g) = k * vote A g := by
  simp [vote,translate_mul,mul_assoc]

variable [Fintype H]

/-- Every group element casts one vote on the face. The voter at each member
chooses itself. Thus the weights are positive exactly on the face, equivariant,
and sum to the group order. -/
def faceWeight (A : Finset H) (i : H) : ℕ := ∑ g : H, if vote A g = i then 1 else 0

theorem faceWeight_spec {A : Finset H} (h : A.Nonempty) :
    (∑ i, faceWeight A i = Fintype.card H) ∧ (∀ i, 0 < faceWeight A i ↔ i ∈ A) := by
  constructor
  · unfold faceWeight
    rw [sum_comm]
    simp
  · intro i
    constructor
    · contrapose!
      intro hi
      simp [faceWeight,fun g => (show vote A g ≠ i by
        intro he; exact hi (he ▸ vote_mem h g))]
    · intro hi
      have hh := single_le_sum (f := fun g => if vote A g = i then 1 else (0:ℕ))
        (fun j _ => Nat.zero_le _) (mem_univ i)
      simp only [vote_self hi,ite_true] at hh
      exact Nat.lt_of_lt_of_le Nat.zero_lt_one hh

theorem faceWeight_translate (k : H) (A : Finset H) (i : H) :
    faceWeight (translate k A) (k*i) = faceWeight A i := by
  unfold faceWeight
  rw [← Equiv.sum_comp (Equiv.mulLeft k) (fun g => if vote (translate k A) g = k*i then 1 else (0:ℕ))]
  simp [vote_translate]

def faceCenter (A : Finset H) : H → ℝ := fun i => (faceWeight A i : ℝ) / Fintype.card H

theorem faceCenter_spec {A : Finset H} (hA : A.Nonempty) {N : ℕ}
    (hN : 0 < N) (hm : Fintype.card H ∣ N) :
    (∑ i, faceCenter A i = 1) ∧ (∀ i, 0 ≤ faceCenter A i) ∧
    (∀ i, 0 < faceCenter A i ↔ i ∈ A) ∧
    (∀ i, ∃ z : ℤ, faceCenter A i = (z : ℝ)/N) := by
  have hsize : 0 < (Fintype.card H : ℝ) := by exact_mod_cast Fintype.card_pos
  obtain ⟨sum,positive⟩ := faceWeight_spec hA
  refine ⟨?_,fun i => by unfold faceCenter; positivity,?_,?_⟩
  · unfold faceCenter
    simp only [div_eq_mul_inv,← sum_mul,← Nat.cast_sum,sum,mul_inv_cancel₀ hsize.ne']
  · intro i
    simpa [faceCenter,div_pos_iff_of_pos_right hsize] using positive i
  · obtain ⟨q,hq⟩ := hm
    intro i
    refine ⟨(faceWeight A i * q : ℕ), ?_⟩
    have hpos : (N : ℝ) ≠ 0 := by positivity
    apply (div_eq_div_iff hsize.ne' hpos).mpr
    simp [hq,mul_comm,mul_left_comm,mul_assoc]

theorem faceCenter_translate (k : H) (A : Finset H) :
    faceCenter (translate k A) = shift k (faceCenter A) := by
  funext i
  obtain ⟨j,rfl⟩ := (Equiv.mulLeft k).surjective i
  simp [faceCenter,shift,faceWeight_translate]

#print axioms faceCenter_spec
#print axioms faceCenter_translate
end
end KiwiLean.Wave19_1
