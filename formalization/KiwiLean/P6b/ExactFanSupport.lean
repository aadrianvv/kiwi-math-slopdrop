import KiwiLean.P6b.ExactInterleavings

/-! A support uses physical members, not their positions. A fan
has a fixed center in one block and a set of leaves in another. -/
namespace KiwiLean.P6b.Exact
open Finset
noncomputable section

variable {k n : ℕ} {m : Fin k → ℕ}

abbrev Support (m : Fin k → ℕ) := Finset (Blocks m × Blocks m)

def link (m : Fin k → ℕ) (a b : Fin k) (p : Fin (m a)) (j : Fin (m b)) :
    Blocks m × Blocks m :=
  if a < b then (⟨a,p⟩,⟨b,j⟩) else (⟨b,j⟩,⟨a,p⟩)

def fan (m : Fin k → ℕ) (a b : Fin k) (p : Fin (m a)) (T : Finset (Fin (m b))) :
    Support m :=
  T.image (link m a b p)

def wordSupport (w : Interleaving m n) (σ : Within m) : Support m :=
  univ.filter fun z ↦ z.1.1 < z.2.1 ∧
    sorted w.property ((assign σ).symm z.2) < sorted w.property ((assign σ).symm z.1)

theorem mem_wordSupport {w : Interleaving m n} {σ : Within m} {x y : Blocks m} :
    (x,y) ∈ wordSupport w σ ↔ x.1 < y.1 ∧
      sorted w.property ((assign σ).symm y) < sorted w.property ((assign σ).symm x) := by
  simp only [wordSupport,mem_filter,mem_univ,true_and]

theorem mem_wordSupport_at {w : Interleaving m n} {σ : Within m} {x y : Blocks m} :
    (assign σ x,assign σ y) ∈ wordSupport w σ ↔ x.1 < y.1 ∧
      sorted w.property y < sorted w.property x := by
  rw [mem_wordSupport,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  rfl

theorem link_injective (m : Fin k → ℕ) (a b : Fin k) (p : Fin (m a)) :
    Function.Injective (link m a b p) := by
  intro i j h
  by_cases hab : a < b
  · simp only [link,ite_eq_left hab] at h
    exact eq_of_heq (Sigma.mk.inj (Prod.mk.inj h).2).2
  · simp only [link,ite_eq_right hab] at h
    exact eq_of_heq (Sigma.mk.inj (Prod.mk.inj h).1).2

theorem card_fan (m : Fin k → ℕ) (a b : Fin k) (p : Fin (m a)) (T : Finset (Fin (m b))) :
    (fan m a b p T).card = T.card :=
  card_image_of_injective _ (link_injective m a b p)

theorem mem_fan {a b : Fin k} {p : Fin (m a)} {T : Finset (Fin (m b))}
    {z : Blocks m × Blocks m} :
    z ∈ fan m a b p T ↔ ∃ j ∈ T, link m a b p j = z := mem_image

theorem link_mem_fan {a b : Fin k} {p : Fin (m a)} {T : Finset (Fin (m b))}
    {j : Fin (m b)} :
    link m a b p j ∈ fan m a b p T ↔ j ∈ T :=
  by
    constructor
    · intro h
      obtain ⟨i,hi,he⟩ := mem_fan.mp h
      exact link_injective m a b p he ▸ hi
    · exact mem_image_of_mem _

#print axioms mem_wordSupport_at
#print axioms card_fan
end
end KiwiLean.P6b.Exact
