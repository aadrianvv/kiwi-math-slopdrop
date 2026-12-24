import KiwiLean.R412.RationalBalance

/-!
# R412: the exact half-open sharing relation

Test both endpoints of a proposed sharing pair, including all
possible ties in the winning assignment. Conversion of floor from
rational to real is exact even at a bin boundary or a negative value.
-/

set_option autoImplicit false
namespace KiwiLean.R412.Perturbation.Exact.Cuts

variable {V F K X Ω : Type*} [Fintype F] [Fintype K] {m : ℕ}
    (Q : Cuts V F) (o : V) (leaf : K → V) (g : F) (a b : K)
    (z : X → (Ω → Fin m) → F → ℚ) (tag : X → Bool) (r : ℚ)

def eligible (σ : Ω → Fin m) (x : X) :=
  tag x && Q.owns o leaf g a b (z x σ)

def slot (σ : Ω → Fin m) (x : X) : ℤ :=
  ⌊Q.point o leaf a b (z x σ) (Q.u g) / r⌋

def sharing (σ : Ω → Fin m) (x y : X) : Bool :=
  Q.eligible o leaf g a b z tag σ x && Q.eligible o leaf g a b z tag σ y &&
    (Q.slot o leaf g a b z r σ x == Q.slot o leaf g a b z r σ y)

namespace Models

variable {Q z tag} {P : SplitTree V F} {w : X → (Ω → Fin m) → F → ℝ} {Y : Set X}
    (H : Q.Models P) (hz : ∀ x σ e, (z x σ e:ℝ) = w x σ e)
    (ht : ∀ x, tag x = true ↔ x ∈ Y)
    (hs : P.side g (leaf a) ≠ P.side g (leaf b))

include H hz ht

lemma eligible_iff (σ : Ω → Fin m) (x : X) :
    Q.eligible o leaf g a b z tag σ x = true ↔ P.eligible o leaf g a b w Y σ x := by
  rw [eligible,Bool.and_eq_true,ht,H.owns_iff o leaf g a b (hz x σ)]
  rfl

include hs

omit [Fintype K] ht in
lemma slot_eq (σ : Ω → Fin m) (x : X) (h : P.eligible o leaf g a b w Y σ x) :
    Q.slot o leaf g a b z r σ x = SplitTree.cell r (P.location o leaf g a b w σ x) := by
  obtain ⟨_,s,p,hp,he,_⟩ := h
  rw [slot,← Rat.floor_cast (α := ℝ),Rat.cast_div,H.u,
    H.point_eq o leaf a b (hz x σ) hp,SplitTree.cell,SplitTree.location,P.prediction_eq hp hs he]

theorem sharing_iff (σ : Ω → Fin m) (x y : X) :
    Q.sharing o leaf g a b z tag r σ x y = true ↔ P.sharing o leaf g a b w Y r σ x y := by
  simp only [sharing,Bool.and_eq_true,beq_iff_eq,H.eligible_iff o leaf g a b hz ht]
  constructor
  · rintro ⟨⟨hx,hy⟩,he⟩
    rw [H.slot_eq o leaf g a b r hz hs σ x hx,H.slot_eq o leaf g a b r hz hs σ y hy] at he
    exact ⟨hx,hy,he⟩
  rintro ⟨hx,hy,he⟩
  rw [H.slot_eq o leaf g a b r hz hs σ x hx,H.slot_eq o leaf g a b r hz hs σ y hy]
  exact ⟨⟨hx,hy⟩,he⟩

#print axioms sharing_iff
end Models
end KiwiLean.R412.Perturbation.Exact.Cuts
