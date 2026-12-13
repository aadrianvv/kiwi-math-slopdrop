import KiwiLean.P6a.GraphRates
import KiwiLean.P6b.SplitCode

/-! A chain cut and the complementary layered star. The designated
point has level zero. Its missing comparabilities form an initial
segment of that same chain. -/
namespace KiwiLean.P6b.Split
open KiwiLean.P6a Finset
open scoped Classical
noncomputable section

variable {V I : Type}

structure Frame (V I : Type) where
  c : V → I
  l : V → ℕ
  p : V
  S : Finset V
  inj : ∀ {x y}, c x = c y → l x = l y → x = y
  zero : l p = 0
  same : ∀ {x}, x ∈ S → c x = c p
  pos : ∀ {x}, x ∈ S → 0 < l x
  down : ∀ {x y}, y ∈ S → c x = c p → 0 < l x → l x < l y → x ∈ S

@[instance_reducible]
private def order (R : V → V → Prop) (hi : ∀ x, ¬ R x x)
    (ht : ∀ {x y z}, R x y → R y z → R x z) : PartialOrder V where
  le x y := x = y ∨ R x y
  lt := R
  le_refl _ := Or.inl rfl
  le_trans := by
    rintro a b d (rfl | hab) hbd
    · exact hbd
    rcases hbd with rfl | hbd
    · exact Or.inr hab
    · exact Or.inr (ht hab hbd)
  le_antisymm := by
    rintro a b (rfl | hab) (hba | hba)
    · rfl
    · rfl
    · exact hba.symm
    · exact (hi a (ht hab hba)).elim
  lt_iff_le_not_ge := by
    intro x y
    constructor
    · intro h
      refine ⟨Or.inr h,?_⟩
      rintro (rfl | hyx)
      · exact hi _ h
      · exact hi _ (ht h hyx)
    · rintro ⟨rfl | h, hn⟩
      · exact (hn (Or.inl rfl)).elim
      · exact h

namespace Frame
variable (F : Frame V I)

def cut (x y : V) := F.c x = F.c y ∧ F.l x < F.l y ∧ ¬(x=F.p ∧ y∈F.S)
def stack [LinearOrder I] (x y : V) := F.c x < F.c y ∨ (x=F.p ∧ y∈F.S)

@[instance_reducible]
def cutOrder : PartialOrder V := order F.cut (fun _ h ↦ lt_irrefl _ h.2.1) (by
  rintro x y z ⟨h₁,h₂,h₃⟩ ⟨h₄,h₅,_⟩
  refine ⟨h₁.trans h₄,h₂.trans h₅,?_⟩
  rintro ⟨rfl,hz⟩
  rw [F.zero] at h₂
  exact h₃ ⟨rfl,F.down hz h₁.symm h₂ h₅⟩)

theorem ordered {L : Type} [LinearOrder L] (f : V → L)
    (h : ∀ {x y}, F.cut x y → f x < f y) :
    Ordered F.c F.p F.l f := by
  intro x y hx hy he
  constructor
  · intro hxy
    rcases lt_trichotomy (F.l x) (F.l y) with hh|hh|hh
    · exact hh
    · exact (hxy.ne (congrArg f (F.inj he hh))).elim
    · exact (lt_asymm hxy (h ⟨he.symm,hh,fun q ↦ hy q.1⟩)).elim
  · intro hxy
    exact h ⟨he,hxy,fun q ↦ hx q.1⟩

theorem before {L : Type} [LinearOrder L] (f : V → L)
    (h : ∀ {x y}, F.cut x y → f x < f y)
    (x : V) (he : F.c x = F.c F.p) (hx : f x < f F.p) : x ∈ F.S := by
  by_contra hb
  have hp : F.l F.p < F.l x := by
    rw [F.zero]
    exact Nat.pos_of_ne_zero (fun hh ↦ hx.ne (congrArg f (F.inj he (hh.trans F.zero.symm))))
  exact lt_asymm hx (h ⟨he.symm,hp,fun q ↦ hb q.2⟩)

theorem not_mem : F.p ∉ F.S := by
  intro h
  exact (F.pos h).ne F.zero.symm

variable [LinearOrder I]

@[instance_reducible]
def stackOrder : PartialOrder V := order F.stack (by
  rintro x (h | ⟨rfl,h⟩)
  · exact lt_irrefl _ h
  · exact F.not_mem h) (by
  rintro x y z (h₁ | ⟨rfl,h₁⟩) (h₂ | ⟨rfl,h₂⟩)
  · exact Or.inl (h₁.trans h₂)
  · exact Or.inl (h₁.trans_eq (F.same h₂).symm)
  · exact Or.inl ((F.same h₁).symm.trans_lt h₂)
  · exact (F.not_mem h₁).elim)

theorem complementary :
    @compGraph V F.stackOrder = (@compGraph V F.cutOrder)ᶜ := by
  ext x y
  change (F.stack x y ∨ F.stack y x) ↔ x ≠ y ∧ ¬(F.cut x y ∨ F.cut y x)
  have he (z w : V) (h : z = F.p ∧ w ∈ F.S) : F.c z = F.c w ∧ F.l z < F.l w := by
    rw [h.1,F.zero]
    exact ⟨(F.same h.2).symm,F.pos h.2⟩
  have hi : F.c x = F.c y → F.l x = F.l y → x = y := F.inj
  have h₁ := he x y
  have h₂ := he y x
  unfold stack cut
  grind

end Frame
#print axioms Frame.complementary
end
end KiwiLean.P6b.Split
