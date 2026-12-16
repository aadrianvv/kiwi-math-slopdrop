import KiwiLean.R412.PrintedSize

/-!
# R412: the executable tests of the subdivision and its gap lengths

An attempted output may be malformed. Remove both endpoints of
each proposed ribbon and check that its interior lists give a
genuine subdivision of the static marked diagram, with no free
vertices, collisions or omitted gaps. Parallel pieces and loops
retain their separate names throughout.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 450000
namespace KiwiLean.R412.Routing.Frame

variable {X F : Type*} {Y : Type} (Z : Frame X F)

def middle (g : F) := (Z.path g).tail.dropLast

def Placed (D : Diagram Y F) (v : Y → X) : Prop :=
  ∃ S : D.Split X, (S.vertex : Y → X) = v ∧ S.path = Z.path

variable [Fintype F] [Fintype Y] [Fintype X] [DecidableEq X] [DecidableEq Y] [DecidableEq F]

def fixed (D : Diagram Y F) (v : Y → X) := decide
  ((∀ x y, v x = v y → x = y) ∧
   (∀ g, v (D.src g) :: (Z.middle g ++ [v (D.dst g)]) = Z.path g) ∧
   (∀ g, (Z.middle g).Nodup) ∧
   (∀ g x, x ∈ Z.middle g → ∀ u, v u ≠ x) ∧
   (∀ g h x, x ∈ Z.middle g → x ∈ Z.middle h → g = h) ∧
   ∀ x, (∃ u, v u = x) ∨ ∃ g, x ∈ Z.middle g)

theorem fixed_iff (D : Diagram Y F) (v : Y → X) :
    Z.fixed D v = true ↔ Z.Placed D v := by
  rw [fixed,decide_eq_true_iff]
  constructor
  · rintro ⟨hv,hg,hs,hf,hd,hc⟩
    exact ⟨⟨⟨v,fun _ _ => hv _ _⟩,Z.middle,hs,hf,hd,hc⟩,rfl,funext hg⟩
  rintro ⟨S,rfl,hS⟩
  have he : Z.middle = S.inner := by
    funext g
    simp [middle,← hS,Diagram.Split.path]
  rw [he,← hS]
  exact ⟨fun _ _ h => S.vertex.injective h,fun _ => rfl,S.simple,S.fresh,S.disjoint,S.covers⟩

def goodFees (N : ℕ) := decide
  (∀ g x y, [x,y] <:+: Z.path g → 0 < Z.fee g x y ∧ Z.fee g x y ≤ N)

def Fees (N : ℕ) : Prop :=
  Positive Z.net ∧ ∀ ⦃x y n⦄, Z.net x y n → n ≤ N

omit [DecidableEq F] in
theorem goodFees_iff (N : ℕ) : Z.goodFees N = true ↔ Z.Fees N := by
  rw [goodFees,decide_eq_true_iff]
  constructor
  · intro h
    constructor <;> rintro x y n ⟨g,hg,rfl⟩
    · exact (h g x y hg).1
    exact (h g x y hg).2
  rintro ⟨hp,hu⟩ g x y hg
  exact ⟨hp (x := x) (y := y) ⟨g,hg,rfl⟩,hu (x := x) (y := y) ⟨g,hg,rfl⟩⟩

variable {V E : Type*} (H : Diagram V E) (S : H.Split Y) (b : S.Gap → Bool)
  (v : Y → X) [Fintype E] [DecidableEq E]

omit [DecidableEq E] [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype E] in
theorem realizes (T : Frame X S.Gap) (h : T.Placed (S.diagram.turn b) v)
    (hp : Positive T.net) : H.Realizes T.net := by
  obtain ⟨Q,_,hQ⟩ := h
  have he : Q.tariff T.fee = T.net := by
    funext x y n
    rw [Diagram.Split.tariff,hQ,net]
  obtain ⟨ℓ,hℓ,e⟩ := Q.lengths T.fee (he.symm ▸ hp)
  exact ⟨Y,‹_›,S,b,Q,ℓ,hℓ,e.trans he⟩

#print axioms fixed_iff
#print axioms goodFees_iff
#print axioms realizes
end KiwiLean.R412.Routing.Frame
