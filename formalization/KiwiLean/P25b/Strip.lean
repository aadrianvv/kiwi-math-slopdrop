import KiwiLean.P25b.PictureCrop

/-! R408 §6. A rigid strip is a downward segment with no elastic
edge and no node below the current stage. Its underlying operation
context includes all the hidden unary layers. -/
namespace KiwiLean.P25b.Surgery.Picture
open Normalize Finset
set_option autoImplicit false

universe u
variable {α : Type u} {P : Base α} {Q : Finset (Products P)}
    {N : ℕ} {ops : Finset (Branch (Colours P))}

inductive Strip (k : ℕ) : Picture Q N → Picture Q N → Context P → Prop
  | nil (x) : Strip k x x []
  | pass {a : Stamp Q N} {L x y R} (high : k ≤ a.level.val) (rest : Strip k x y R) :
      Strip k (.pass a L x) y (L ++ R)
  | left {a : Stamp Q N} {o x y r R} (high : k ≤ a.level.val) (rest : Strip k x y R) :
      Strip k (.fork a o x r) y (⟨o,true,r.raw⟩ :: R)
  | right {a : Stamp Q N} {o x y l R} (high : k ≤ a.level.val) (rest : Strip k x y R) :
      Strip k (.fork a o l x) y (⟨o,false,l.raw⟩ :: R)

variable {x y z : Picture Q N} {L R : Context P} {k : ℕ}

namespace Strip

theorem raw_eq (h : Strip k x y L) : x.raw = L.fill y.raw := by
  induction h with
  | nil => rfl
  | pass _ _ ih => rw [raw,ih,Context.fill_append]
  | left _ _ ih | right _ _ ih =>
    rw [raw,ih,Context.fill_cons,Layer.fill]
    all_goals
      congr 1
    all_goals
      funext b
      cases b <;> rfl

theorem append (h : Strip k x y L) (g : Strip k y z R) : Strip k x z (L++R) := by
  induction h with
  | nil => exact g
  | pass hi _ ih => rw [List.append_assoc]; exact .pass hi (ih g)
  | left hi _ ih => exact .left hi (ih g)
  | right hi _ ih => exact .right hi (ih g)

theorem mono (h : Strip k x y L) : y.branches ≤ x.branches := by
  induction h with
  | nil => exact le_rfl
  | pass _ _ ih => exact ih
  | left _ _ ih | right _ _ ih => rw [branches]; omega

theorem to_end [DecidableEq α] (h : Strip k x y L) (v : Live ops x) : Live ops y := by
  induction h with
  | nil => exact v
  | pass _ _ ih => cases v with | pass _ _ s => exact ih s
  | left _ _ ih => cases v with | fork _ _ _ l _ => exact ih l
  | right _ _ ih => cases v with | fork _ _ _ _ r => exact ih r

theorem head_high (h : Strip k x y L) (hy : k ≤ y.top.level.val) : k ≤ x.top.level.val := by
  cases h with
  | nil => exact hy
  | pass hi _ | left hi _ | right hi _ => exact hi

theorem link [DecidableEq α] (h : Strip k x y L) (v : Live ops x)
    (hy : k ≤ y.top.level.val) :
    (x = y ∧ Context.prod L = 1) ∨ ∀ j : Fin N, j.val ≤ k →
      Span x.top y.top j (Context.prod L) := by
  induction h with
  | nil => exact .inl ⟨rfl,rfl⟩
  | pass hi rest ih =>
    cases v with
    | pass _ st sub =>
      refine .inr fun j le => ?_
      rw [Context.prod_append]
      have leg := st j (le.trans hi) (le.trans (rest.head_high hy))
      rcases ih sub hy with ⟨eq,u⟩|g
      · rw [u,mul_one,← eq]; exact leg
      exact leg.trans (g j le)
  | left hi rest ih =>
    cases v with
    | fork _ st _ sub _ =>
      refine .inr fun j le => ?_
      rw [Context.prod_cons]
      have leg := st j (le.trans hi) (le.trans (rest.head_high hy))
      rcases ih sub hy with ⟨eq,u⟩|g
      · rw [u,mul_one,← eq]; exact leg
      exact leg.trans (g j le)
  | right hi rest ih =>
    cases v with
    | fork _ _ st _ sub =>
      refine .inr fun j le => ?_
      rw [Context.prod_cons]
      have leg := st j (le.trans hi) (le.trans (rest.head_high hy))
      rcases ih sub hy with ⟨eq,u⟩|g
      · rw [u,mul_one,← eq]; exact leg
      exact leg.trans (g j le)

theorem step [DecidableEq α] (h : Strip k x y L) (v : Live ops x)
    (hx : x.top.level.val = k) (hy : y.top.level.val = k) (diff : y.branches < x.branches) :
    Step x.top y.top (Context.prod L) := by
  rcases h.link v hy.ge with ⟨eq,_⟩|g
  · rw [eq] at diff
    exact (lt_irrefl _ diff).elim
  exact fun j le _ => g j ((show j.val ≤ x.top.level.val from le).trans_eq hx)

end Strip
#print axioms Strip.step
end KiwiLean.P25b.Surgery.Picture
