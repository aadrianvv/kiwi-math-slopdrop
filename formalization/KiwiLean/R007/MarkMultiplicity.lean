import KiwiLean.R007.MarkedSwitch
/-! Remove the mark by literally summing the numbers of allowed late
moves and inverse moves over the two exact-size/side fibers. Explicit
exceptional counts are retained; they are not presumed small after
conditioning on conjugate-dominance cuts. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch
open Finset

abbrev Mark {d:ℕ} (x:Fin d→ℕ) (t:ℕ):={j:Fin d // Late j ∧ t≤x j}
def numberMarks {d:ℕ} (x:Fin d→ℕ) (t:ℕ):ℕ:=Nat.card (Mark x t)
abbrev ConjAt (n d:ℕ):={v:Fiber n d // Prior v}
abbrev MarginAt (n d t:ℕ):={v:Fiber n d // Robust t v}

def sourceByPart (n d t:ℕ):(Source n d t) ≃
    Σ v:ConjAt n d,Mark v.val.val.1 t where
  toFun z:=⟨⟨z.val.1,z.property.1⟩,⟨z.val.2,z.property.2⟩⟩
  invFun z:=⟨(z.1.val,z.2.val),z.1.property,z.2.property⟩
  left_inv _:=rfl
  right_inv _:=rfl

def targetByPart (n d t:ℕ):(Target n d t) ≃
    Σ v:MarginAt n d t,Mark v.val.val.2 t where
  toFun z:=⟨⟨z.val.1,z.property.1⟩,⟨z.val.2,z.property.2⟩⟩
  invFun z:=⟨(z.1.val,z.2.val),z.1.property,z.2.property⟩
  left_inv _:=rfl
  right_inv _:=rfl

theorem marks_at_most_side {d:ℕ} (x:Fin d→ℕ) (t:ℕ):numberMarks x t≤d := by
  simpa only [numberMarks,Nat.card_fin] using
    (Nat.card_le_card_of_injective (fun z:Mark x t=>z.val) Subtype.val_injective)

open Classical in
def failures {A:Type*} [Fintype A] (C:A→Prop):ℕ := ∑x:A,if C x then 1 else 0

/-- The probability-free finite estimate used at t=1 for graphical
cuts and at arbitrary integral t for robustness. Nothing is hidden
in O-notation: lo and hi may be any thresholds at all. -/
theorem finite_mark_estimate (n d t lo hi:ℕ)
    [Fintype (ConjAt n d)] [Fintype (MarginAt n d t)]:
    lo*Nat.card (ConjAt n d) ≤ hi*Nat.card (MarginAt n d t)
      + lo*failures (fun v:ConjAt n d=>numberMarks v.val.val.1 t<lo)
      + d*failures (fun v:MarginAt n d t=>hi<numberMarks v.val.val.2 t) := by
  classical
  let f (v:ConjAt n d):=numberMarks v.val.val.1 t
  let g (v:MarginAt n d t):=numberMarks v.val.val.2 t
  have E:(∑v:ConjAt n d,f v)≤∑v:MarginAt n d t,g v:=by
    have H:=marked_edges_le n d t
    rw [Nat.card_congr (sourceByPart n d t),Nat.card_congr (targetByPart n d t),
      Nat.card_sigma,Nat.card_sigma] at H
    exact H
  have A:lo*Nat.card (ConjAt n d)≤(∑v:ConjAt n d,f v)+lo*failures (fun v=>f v<lo):=by
    unfold failures
    rw [mul_sum,←sum_add_distrib,Nat.card_eq_fintype_card]
    calc
      _=∑_v:ConjAt n d,lo:=by simp [Nat.mul_comm]
      _≤_:=sum_le_sum fun v _=>by
        by_cases h:f v<lo
        · simp [h]
        · simpa [h] using Nat.le_of_not_gt h
  have B:(∑v:MarginAt n d t,g v)≤hi*Nat.card (MarginAt n d t)+d*failures (fun v=>hi<g v):=by
    unfold failures
    rw [mul_sum,Nat.card_eq_fintype_card,
      show hi*Fintype.card (MarginAt n d t)=(∑_v:MarginAt n d t,hi) by simp [Nat.mul_comm],
      ←sum_add_distrib]
    apply sum_le_sum;intro v _
    have P:g v≤d:=marks_at_most_side _ _
    by_cases h:hi<g v <;> simp [h] <;> omega
  change _ ≤ hi*Nat.card (MarginAt n d t)+lo*failures (fun v=>f v<lo)+d*failures (fun v=>hi<g v)
  omega

#print axioms finite_mark_estimate
end KiwiLean.R007.Switch
