import KiwiLean.WestDiagonal.WestProfileClassifier

namespace KiwiLean.Wave56_7

inductive GapProgram (α : Type) where
  | done : α → GapProgram α
  | query : Nat → (Nat → GapProgram α) → GapProgram α

namespace GapProgram

def bind : GapProgram α → (α → GapProgram β) → GapProgram β
  | .done a, f => f a
  | .query j k, f => .query j (fun n => (k n).bind f)

instance : Monad GapProgram where
  pure := .done
  bind := bind

def eval (g : Array (Option Nat)) : GapProgram α → Except Nat α
  | .done a => .ok a
  | .query j k => match profileGap g j with
    | .error i => .error i
    | .ok n => (k n).eval g

@[simp] theorem eval_pure (g : Array (Option Nat)) (a : α) :
    (pure a : GapProgram α).eval g = pure a := rfl

@[simp] theorem eval_bind (g : Array (Option Nat)) (p : GapProgram α) (f : α → GapProgram β) :
    ((Monad.toBind.bind p f) : GapProgram β).eval g =
      (p.eval g >>= fun a => (f a).eval g) := by
  induction p with
  | done a => rfl
  | query j k ih =>
    change (GapProgram.query j (fun n => (k n).bind f)).eval g =
      ((GapProgram.query j k).eval g >>= fun a => (f a).eval g)
    cases h : profileGap g j with
    | error i => rw [eval,eval,h]; rfl
    | ok n =>
      rw [eval,eval,h]
      exact ih n

@[simp] theorem eval_query_done (g : Array (Option Nat)) (j : Nat) :
    (GapProgram.query j .done : GapProgram Nat).eval g = profileGap g j := by
  cases h : profileGap g j <;> simp [eval,h]

@[simp] theorem eval_ite (g : Array (Option Nat)) (P : Prop) [Decidable P]
    (p q : GapProgram α) :
    (if P then p else q).eval g = if P then p.eval g else q.eval g := by
  by_cases h : P <;> simp [h]

end GapProgram

def programTail (lim t : Nat) : List Nat → GapProgram Nat
  | [] => .done t
  | j :: js =>
    if lim < t then .done t else do programTail lim (t + (← .query j .done)) js

/-- Ordinary keys can be returned as zero because the tests compare only to high markers. -/
def programLast (ord : List Nat) (b k : Nat) :
    List Nat → GapProgram Nat
  | [] => .done 0
  | j :: js => do
    let a ← .query j .done
    if k ≤ a then return 0
    let r := k-a
    if j = 0 then return 0
    let v := ord[j-1]?.getD 0
    if v ≤ b then programLast ord b r js
    else if r = 1 then return v else programLast ord b (r-1) js

def programWitness (ord : List Nat) (b : Nat) : GapProgram Bool := do
  let i := ord.idxOf b
  let t ← programTail (3-b) ((ord.drop (i+1)).countP (b < ·)) (List.range' (i+1) (8-i))
  if t > 3-b then return false
  let D := 3-b-t
  let tops := [8,7,6,5,4].filter (fun v => (ord.take i).contains v)
  let M := tops[0]?.getD 0
  let p := ord.idxOf M
  let gaps := (List.range (i+1)).reverse
  let r1 ← programLast ord b 1 gaps
  if r1 = M then return true
  if D < 1 then return false
  let a := tops[1]?.getD 0
  let b₂ := tops[2]?.getD 0
  let r2 ← programLast ord b 2 gaps
  if r2 = M || (r1 = a && p < ord.idxOf b₂) then return true
  if D < 2 then return false
  let c := tops[3]?.getD 0
  let e := tops[4]?.getD 0
  if (← programLast ord b 3 gaps) = M then return true
  if r2 = a && p < ord.idxOf (if r1 = b₂ then c else b₂) then return true
  if r1 = b₂ && p < ord.idxOf a && ord.idxOf a < ord.idxOf c then return true
  return ((r1 = a && ord.idxOf b₂ < p) || (r1 = b₂ && ord.idxOf a < p)) &&
    p < min (ord.idxOf c) (ord.idxOf e)

def programBad (ord : List Nat) : GapProgram Bool := do
  if ← programWitness ord 1 then return true
  if ← programWitness ord 2 then return true
  programWitness ord 3


theorem programTail_eval (g : Array (Option Nat)) (lim t : Nat) (js : List Nat) :
    (programTail lim t js).eval g = profileTail g lim t js := by
  induction js generalizing t with
  | nil => rfl
  | cons j js ih =>
    simp [programTail,profileTail,ih,GapProgram.eval]

theorem programLast_eval (o : List Nat) (g : Array (Option Nat)) (b k : Nat) (js : List Nat) :
    (programLast o b k js).eval g = profileLast o g b k js := by
  induction js generalizing k with
  | nil => rfl
  | cons j js ih =>
    simp only [programLast,profileLast,GapProgram.eval_bind,GapProgram.eval_query_done,
      GapProgram.eval_ite,GapProgram.eval_pure,ih]

theorem programWitness_eval (o : List Nat) (g : Array (Option Nat)) (b : Nat) :
    (programWitness o b).eval g = profileWitness o g b := by
  simp only [programWitness,profileWitness,GapProgram.eval_bind,programLast_eval,
    programTail_eval,GapProgram.eval_ite,GapProgram.eval_pure]

theorem programBad_eval (o : List Nat) (g : Array (Option Nat)) :
    (programBad o).eval g = profileBad o g := by
  simp only [programBad,profileBad,GapProgram.eval_bind,programWitness_eval,
    GapProgram.eval_ite,GapProgram.eval_pure]

#print axioms programBad_eval
end KiwiLean.Wave56_7
