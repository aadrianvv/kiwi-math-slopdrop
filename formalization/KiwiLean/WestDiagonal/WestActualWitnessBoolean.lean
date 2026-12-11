import KiwiLean.WestDiagonal.WestActualWitnessSetup

namespace KiwiLean.Wave56_7

def westWitnessBool (ord tops : List Nat) (D r1 r2 r3 : Nat) : Bool :=
  let M := tops[0]?.getD 0
  let a := tops[1]?.getD 0
  let b₂ := tops[2]?.getD 0
  let c := tops[3]?.getD 0
  let e := tops[4]?.getD 0
  let p := ord.idxOf M
  (r1 = M) ||
    (1 ≤ D && (r2 = M || (r1 = a && p < ord.idxOf b₂))) ||
    (2 ≤ D && ((r3 = M) ||
      (r2 = a && p < ord.idxOf (if r1 = b₂ then c else b₂)) ||
      (r1 = b₂ && p < ord.idxOf a && ord.idxOf a < ord.idxOf c) ||
      (((r1 = a && ord.idxOf b₂ < p) || (r1 = b₂ && ord.idxOf a < p)) &&
        p < min (ord.idxOf c) (ord.idxOf e))))

private theorem westExcept_short (D : Nat) (p1 p2 p3 p4 p5 p6 : Bool) :
    (if p1 then (Except.ok true : Except Nat Bool) else if D<1 then .ok false else
      if p2 then .ok true else if D<2 then .ok false else
      if p3 then .ok true else if p4 then .ok true else if p5 then .ok true else .ok p6) =
      .ok (p1 || (1≤D && p2) || (2≤D && (p3 || p4 || p5 || p6))) := by
  by_cases h1 : D<1
  · have h2 : D<2 := by omega
    cases p1 <;> simp [h1,show ¬ 1≤D by omega,show ¬ 2≤D by omega]
  · by_cases h2 : D<2
    · cases p1 <;> cases p2 <;> simp [h1,h2,show 1≤D by omega,show ¬ 2≤D by omega]
    · cases p1 <;> cases p2 <;> cases p3 <;> cases p4 <;> cases p5 <;>
        simp [h1,h2,show 1≤D by omega,show 2≤D by omega]

theorem profileWitness_reduce {o : List Nat} {g : Array (Option Nat)} {b t r1 r2 r3 : Nat}
    (ht : profileTail g (3-b) ((o.drop (o.idxOf b+1)).countP (b < ·))
      (List.range' (o.idxOf b+1) (8-o.idxOf b)) = .ok t)
    (h1 : profileLast o g b 1 (List.range (o.idxOf b+1)).reverse = .ok r1)
    (h2 : profileLast o g b 2 (List.range (o.idxOf b+1)).reverse = .ok r2)
    (h3 : profileLast o g b 3 (List.range (o.idxOf b+1)).reverse = .ok r3) :
    profileWitness o g b = .ok (if 3-b<t then false else
      westWitnessBool o ([8,7,6,5,4].filter (fun a => (o.take (o.idxOf b)).contains a))
        (3-b-t) r1 r2 r3) := by
  by_cases h : 3-b<t
  · simp [profileWitness,ht,bind,Except.bind,Pure.pure,Except.pure,h]
  · simp only [profileWitness,westWitnessBool,ht,h1,h2,h3,bind,Except.bind,Pure.pure,Except.pure,ite_eq_right h]
    let top := [8,7,6,5,4].filter (fun a => (o.take (o.idxOf b)).contains a)
    let M := top[0]?.getD 0
    let a := top[1]?.getD 0
    let j := top[2]?.getD 0
    let c := top[3]?.getD 0
    let e := top[4]?.getD 0
    let p := o.idxOf M
    simpa only [decide_eq_true_eq] using
      westExcept_short (3-b-t) (decide (r1=M))
      ((r2=M) || (r1=a && p<o.idxOf j)) (decide (r3=M))
      (r2=a && p<o.idxOf (if r1=j then c else j))
      (r1=j && p<o.idxOf a && o.idxOf a<o.idxOf c)
      (((r1=a && o.idxOf j<p) || (r1=j && o.idxOf a<p)) && p<min (o.idxOf c) (o.idxOf e))

#print axioms profileWitness_reduce
end KiwiLean.Wave56_7
