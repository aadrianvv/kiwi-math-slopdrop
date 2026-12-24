import KiwiLean.R412.SearchBitBorrow

/-! Binary long division by real bit-list shifts and subtractions. The
quotient and remainder equal natural Euclidean division, and the bound
is quadratic in the two input bit lengths, not in their numerical value. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork

def divide (d : Word) : Word → (Word × Word) × ℕ
  | [] => (([],[]),1)
  | x::a =>
    let t := divide d a
    let r := x::t.1.2
    let s := subtract r d
    let c := !s.1.2
    ((c::t.1.1,if c then s.1.1 else r),t.2+s.2+r.length+d.length+10)

theorem divide_spec (d a : Word) (hd : 0<value d) :
    let z := (divide d a).1
    value a=value d*value z.1+value z.2 ∧ value z.2<value d := by
  induction a with
  | nil => simp [divide,value,hd]
  | cons x a h =>
    let q := (divide d a).1.1
    let r := (divide d a).1.2
    let v := x::r
    let s := subtract v d
    change value a=value d*value q+value r ∧ value r<value d at h
    have H := subtract_correct v d
    change (s.1.2=true ↔ value v<value d) ∧ (s.1.2=false → value s.1.1=value v-value d) at H
    have hx : x.toNat≤1 := by cases x <;> decide
    have hv : value v=x.toNat+2*value r := rfl
    have hc : value v<2*value d := by omega
    change value (x::a)=value d*value ((!s.1.2)::q)+value (if !s.1.2 then s.1.1 else v) ∧
      value (if !s.1.2 then s.1.1 else v)<value d
    cases k : s.1.2
    · have hle : value d≤value v := by rw [←not_lt]; intro g; have := H.1.mpr g; simp [k] at this
      have he := H.2 k
      change x.toNat+2*value a=value d*(1+2*value q)+value s.1.1 ∧ value s.1.1<value d
      constructor
      · rw [h.1]; nlinarith [Nat.sub_add_cancel hle]
      omega
    have he := H.1.mp k
    change x.toNat+2*value a=value d*(0+2*value q)+value v ∧ value v<value d
    constructor
    · rw [h.1,hv]; ring
    exact he

theorem divide_exact (d a : Word) (hd : 0<value d) :
    let z := (divide d a).1
    value z.1=value a/value d ∧ value z.2=value a%value d := by
  obtain ⟨eq,h⟩ := divide_spec d a hd
  constructor
  · rw [eq,Nat.mul_add_div hd,Nat.div_eq_of_lt h,Nat.add_zero]
  rw [eq,Nat.mul_add_mod,Nat.mod_eq_of_lt h]

theorem divide_length (d a : Word) :
    let z := (divide d a).1
    z.1.length=a.length ∧ z.2.length≤a.length+d.length := by
  induction a with
  | nil => simp [divide]
  | cons x a h =>
    let r := x::(divide d a).1.2
    let s := subtract r d
    have w : s.1.1.length=max r.length d.length := (ripple_size ..).1
    have rbound : r.length≤(a.length+1)+d.length := by simp only [r,List.length_cons]; omega
    change ((!s.1.2)::(divide d a).1.1).length=(x::a).length ∧ (if !s.1.2 then s.1.1 else r).length≤(x::a).length+d.length
    simp only [List.length_cons,h.1,true_and]
    split <;> omega

theorem divide_work (d a : Word) :
    (divide d a).2≤1+a.length*(30*(a.length+d.length+2)) := by
  induction a with
  | nil => simp [divide]
  | cons x a h =>
    let t := divide d a
    let v := x::t.1.2
    have hl := (divide_length d a).2
    have hz : v.length≤a.length+d.length+1 := Nat.succ_le_succ hl
    have w : (subtract v d).2=1+20*(max v.length d.length) := (ripple_size ..).2
    have A : max v.length d.length≤a.length+d.length+1 := by omega
    let B := 30*((a.length+1)+d.length+2)
    change t.2≤1+a.length*(30*(a.length+d.length+2)) at h
    have fut : t.2≤1+a.length*B :=
      h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by dsimp only [B]; omega)) _)
    change t.2+(subtract v d).2+v.length+d.length+10≤1+(a.length+1)*B
    rw [w,show (a.length+1)*B=a.length*B+B from Nat.succ_mul ..]
    have step : 1+20*(max v.length d.length)+v.length+d.length+10≤B := by
      dsimp only [B]; omega
    omega

#print axioms divide_exact
#print axioms divide_work
end KiwiLean.R412.BitWork
