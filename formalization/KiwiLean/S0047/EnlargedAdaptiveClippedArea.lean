import Mathlib.Tactic
/-! An integral sharp lower bound for clipped column mass. Among lists
with entries at most q and fixed total A, the minimum is attained by
full q-columns and one remainder; no divisibility loss is necessary. -/
namespace KiwiLean.S0047.Adaptive
def concentrated (q t a:ℕ):ℕ:=a/q*t+min t (a%q)

lemma concentrated_digit (q t v e:ℕ) (h:v<q):
    concentrated q t (v+q*e)=e*t+min t v:=by
  simp [concentrated,Nat.add_mul_div_left _ _ (by omega:0<q),Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h]

lemma concentrated_add_small (q t a x:ℕ) (pos:0<q) (cap:t≤q) (small:x≤q):
    concentrated q t a ≤ concentrated q t (a+x) ∧
    concentrated q t (a+x)≤concentrated q t a+min t x:=by
  let v:=a%q;let e:=a/q
  have E:v+q*e=a:=Nat.mod_add_div a q
  have V:v<q:=Nat.mod_lt _ pos
  have A:concentrated q t a=e*t+min t v:=E ▸ concentrated_digit q t v e V
  rw [A]
  by_cases H:v+x<q
  · have F:a+x=v+x+q*e:=by omega
    rw [F,concentrated_digit q t (v+x) e H];omega
  · let w:=v+x-q
    have B:w+q=v+x:=by dsimp only [w];omega
    have W:w<q:=by omega
    have F:a+x=w+q*(e+1):=by rw [Nat.mul_add,Nat.mul_one];omega
    rw [F,concentrated_digit q t w (e+1) W,Nat.add_mul,Nat.one_mul];omega

lemma concentrated_mono {q t a b:ℕ} (pos:0<q) (cap:t≤q) (h:a≤b):
    concentrated q t a≤concentrated q t b:=by
  induction b,h using Nat.le_induction with
  | base=>rfl
  | succ b _ ih=>exact ih.trans (concentrated_add_small q t b 1 pos cap (by omega)).1

theorem clipped_area_bound (v:List ℕ) {q t A:ℕ} (pos:0<q) (cap:t≤q)
    (bounds:∀x∈v,x≤q) (mass:A≤v.sum):
    concentrated q t A≤(v.map (min t)).sum:=by
  apply (concentrated_mono pos cap mass).trans
  clear mass A
  induction v with
  | nil=>simp [concentrated]
  | cons x v ih=>
    have H:=concentrated_add_small q t v.sum x pos cap (bounds x (by simp))
    have L:=ih (fun u hu=>bounds u (by simp [hu]))
    simp only [List.sum_cons,List.map_cons]
    rw [Nat.add_comm x v.sum];omega
#print axioms clipped_area_bound
end KiwiLean.S0047.Adaptive
