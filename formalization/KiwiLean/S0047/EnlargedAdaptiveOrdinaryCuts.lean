import KiwiLean.S0047.EnlargedAdaptiveClippedArea
import KiwiLean.S0047.EnlargedAdaptivePrefixGeometry
import KiwiLean.S0047.EnlargedAdaptiveNumbers
/-! Ordinary (no dummy color) Hall inequalities on the physical residual
columns. The leading loans, both three/two reserves and the clipped actual
tail are counted simultaneously. -/
namespace KiwiLean.S0047.Adaptive
open OAI.Saxl

def loanHead (a u v:ℕ):List ℕ:=if a=0 then [] else [u-a/2,v-(a+1)/2]

lemma floor_clip_eq (v:List ℕ) {t:ℕ} (H:∀x∈v,t≤x):
    (v.map (min t)).sum=v.length*t:=by
  induction v with
  | nil=>simp
  | cons x v ih=>
    rw [List.map_cons,List.sum_cons,min_eq_left (H x (by simp)),ih (fun u hu=>H u (List.mem_cons_of_mem _ hu)),List.length_cons,Nat.add_one_mul,Nat.add_comm]

theorem low_ordinary_columns {m r d q t h₁ h₂ u v:ℕ} (mid tail:List ℕ)
    (qp:0<q) (tq:t≤q) (hq:q≤h₁) (hq':q≤h₂) (hu:q≤u) (hv:q≤v)
    (middle:∀x∈mid,q≤x) (small:∀x∈tail,x≤q)
    (len:mid.length=chosenDepth m d-2-(if borrow m r d q=0 then 0 else 2))
    (mass:triangle m+r+borrow m r d q-boundCols m r d-r%2*q≤tail.sum):
    lowerCut m r d q t≤
      (((h₁-3)::(h₂-2)::(mid++loanHead (borrow m r d q) u v++tail)).map (min t)).sum:=by
  have P:=clipped_area_bound tail qp tq small mass
  have M:=floor_clip_eq mid (fun x hx=>tq.trans (middle x hx))
  have A:=min_le_min_left t (Nat.sub_le_sub_right hq 3)
  have B:=min_le_min_left t (Nat.sub_le_sub_right hq' 2)
  unfold concentrated at P
  simp only [List.map_cons,List.sum_cons,List.map_append,List.sum_append,M,len]
  by_cases Z:borrow m r d q=0
  · simp only [lowerCut,loanHead,Z,ite_true,List.map_nil,List.sum_nil,Nat.add_zero,
      Nat.zero_add,Nat.sub_zero] at P ⊢
    omega
  · have X:=min_le_min_left t (Nat.sub_le_sub_right hu (borrow m r d q/2))
    have Y:=min_le_min_left t (Nat.sub_le_sub_right hv ((borrow m r d q+1)/2))
    simp only [lowerCut,loanHead,Z,ite_false,List.map_cons,List.sum_cons,List.map_nil,
      List.sum_nil,Nat.add_zero]
    omega

lemma residual_overflow {v w:List ℕ} (H:List.Forall₂ (·≤·) w v) (t:ℕ):
    (w.map (·-t)).sum≤(v.map (·-t)).sum:=by
  induction H with
  | nil=>simp
  | cons _ _ ih=>simp only [List.map_cons,List.sum_cons];omega

lemma short_head_budget {j q S m k z B D o:ℕ} (J:2≤j) (Q:0<q)
    (zs:z≤o*q) (par:o≤1) (budget:B+5+z=triangle k+o)
    (step:2*k+max (q+4) (S+5-2*m-(j-2)*q)≤triangle k)
    (colors:D+(m-k-2)%2=2*m-2*k) (fit:k≤m-2):
    S-(j-1)*q≤B+D:=by
  have H:=le_max_right (q+4) (S+5-2*m-(j-2)*q)
  have Dm:=Nat.mod_lt (m-k-2) (by decide:0<2)
  have E:(j-2)+1=j-1:=by omega
  have F:=congrArg (·*q) E
  rw [Nat.add_one_mul] at F
  rcases Nat.eq_zero_or_pos o with rfl|O
  · simp only [Nat.zero_mul] at zs;omega
  · have Z:o=1:=by omega
    rw [Z] at budget zs;rw [Nat.one_mul] at zs;omega

lemma high_ordinary_columns (head orig tail:List ℕ) {j q t S B D sumNeed remaining:ℕ}
    (cap:∀x∈tail,x≤t) (lens:orig.length=j) (floor:∀x∈orig,q≤x) (upper:orig.sum≤S)
    (res:List.Forall₂ (·≤·) head orig) (qt:q≤t) (td:t≤D)
    (fund:S-(j-1)*q≤B+D) (omitted:D-t≤remaining) (tot:B+sumNeed+remaining=head.sum+tail.sum):
    sumNeed≤((head++tail).map (min t)).sum:=by
  have G:=leading_overflow orig qt upper floor;rw [lens] at G
  have E:=residual_overflow res t
  have comp:=clip_complement head t
  have eqall (w:List ℕ) (H:∀x∈w,x≤t):(w.map (min t)).sum=w.sum:=by
    induction w with
    | nil=>rfl
    | cons x w ih=>
      rw [List.map_cons,List.sum_cons,min_eq_right (H x (by simp)),List.sum_cons,
        ih (fun z hz=>H z (List.mem_cons_of_mem _ hz))]
  have all:=eqall tail cap
  rw [List.map_append,List.sum_append,all];omega
#print axioms low_ordinary_columns
#print axioms high_ordinary_columns
end KiwiLean.S0047.Adaptive
