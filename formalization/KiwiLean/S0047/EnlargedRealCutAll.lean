import KiwiLean.S0047.EnlargedHighIndexCuts
import Mathlib.Data.Fintype.BigOperators

/-! All real-colour cuts, including subsets larger than the height of
the eighth column. Small subsets use the area of the actual residual
tail; large subsets lose only in the leading eight, paid once by the
unused capacity and once per omitted colour. -/
namespace KiwiLean.S0047.ShortTail
noncomputable section
open OAI.Saxl Finset
open scoped BigOperators

lemma excess_once (l:List ℕ) (t:ℕ) : (l.map (fun x=>x-t)).sum≤l.sum-t:=by
  induction l with
  | nil=>simp
  | cons a l ih=>simp only [List.map_cons,List.sum_cons];omega

lemma split_clip (l:List ℕ) (t:ℕ) : (l.map (min t)).sum+(l.map (fun x=>x-t)).sum=l.sum:=by
  induction l with
  | nil=>rfl
  | cons a l ih=>simp only [List.map_cons,List.sum_cons];omega

lemma saturated_tail (l:List ℕ) (t:ℕ) (cap:∀i∈l,i≤t) : (l.map (min t)).sum=l.sum:=by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    rw [List.map_cons,List.sum_cons,List.sum_cons,min_eq_right (cap a (by simp)),
      ih (fun i z=>cap i (List.mem_cons_of_mem _ z))]

theorem real_cut_all {m r p q B D : ℕ} (hm:101≤m) (R:2*r≤3*m+4) (pp:8*p≤2*r+43) (qp:q≤p)
    (head tail:List ℕ) (headCap:head.sum≤2*r+43)
    (tall:∀i∈tail,i≤q) (area:(staircase m).card≤tail.sum+r+43+q)
    (a:Fin D→ℕ) (lo:∀i,1≤a i) (hi:∀i,a i≤m-2)
    (Dlb:2*m-2*(m/4)-1≤D) (reserve:(staircase (m/4)).card≤B+4+p)
    (total:B+(∑i,a i)=head.sum+tail.sum) :
    ∀T:Finset (Fin D),(∑i∈T,a i)≤((head++tail).map (min T.card)).sum :=by
  intro T
  have P:8*p≤3*m+47:=by omega
  have lb:∑i∈T,a i≤(m-2)*T.card:=calc
    _ ≤ ∑ _i∈T,(m-2) := sum_le_sum (fun i _=>hi i)
    _ = _ := by simp [Nat.mul_comm]
  rw [List.map_append,List.sum_append]
  by_cases small:T.card≤q
  · have H:=high_large_small_cut tail hm R P qp small tall area;omega
  · rw [saturated_tail tail T.card (fun i h=>(tall i h).trans (by omega))]
    have bounds:=admissible_large_index (p:=p) hm R rfl pp
    obtain ⟨K0,K1,K2,K3,K4⟩:=bounds
    have pay:2*r+43≤B+D:=by omega
    have td:T.card≤D:=by simpa using T.card_le_univ
    have omitted:D-T.card≤∑i∈Tᶜ,a i:=calc
      _ = ∑ _i∈Tᶜ,(1:ℕ) := by simp [Finset.card_compl]
      _ ≤ _ := sum_le_sum (fun i _=>lo i)
    have E:=excess_once head T.card
    have J:=split_clip head T.card
    have A:=T.sum_add_sum_compl a
    omega

#print axioms real_cut_all
end
end KiwiLean.S0047.ShortTail
