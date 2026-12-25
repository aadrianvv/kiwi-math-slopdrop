import KiwiLean.S0047.EnlargedShortLoads
/-! Five units on a sorted height-seven tail, with every occupied
residual height at most five. The five-color dummy cut then loses
nothing, without relying on a cap-seven worst-case greedy estimate. -/
namespace KiwiLean.S0047.Adaptive
open ShortTail ShortTail.Greedy

lemma waste_cap_by_mass (xs ys:List ℕ) {b:ℕ} (H:∀x∈xs,x≤b) (t:ℕ):
    waste xs ys t≤ys.sum*(b-t):=by
  induction xs generalizing ys with
  | nil=>simp [waste]
  | cons x l ih=>
    cases ys with
    | nil=>simp [waste]
    | cons y ys=>
      have U:=H x (by simp)
      have I:=ih ys (fun a ha=>H a (List.mem_cons_of_mem _ ha))
      have C:cell x y t≤y*(b-t):=by
        by_cases z:y=0
        · simp [cell,z]
        · have M:=Nat.mul_le_mul_right (b-t) (Nat.succ_le_of_lt (Nat.pos_of_ne_zero z))
          simp only [Nat.one_mul] at M;unfold cell;split <;>omega
      simp only [waste,List.sum_cons,Nat.add_mul];omega

theorem five_seven_load (xs:List ℕ) (ord:xs.Pairwise (·≥·))
    (cap:∀x∈xs,x≤7) (mass:12≤xs.sum):
    ∃ ys, Fits ys (xs.map (min 4)) ∧ ys.sum=5 ∧ ∀ t,waste xs ys t≤5*(5-t):=by
  cases xs with
  | nil=>simp at mass
  | cons a t=>
    cases t with
    | nil=>have:=cap a (by simp);simp at mass;omega
    | cons b l=>
      have A:=cap a (by simp);have B:=cap b (by simp)
      have BA: b≤a:=(List.pairwise_cons.mp ord).1 _ (by simp)
      by_cases good:3≤a ∧ 2≤b
      · obtain ⟨F,Z⟩:=loose_load l 0 (Nat.zero_le _)
        refine ⟨3::2::loose l 0,.cons (by omega) (.cons (by omega) F),by simp [Z],?_⟩
        intro u
        have ca:cell a 3 u≤5-u:=by unfold cell;split <;>omega
        have cb:cell b 2 u≤5-u:=by unfold cell;split <;>omega
        simp only [waste,loose_zero,Nat.add_zero];omega
      · have bl:b≤2:=by omega
        have small:∀v∈b::l,v≤2:=by
          intro v hv;rcases List.mem_cons.mp hv with e|e
          · omega
          · exact ((List.pairwise_cons.mp ord.of_cons).1 _ e).trans bl
        have maps:(b::l).map (min 4)=b::l:=by
          calc (b::l).map (min 4) = (b::l).map id := List.map_congr_left (fun y hy=>min_eq_right ((small y hy).trans (by decide)))
               _ = _ := List.map_id _
        have U:5≤((b::l).map (min 4)).sum:=by rw [maps];simp only [List.sum_cons] at mass ⊢;omega
        obtain ⟨F,M⟩:=loose_load (b::l) 5 U
        refine ⟨0::loose (b::l) 5,.cons (Nat.zero_le _) F,by simp [M],?_⟩
        intro u
        have W:=waste_cap_by_mass (b::l) (loose (b::l) 5) (b:=5) (fun x hx=>(small x hx).trans (by decide)) u
        simpa [waste,cell,M] using W
#print axioms five_seven_load
end KiwiLean.S0047.Adaptive
