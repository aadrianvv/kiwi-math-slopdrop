import KiwiLean.S0047.EnlargedShortWaste
import KiwiLean.S0047.EnlargedAdaptiveNumbers
import KiwiLean.S0047.EnlargedMediumDummy
/-! Honest short columns at the required parity after allowing a leading
borrow of a cells. Every dummy cut uses the waste of these SAME loads. -/
namespace KiwiLean.S0047.Adaptive
noncomputable section
open OAI.Saxl ShortTail ShortTail.Greedy

lemma clipped_rate (xs:List ℕ) {q:ℕ} (H:∀x∈xs,x≤q):
    4*xs.sum≤max 4 q*(xs.map (min 4)).sum:=by
  induction xs with
  | nil=>simp
  | cons x v ih=>
    have h:=H x (by simp);have t:=ih (fun u hu=>H u (List.mem_cons_of_mem _ hu))
    have step:4*x≤max 4 q*min 4 x:=by
      by_cases small:x≤4
      · rw [min_eq_right small];exact Nat.mul_le_mul_right _ (le_max_left ..)
      · rw [min_eq_left (by omega:4≤x),Nat.mul_comm (max 4 q) 4]
        exact Nat.mul_le_mul_left _ (h.trans (le_max_right ..))
    simp only [List.sum_cons,List.map_cons,Nat.mul_add];omega

def tailWaste (r a q t:ℕ):ℕ:=
  if t+1<q then (r-a)/4*(q-4-t)+(2-r%2)*(q-1-t)+(if t<4 then 6*(1-r%2) else 0) else 0

theorem short_tail_of_area {r a q M:ℕ} (ar:a≤r) (even:r%2=0→a%2=0)
    (xs:List ℕ) (ord:xs.Pairwise (·≥·)) (cap:∀x∈xs,x≤q)
    (mass:M≤xs.sum) (paid:(r-a+4)*max 4 q≤4*M):
    ∃ ys:List ℕ, Fits ys (xs.map (min 4)) ∧ ys.sum=r-a ∧ (∀x∈ys,x≤4) ∧
       (r%2=1 ∨ ∀ j : ℕ, 0 < j → ys.count j % 2 = 0) ∧ ∀t,waste xs ys t≤tailWaste r a q t:=by
  have E:=clipped_rate xs cap
  have ratio:(r-a+4)*max 4 q≤(xs.map (min 4)).sum*max 4 q:=by
    rw [Nat.mul_comm (xs.map _).sum _];omega
  have room:r-a+4≤(xs.map (min 4)).sum:=Nat.le_of_mul_le_mul_right ratio (by omega)
  have bound:∀z∈xs.map (min 4),z≤4:=by intro z hz;obtain ⟨x,_,rfl⟩:=List.mem_map.mp hz;exact min_le_left _ _
  by_cases odd:r%2=1
  · obtain ⟨F,L⟩:=loose_load xs (r-a) (by omega)
    refine ⟨_,F,L,F.bounded bound,Or.inl odd,?_⟩
    intro t;by_cases small:t+1<q
    · simpa [tailWaste,small,odd] using loose_waste xs (r-a) q t cap
    · rw [waste_vanish xs _ q t cap (by omega),tailWaste,ite_eq_right small]
  · have ev:r%2=0:=by omega
    let u:=(r-a)/2
    have U:2*u=r-a:=by have J:=even ev;dsimp only [u];omega
    have A:=alternate_enough (xs.map (min 4)) 4 (ord.map (min 4) (fun _ _ h=>by omega)) bound
    obtain ⟨F,L,P⟩:=pairs_load xs u ord (by omega)
    refine ⟨_,F,L.trans U,F.bounded bound,Or.inr P,?_⟩
    intro t;by_cases small:t+1<q
    · have R:=paired_waste xs u q t ord cap
      rw [U] at R
      simpa [tailWaste,small,ev] using R
    · rw [waste_vanish xs _ q t cap (by omega),tailWaste,ite_eq_right small]
#print axioms short_tail_of_area
end
end KiwiLean.S0047.Adaptive
