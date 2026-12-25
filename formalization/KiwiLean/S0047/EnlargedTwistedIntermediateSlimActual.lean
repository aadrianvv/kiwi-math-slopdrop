import KiwiLean.S0047.EnlargedTwistedIntermediateSlim
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl
lemma literal_intermediate_low_parameters {n:ℕ} (hn:65≤n) (hm:10≤parityIndex n)
    (μ:YoungDiagram) (V:Tableau n μ) (W:(μ.rowLens.take 4).sum≤2*parityIndex n+3):
    let m:=parityIndex n
    let r:=armRadius n
    2*r≤3*m+4 ∧ μ.card=(staircase m).card+2*r ∧
    ∃h₂ h₃ q q₅ l,μ.rowLens=μ.rowLen 0::h₂::h₃::q::q₅::l ∧ 0<q₅:=by
  let m:=parityIndex n;let r:=armRadius n
  have B:=index_radius_window hn
  change (m%2=1→2*r<m+1)∧(m%2=0→2*r<3*m+6) at B
  have R:2*r≤3*m+4:=by
    rcases B with ⟨O,E⟩
    by_cases e:m%2=0
    · have h:=E e;omega
    · have h:=O (by omega);omega
  have A:μ.card=(staircase m).card+2*r:=by
    have H:μ.card=n:=by simpa using (Fintype.card_congr V).symm
    rw [H,staircase_card];exact index_decomposition hn
  refine ⟨R,A,?_⟩
  have gt:2*m+3<μ.card:=by
    rw [A,staircase_card]
    change 10≤m at hm
    have h:4*m+8≤m*(m+1):=by nlinarith [Nat.mul_le_mul_right m hm]
    omega
  have hlen:5≤μ.rowLens.length:=by
    by_contra! h
    rw [List.take_of_length_le (by omega:μ.rowLens.length≤4),μ.sum_rowLens_eq_card] at W
    omega
  obtain ⟨a,b,c,d,e,ys,H⟩:=first_five_of_length _ hlen
  have head:a=μ.rowLen 0:=by
    have Z:=YoungDiagram.get_rowLens (μ:=μ) (i:=0) (h:=by omega)
    simpa only [H,List.getElem_cons_zero] using Z
  exact ⟨b,c,d,e,ys,head ▸ H, μ.pos_of_mem_rowLens e (by simp [H])⟩

def IntermediateIndex (m : ℕ) : Prop :=
  m = 13 ∨ m = 15 ∨ m = 16 ∨ m = 17 ∨ m = 18 ∨ m = 19 ∨ m = 20 ∨ m = 21

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem intermediate_slim_budget {m r : ℕ} (hm : IntermediateIndex m)
    (odd : m%2=1 → 2*r<m+1) (even : m%2=0 → 2*r<3*m+6) : SlimBudget m r := by
  unfold IntermediateIndex at hm
  rcases hm with h|h|h|h|h|h|h|h <;> subst m <;>
    unfold SlimBudget <;> rw [staircase_card] <;> norm_num at odd even ⊢ <;> omega

end
end KiwiLean.S0047.ColumnLR

namespace KiwiLean.S0047
noncomputable section
open OAI.Saxl ColumnLR

theorem intermediate_narrow_width (n:ℕ) (hn:65≤n) (hm:IntermediateIndex (parityIndex n))
    (μ:YoungDiagram) (V:Tableau n μ) (two:2≤μ.rowLen 0) (five:μ.rowLen 0≤5):
    ∀p,0<signedMultiplicity (largeTableau n hn) V p:=by
  have hm10 : 10≤parityIndex n := by unfold IntermediateIndex at hm; omega
  have K:=sum_le_slot_bound 5 (μ.rowLens.take 4) fun x hx=>by
    obtain ⟨i,hi,h⟩:=List.mem_iff_getElem.mp (List.mem_of_mem_take hx)
    rw [YoungDiagram.get_rowLens] at h
    exact h ▸ ((μ.rowLen_anti 0 i (Nat.zero_le _)).trans five)
  have length:=List.length_take_le 4 μ.rowLens
  have W:(μ.rowLens.take 4).sum≤2*parityIndex n+3:=by omega
  obtain ⟨R,A,h₂,h₃,q,q₅,l,rows,_⟩:=literal_intermediate_low_parameters hn hm10 μ V W
  by_cases zero:armRadius n=0
  · have height:5≤μ.colLen 0:=by
      rw [←YoungDiagram.length_rowLens,rows];simp
    have needed:ExteriorRequired μ:=by unfold ExteriorRequired;omega
    obtain ⟨s,a⟩:=(large_zero_actual n hn zero).double_required μ V needed
    rintro (_|_) <;>assumption
  · have bounds:=index_radius_window hn
    have budget := intermediate_slim_budget hm bounds.1 bounds.2
    have H:=both_of_intermediate_narrow_rows μ (h₃::q::q₅::l) hm10 (by omega:0<armRadius n)
      budget A two five rows rfl
    intro p
    exact (H p).2 _ (largeTableau n hn) V

#print axioms intermediate_narrow_width
end
end KiwiLean.S0047
