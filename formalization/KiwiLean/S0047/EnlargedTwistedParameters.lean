import KiwiLean.S0047.LargeWitness
/-! Remove the artificial list of the first five row lengths from the low
branch. Every target there has more than four rows by its actual area. -/
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl
lemma first_five_of_length {α:Type*} (xs:List α) (h:5≤xs.length):
    ∃a b c d e ys,xs=a::b::c::d::e::ys:=by
  cases xs with
  | nil=>simp at h
  | cons a xs=>
    cases xs with
    | nil=>simp at h
    | cons b xs=>
      cases xs with
      | nil=>simp at h
      | cons c xs=>
        cases xs with
        | nil=>simp at h
        | cons d xs=>
          cases xs with
          | nil=>simp at h
          | cons e xs=>exact ⟨a,b,c,d,e,xs,rfl⟩

lemma literal_low_parameters {n:ℕ} (hn:65≤n) (hm:22≤parityIndex n)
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
    change 22≤m at hm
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
#print axioms literal_low_parameters
end
end KiwiLean.S0047.ColumnLR
