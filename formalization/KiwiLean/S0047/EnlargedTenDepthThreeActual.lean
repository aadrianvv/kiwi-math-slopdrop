import KiwiLean.S0047.EnlargedTenDepthThreeCuts
import KiwiLean.S0047.EnlargedTenEvenRows

/-! Literal signed support in every depth-three corner through
radius fifteen, using the row cuts at the actual nine leading rows. -/
namespace KiwiLean.S0047.TenWide.Third
noncomputable section
open OAI.Saxl Adaptive Marked YoungDiagram ShortTail TwelveResidual Shape Shape.ArmPacket

theorem leading {μ : YoungDiagram} {r : ℕ} (size : μ.card = 55+2*r)
    (low : rowPrefix μ 2 ≤ 18) (vl : 7 ≤ μ.rowLen 4) (height : 9 ≤ μ.colLen 3) :
    ∃ (f b c q v x y z w : ℕ) (l : List ℕ), μ.rowLens = f::b::c::q::v::x::y::z::w::l ∧
    f+b ≤ 18 ∧ b ≤ f ∧ c ≤ b ∧ q ≤ c ∧ v ≤ q ∧ 7 ≤ v ∧
    x ≤ v ∧ y ≤ x ∧ z ≤ y ∧ w ≤ z ∧ 4 ≤ w ∧
    f+b+c+q+v+x+y+z+w+l.sum = 55+2*r ∧ ∀ i ∈ l, i ≤ w := by
  have H := μ.colLen_anti 0 3 (by decide)
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (by omega : 9 ≤ μ.colLen 0)
  let l := (List.range n).map (fun i => μ.rowLen (9+i))
  have rows : μ.rowLens = μ.rowLen 0::μ.rowLen 1::μ.rowLen 2::μ.rowLen 3::μ.rowLen 4::
      μ.rowLen 5::μ.rowLen 6::μ.rowLen 7::μ.rowLen 8::l := by
    unfold YoungDiagram.rowLens
    rw [hn,List.range_add,List.map_append,List.map_map]
    rfl
  have total := μ.sum_rowLens_eq_card
  rw [rows,size] at total
  simp only [List.sum_cons] at total
  have high : (8,3) ∈ μ := mem_iff_lt_colLen.mpr height
  refine ⟨_,_,_,_,_,_,_,_,_,_,rows,?_,μ.rowLen_anti _ _ (by decide),μ.rowLen_anti _ _ (by decide),
    μ.rowLen_anti _ _ (by decide),μ.rowLen_anti _ _ (by decide),vl,μ.rowLen_anti _ _ (by decide),
    μ.rowLen_anti _ _ (by decide),μ.rowLen_anti _ _ (by decide),μ.rowLen_anti _ _ (by decide),
    mem_iff_lt_rowLen.mp high,by omega,?_⟩
  · simpa only [rowPrefix,Finset.sum_range_succ,Finset.sum_range_zero,zero_add] using low
  intro i hi
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
  exact μ.rowLen_anti _ _ (by omega)

theorem zero_tail (l : List ℕ) :
    Fits (List.replicate l.length 0) (l.map (min 4)) ∧ remain l (List.replicate l.length 0) = l := by
  induction l with
  | nil => exact ⟨.nil,rfl⟩
  | cons x l ih =>
    rw [List.length_cons,List.replicate_succ,List.map_cons,remain,Nat.sub_zero,ih.2]
    exact ⟨.cons (Nat.zero_le _) ih.1,rfl⟩

set_option maxHeartbeats 600000 in
theorem signed {μ : YoungDiagram} {r : ℕ} (rp : 10 ≤ r) (ru : r ≤ 15)
    (size : μ.card = 55+2*r) (low : rowPrefix μ 2 ≤ 18)
    (vl : 7 ≤ μ.rowLen 4) (height : 9 ≤ μ.colLen 3) :
    Both (enlarged 10 (r/2) (1+r%2) (by decide) (by omega)) μ := by
  obtain ⟨f,b,c,q,v,x,y,z,w,l,rows,fb,bf,cb,qc,vq,V,xv,yx,zy,wz,wp,mass,cap⟩ :=
    leading size low vl height
  obtain ⟨Y,Z,W,M,P⟩ := load_bounds rp ru
  obtain ⟨F,R⟩ := zero_tail l
  let ys := [4,loadY r,loadZ r,loadW r] ++ List.replicate l.length 0
  refine signed_row_cuts (ys:=ys) size rows (by omega) (by omega) ?_ ?_ ?_ ?_ ?_
  · exact .cons (by omega) (.cons (by omega) (.cons (by omega) (.cons (by omega) F)))
  · simp [ys];omega
  · intro i hi
    simp only [ys,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false] at hi
    rcases hi with (rfl|rfl|rfl|rfl)|h <;> try first | assumption | decide
    have := List.eq_of_mem_replicate h
    omega
  · refine P.imp_right fun p j jp ju => ?_
    simpa only [ys,List.count_append,List.count_replicate,beq_iff_eq,
        show 0 ≠ j by omega,ite_false,Nat.add_zero] using p j jp ju
  · dsimp only [ys,List.cons_append,List.nil_append,remain]
    rw [R]
    exact cuts l rp ru fb bf cb qc vq V xv yx zy wz wp mass cap

#print axioms signed
end
end KiwiLean.S0047.TenWide.Third
