import KiwiLean.S0047.EnlargedTenSixTransfer
import KiwiLean.S0047.BaseSigned6_004
import KiwiLean.S0047.BaseSigned6_006

/-! Three genuine bottom diagrams for the two final radii. -/
namespace KiwiLean.S0047.TenWide.Six
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive YoungDiagram ShortTail Greedy
open Shape Shape.ArmPacket TwelveResidual ColumnLR BaseCert

theorem seed {v l : List ℕ} (yes : CodeSupport 6 v true) (no : CodeSupport 6 v false)
    (test : ∀ i : Fin (l.sum+v.length),
      l.countP (fun n => decide (i.val < n)) = readRow v i.val) : Stair l := by
  obtain ⟨μ,E,N⟩ := realize yes.1
  have eq : columnShape l = μ := by
    apply eq_of_rows
    intro i
    rw [columnShape_rowLen,←readRow_rowLens,E]
    by_cases h : i < l.sum+v.length
    · exact test ⟨i,h⟩
    rw [readRow,List.getElem?_eq_none (by omega : v.length ≤ i)]
    change l.countP (fun n => decide (i < n)) = 0
    apply List.countP_eq_zero.mpr
    intro x hx
    have := List.le_sum_of_mem hx
    simp [show ¬i<x by omega]
  unfold Stair
  rw [eq]
  exact ⟨canonicalTableau μ N,fun p => by cases p; exact no.2 _ E _;exact yes.2 _ E _⟩

theorem seed16 : Stair [0,6,5,5,5] := seed bs6_0150 bs6_0151 (by decide +kernel)
theorem seed17eight : Stair [7,5,4,3,2] := seed bs6_0248 bs6_0249 (by decide +kernel)
theorem seed17nine : Stair [8,4,4,3,2] := seed bs6_0246 bs6_0247 (by decide +kernel)

def Data (r : ℕ) (top xs : List ℕ) : Prop :=
  ∃ ys : List ℕ, Fits ys (xs.map (min 4)) ∧ ys.sum = r ∧
    (r%2=1 ∨ ∀ j, 1 ≤ j → j ≤ 3 → ys.count j%2=0) ∧
    ∀ t, t ≤ 8 → need r t ≤ (top.map (min t)).sum + ((remain xs ys).map (min t)).sum

set_option maxHeartbeats 600000 in
theorem apply_data {r z a b c d A B C D : ℕ} {xs : List ℕ} (μ : YoungDiagram)
    (target : columnShape (z::a::b::c::d::xs) = μ)
    (pos : r%2 ≤ z) (cyc : Stair [z-r%2,A,B,C,D])
    (ha : A ≤ a) (hb : B ≤ b) (hc : C ≤ c) (hd : D ≤ d)
    (mass : [a-A,b-B,c-C,d-D].sum + xs.sum = (ds r).sum + r)
    (cap : ∀ i ∈ xs, i ≤ 9)
    (data : Data r [a-A,b-B,c-C,d-D] xs) :
    Both (enlarged 10 (r/2) (1+r%2) (by decide) (by omega)) μ := by
  obtain ⟨ys,F,M,P,T⟩ := data
  have U : ∀ i ∈ ys, i ≤ 4 := F.bounded (by
    intro i hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    exact min_le_left _ _)
  let L := (a,A)::(b,B)::(c,C)::(d,D)::(xs.zip ys)
  obtain ⟨fst,snd,allow⟩ := fitted_zip F
  have eq : L.map (fun v => v.1-v.2) = [a-A,b-B,c-C,d-D]++remain xs ys := by
    have eq : (xs.zip ys).map (fun v => v.1-v.2) = remain xs ys :=
      Medium.residual_list [] xs ys
    simp only [L,List.map_cons,eq,List.cons_append,List.nil_append]
  have out : columnShape (z::L.map Prod.fst) = μ := by
    simp only [L,List.map_cons,fst,target]
  rw [←out]
  apply transfer L [A,B,C,D] ys pos _ _ cyc U
  · rcases P with odd|even
    · exact (arm_of_load checkedShortArmSeeds ys M U (Or.inl odd)).2
    exact arm_of_low_even ys M U even
  · rw [eq,List.sum_append]
    have R := (remain_data F _ cap).1
    change (remain xs ys).sum+ys.sum = xs.sum at R
    omega
  · rw [eq]
    simpa only [List.map_append,List.sum_append] using T
  · simp only [L,List.forall_mem_cons]
    exact ⟨ha,hb,hc,hd,allow⟩
  · simp only [L,List.map_cons,snd,List.cons_append,List.nil_append]

#print axioms seed16
#print axioms seed17eight
#print axioms seed17nine
#print axioms apply_data
end
end KiwiLean.S0047.TenWide.Six
