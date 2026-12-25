import KiwiLean.S0047.EnlargedTwelveResidualTransfer

/-! Integral versions of the two residual Hall certificates. In a direct
packing every column carrying a short load is saturated. In a twisted
packing the parity column receives no marked colours. -/
namespace KiwiLean.S0047.TwelveResidual
noncomputable section
open ShortTail Greedy Finset

def packedDirect (μ : YoungDiagram) (r : ℕ) : Prop :=
  ∃ (a b B : ℕ) (raw ys : List ℕ),
    let xs := skipColumn raw (paritySkip r)
    let L := ((a-3)::(b-2)::xs).zip (0::0::ys)
    let ds := Demand.palette 12 8 r
    3 ≤ a ∧ 2 ≤ b ∧ μ.transpose.rowLens = a::b::raw ∧
    B+5+deleted r raw = (OAI.Saxl.staircase 8).card+r%2 ∧ r%2 ≤ deleted r raw ∧
    Fits ys (xs.map (min 4)) ∧ ys.sum = r ∧ (∀ i ∈ ys, i ≤ 4) ∧
    (r%2=1 ∨ ∀ i, 0 < i → ys.count i%2=0) ∧
    ∃ V : Fin L.length → Finset (Fin ds.length),
      (∀ i, (univ.filter (fun j => i ∈ V j)).card = ds.get i) ∧
      (∀ j, (V j).card ≤ residual L j) ∧
      (∀ j ∈ occupied L, (V j).card = residual L j) ∧
      (∑ j, (residual L j - (V j).card)) = B

private theorem residue_sum (a b : ℕ) (xs ys : List ℕ) (f : ℕ → ℕ) :
    let L := (a::b::xs).zip (0::0::ys)
    (∑ j, f (residual L j)) = ((a::b::remain xs ys).map f).sum := by
  intro L
  let g : ℕ × ℕ → ℕ := fun p => f (p.1-p.2)
  have tail : ((xs.zip ys).map g) = (remain xs ys).map f := by
    induction xs generalizing ys with
    | nil => cases ys <;> rfl
    | cons h t ih =>
      cases ys with
      | nil => rfl
      | cons y l => simp only [List.zip_cons_cons,List.map_cons,remain,ih]; rfl
  rw [← List.sum_ofFn, show List.ofFn (fun j => f (residual L j)) = L.map g from
    List.ofFn_getElem_eq_map L g]
  simp only [L,List.zip_cons_cons,List.map_cons,tail]
  rfl

theorem pack_direct {μ : YoungDiagram} {r : ℕ} (H : directData r μ) : packedDirect μ r := by
  obtain ⟨a,b,B,raw,ys,A,C,cols,budget,pos,F,M,U,P,dummy,total,cuts⟩ := H
  refine ⟨a,b,B,raw,ys,A,C,cols,budget,pos,F,M,U,P,?_⟩
  let xs := skipColumn raw (paritySkip r)
  apply reserve_true (Demand.palette 12 8 r).get [a-3,b-2] xs ys dummy
  · rw [Demand.palette_as_fin]
    exact total.trans (by simpa [Nat.add_assoc,xs] using (residue_sum (a-3) (b-2) xs ys id).symm)
  · intro L T
    exact (cuts T).trans_eq (by
      simpa [L,xs,min_comm] using
        (residue_sum (a-3) (b-2) xs ys (min T.card)).symm)

def packedTwisted (μ : YoungDiagram) : Prop :=
  ∃ l ys : List ℕ, μ.rowLens = 11::11::11::11::11::l ∧
    Fits ys (l.map (min 4)) ∧ ys.sum = 19 ∧ (∀ i ∈ ys, i ≤ 4) ∧
    let w := 5::11::11::11::remain l ys
    let a := Demand.marked 12 19
    let b := Demand.other 12
    ∃ U : Option (Fin w.length) → Finset (Fin a.length),
    ∃ V : Option (Fin w.length) → Finset (Fin b.length),
      (∀ i, (univ.filter (fun j => i ∈ U j)).card = a.get i) ∧
      (∀ i, (univ.filter (fun j => i ∈ V j)).card = b.get i) ∧
      U none = ∅ ∧ (∀ j, (U j).card + (V j).card = j.elim 10 w.get)

private theorem list_mass (xs : List ℕ) (f : ℕ → ℕ) :
    (∑ j, f (xs.get j)) = (xs.map f).sum := by
  rw [← List.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map xs f)

theorem pack_twisted {μ : YoungDiagram} (size : μ.card = 116)
    (H : twistedData μ) : packedTwisted μ := by
  obtain ⟨l,ys,rows,F,M,U,K⟩ := H
  refine ⟨l,ys,rows,F,M,U,?_⟩
  let w := 5::11::11::11::remain l ys
  let a := Demand.marked 12 19
  let b := Demand.other 12
  let z : Option (Fin w.length) → ℕ := fun j => j.elim 10 w.get
  let g : Option (Fin w.length) → ℕ := fun j => j.elim 0 (fun _ => 4)
  have ord := μ.rowLens_sorted.pairwise
  rw [rows] at ord
  have cap : ∀ i ∈ l, i ≤ 11 := (List.pairwise_cons.mp ord.of_cons.of_cons.of_cons.of_cons).1
  have rem := (remain_data F 11 cap).1
  have area := μ.sum_rowLens_eq_card
  rw [rows,size] at area
  have mass : (∑ i, a.get i) + (∑ i, b.get i) = ∑ j, z j := by
    rw [Demand.sum_get,Demand.sum_get,Fintype.sum_option]
    change 41 + 49 = 10 + ∑ j, id (w.get j)
    rw [list_mass,List.map_id]
    simp only [w,List.sum_cons] at area ⊢
    omega
  have rank (P : Finset (Fin a.length)) (Q : Finset (Fin b.length)) :
      (∑ i ∈ P, a.get i) + (∑ i ∈ Q, b.get i) ≤
      ∑ j, min (z j) (min (g j) P.card + Q.card) := by
    have pa : P.card ≤ 4 := P.card_le_univ.trans (by simp [a,Demand.marked,Demand.four])
    have qb : Q.card ≤ b.length := by simpa using Q.card_le_univ
    have C := K P.card Q.card pa qb
    have D := Nat.add_le_add (sum_bound a [11,10,10,10] P)
      (sum_bound b [10,5,4,4,4,4,3,3,3,3,2,2,2] Q)
    refine D.trans (C.trans_eq ?_)
    rw [Fintype.sum_option]
    change _ = min 10 (min 0 P.card+Q.card) +
      ∑ j, min (w.get j) (min 4 P.card+Q.card)
    rw [min_eq_right pa,list_mass w (fun x => min x (P.card+Q.card))]
    simp only [w,List.map_cons,List.sum_cons,Nat.zero_min,Nat.zero_add]
    rw [show (fun x => min x (P.card+Q.card)) = min (P.card+Q.card) from
      funext (fun x => min_comm _ _)]
    omega
  obtain ⟨V,W,H₁,H₂,G,E⟩ := NarrowGate.fill_gates a.get b.get z g mass rank
  exact ⟨V,W,H₁,H₂,Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (G none)),E⟩

/-- The twelve outstanding pairs from the index-twelve classifier.
These concrete data give a certificate or a genuine integral packing
for every diagram in the residual band, including all rigid headers. -/
theorem residual_integral {n : ℕ} (hn : 65 ≤ n) (hm : parityIndex n = 12)
    (μ : YoungDiagram) (t : OAI.Saxl.Tableau n μ)
    (pair : (armRadius n,μ.colLen 3) ∈
      [(16,9),(16,10),(17,9),(17,10),(18,9),(18,10),(19,9),(19,10),
        (20,9),(20,10),(20,11),(20,12)])
    (cut : (∑ i ∈ range 2, μ.rowLen i) ≤ 22)
    (head : (∑ i ∈ range 4, μ.transpose.rowLen i) ≤ 2*armRadius n+19) :
    (∃ ps l lo, certified μ (armRadius n) ps l lo ∧ Clearance ps) ∨
      packedDirect μ (armRadius n) ∨ (armRadius n = 19 ∧ packedTwisted μ) := by
  have E := index_decomposition hn
  rw [hm] at E
  have size : μ.card = n := by simpa using (Fintype.card_congr t).symm
  have area : μ.card = 78+2*armRadius n := size.trans E
  simp only [sum_range_succ,sum_range_zero,zero_add,YoungDiagram.rowLen_transpose] at cut head
  have ranges : armRadius n ≤ 20 ∧ 9 ≤ μ.colLen 3 ∧ μ.colLen 3 ≤ 12 := by
    simp only [List.mem_cons,List.mem_nil_iff,or_false,Prod.mk.injEq] at pair
    omega
  obtain ⟨x,y,z,u,v,l,lower,C⟩ | D | ⟨rad,W⟩ :=
    residual_routes μ (armRadius n) ranges.1 area cut head ranges.2.1 ranges.2.2
  · exact Or.inl ⟨_,_,_,C,slots_clear x y z u v⟩
  · exact Or.inr (Or.inl (pack_direct D))
  · exact Or.inr (Or.inr ⟨rad,pack_twisted (by omega) W⟩)

#print axioms residual_integral
#print axioms pack_direct
#print axioms pack_twisted
end
end KiwiLean.S0047.TwelveResidual
