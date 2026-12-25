import KiwiLean.S0047.EnlargedTenWideCuts
import KiwiLean.S0047.EnlargedAdaptivePrefixBreak
import KiwiLean.S0047.EnlargedAdaptiveExactCorner
import KiwiLean.S0047.EnlargedMediumEighth

/-! At index ten, a wide target crossing the one-row reserve always
admits either a genuine marked band or the bottom-eight direct cuts.
No enumeration of target diagrams enters. -/
namespace KiwiLean.S0047.TenWide
noncomputable section
open OAI.Saxl OAI.Saxl.Columns OAI.UniversalTensorSquare Adaptive Marked
open ShortTail Greedy TwelveResidual YoungDiagram

def Direct (μ : YoungDiagram) (r : ℕ) : Prop :=
  ∃ (a b B : ℕ) (mid raw ys : List ℕ),
    let xs := skipColumn raw (paritySkip r)
    3 ≤ a ∧ 2 ≤ b ∧ mid.length = 6 ∧ a::b::(mid++raw) = μ.transpose.rowLens ∧
    B+5+deleted r raw = (staircase 8).card+r%2 ∧ r%2 ≤ deleted r raw ∧
    Fits ys (xs.map (min 4)) ∧ ys.sum = r ∧ (∀ i ∈ ys, i ≤ 4) ∧
    (r%2=1 ∨ ∀ j, 0 < j → ys.count j%2=0) ∧
    allCuts (Demand.palette 10 8 r) ((a-3)::(b-2)::mid) xs ys (remain xs ys) B

def Band (μ : YoungDiagram) (r : ℕ) : Prop :=
  ∃ (x y : ℕ) (l : List ℕ), μ = columnShape ((x+3)::(y+2)::l) ∧
    19 ≤ rowPrefix (columnShape (x::y::l)) 1 ∧ r ≤ bandCapacity (columnShape (x::y::l)) 1 8

private theorem six_prefix (xs : List ℕ) (ord : xs.Pairwise (· ≥ ·))
    (cap : ∀ i ∈ xs, i ≤ 6) (n : ℕ) (many : n ≤ xs.count 6) :
    ∃ ys, xs = List.replicate n 6 ++ ys := by
  induction n generalizing xs with
  | zero => exact ⟨xs,rfl⟩
  | succ n ih =>
    cases xs with
    | nil => simp at many
    | cons h xs =>
      have mem : 6 ∈ h::xs := by
        by_contra ne
        rw [List.count_eq_zero_of_not_mem ne] at many
        omega
      have A : h = 6 := by
        have U := cap h (by simp)
        obtain e|e := List.mem_cons.mp mem
        · exact e.symm
        · have := (List.pairwise_cons.mp ord).1 _ e;omega
      subst h
      rw [List.count_cons_self] at many
      obtain ⟨ys,E⟩ := ih xs ord.of_cons (fun i hi => cap i (by simp [hi])) (by omega)
      exact ⟨ys,by rw [List.replicate_succ,List.cons_append,E]⟩

private theorem unrestricted_load {xs : List ℕ} {r q : ℕ} (ru : r ≤ 17)
    (room : 8*q ≤ 2*r+19) (ord : xs.Pairwise (· ≥ ·)) (cap : ∀ i ∈ xs, i ≤ q)
    (mass : 36-r%2*q ≤ xs.sum) : Loaded xs r q := by
  by_cases last : r = 17 → xs.count 6 ≤ 4
  · exact wide_load ru room ord cap mass last
  push Not at last
  obtain ⟨rfl,many⟩ := last
  have mem : 6 ∈ xs := by
    by_contra ne
    rw [List.count_eq_zero_of_not_mem ne] at many
    omega
  have six : q = 6 := by have := cap _ mem;omega
  subst q
  obtain ⟨ys,E⟩ := six_prefix xs ord cap 5 many
  subst xs
  obtain ⟨F,L⟩ := loose_load ys 0 (Nat.zero_le _)
  have U := F.bounded (k:=4) (by intro i hi;obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi;exact min_le_left _ _)
  refine ⟨4::4::3::3::3::loose ys 0,?_,by simp [L],?_,Or.inl rfl,?_⟩
  · exact .cons (by decide) (.cons (by decide) (.cons (by decide)
      (.cons (by decide) (.cons (by decide) F))))
  · intro i hi
    simp only [List.mem_cons] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|h <;> first | decide | exact U i h
  · intro t
    by_cases small : t ≤ 4
    · change waste (6::6::6::6::6::ys) _ _ ≤ _
      simp only [waste,loose_zero]
      interval_cases t <;> decide
    · rw [waste_vanish _ _ 6 t cap (by omega)];exact Nat.zero_le _

set_option maxHeartbeats 600000 in
theorem direct_of_room {μ : YoungDiagram} {r a b : ℕ} {l : List ℕ}
    (rp : 5 ≤ r) (ru : r ≤ 17) (size : μ.card = 55+2*r)
    (H : (2,0) ∈ μ) (N : (1,1) ∈ μ)
    (eq : μ.transpose.rowLens = (a+3)::(b+2)::l)
    (lack : bandCapacity (columnShape (a::b::l)) 1 8 < r) : Direct μ r := by
  have head : rowPrefix μ.transpose 8 ≤ 2*r+19 := by
    obtain B|D := marked_capacity_alternative a b l r 1 8
    · omega
    rw [←sum_take_rows,eq]
    exact D.trans (by omega)
  obtain ⟨q,u,_,qp,S,_,_,cap,floor,_⟩ :=
    actual_prefix_break_at μ (by decide : 2 ≤ 8) head (by omega) H N
  let mid := l.take 6
  let raw := μ.transpose.rowLens.drop 8
  let pre := (a+3)::(b+2)::mid
  have E : μ.transpose.rowLens.take 8 = pre := by rw [eq];rfl
  have full : pre++raw = μ.transpose.rowLens := by rw [←E];exact List.take_append_drop ..
  have len : pre.length = 8 := by
    rw [←E,List.length_take]
    by_contra! h
    rw [←sum_take_rows,List.take_of_length_le (by omega),sum_rowLens_eq_card,card_transpose] at head
    omega
  have ml : mid.length = 6 := by simp only [pre,List.length_cons] at len;omega
  have total : pre.sum+raw.sum = 55+2*r := by
    rw [←List.sum_append,full,sum_rowLens_eq_card,card_transpose,size]
  have area : pre.sum ≤ 2*r+19 := by rw [←E,sum_take_rows];exact head
  have room : roomAt 1 (a::b::mid) < r := (prefix_room_at (a::b::l) 1 8).trans_lt lack
  have ord : raw.Pairwise (· ≥ ·) :=
    μ.transpose.rowLens_sorted.pairwise.sublist (List.drop_sublist 8 _)
  let xs := skipColumn raw (paritySkip r)
  have xsOrd : xs.Pairwise (· ≥ ·) := by
    unfold xs skipColumn paritySkip
    split
    · exact ord.sublist (List.eraseIdx_sublist ..)
    · exact ord
  have pos : ∀ i ∈ raw, 0 < i := fun i hi => μ.transpose.pos_of_mem_rowLens i
    (by rw [←full];exact List.mem_append_right _ hi)
  rw [E] at floor
  let z := deleted r raw
  have parity : xs.sum + z = raw.sum := parity_mass r raw
  obtain ⟨cost,price,xc⟩ := Medium.deleted_cost r raw cap
  change z ≤ q at cost
  change z ≤ r%2*q at price
  have zp : r%2 ≤ z := by
    by_cases odd : r%2 = 1
    · cases e : raw with
      | nil => rw [e,List.sum_nil] at total;omega
      | cons h t =>
        have A := pos h (by rw [e];simp)
        simp only [z,e,deleted,odd,ite_true,List.headD_cons];omega
    · omega
  obtain ⟨ys,F,M,U,P,W⟩ := unrestricted_load ru S xsOrd xc (by omega)
  obtain ⟨rem,rc⟩ := remain_data F q xc
  let B := 31+r%2-z
  change (remain xs ys).sum + ys.sum = xs.sum at rem
  have pay : B+5+z = 36+r%2 := by unfold B;omega
  have tally : B+(Demand.palette 10 8 r).sum = (a::b::mid).sum+(remain xs ys).sum := by
    have base : (a::b::mid).sum+5 = pre.sum := by simp only [pre,List.sum_cons];omega
    rw [Demand.palette,List.sum_append,Demand.four_sum]
    change B+(0+(19+r-r%2)) = _
    omega
  refine ⟨a+3,b+2,B,mid,raw,ys,by omega,by omega,ml,full,by rw [staircase_card];exact pay,
    zp,F,M,U,P,?_⟩
  exact wide_cuts rp ru qp S (floor _ (by simp [pre])) (floor _ (by simp [pre])) ml
    (fun i hi => floor i (by simp [pre,hi])) room (by omega) W rc (by change 36-r-r%2*q ≤ (remain xs ys).sum;omega) tally

theorem wide_routes {μ : YoungDiagram} {r : ℕ}
    (rp : 5 ≤ r) (ru : r ≤ 17) (size : μ.card = 55+2*r)
    (width : 20 ≤ μ.rowLen 0) (H : (2,0) ∈ μ) (N : (1,1) ∈ μ) :
    Band μ r ∨ Direct μ r := by
  have P : 3 ≤ μ.colLen 0 := mem_iff_lt_colLen.mp H
  have Q : 2 ≤ μ.colLen 1 := mem_iff_lt_colLen.mp N
  obtain ⟨k,E⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ μ.rowLen 0)
  let l := (List.range k).map fun i => μ.colLen (2+i)
  have C : μ.transpose.rowLens = μ.colLen 0::μ.colLen 1::l := by
    rw [←true_columns,E,List.range_add,List.map_append,List.map_map];rfl
  let x := μ.colLen 0-3
  let y := μ.colLen 1-2
  have eq : μ.transpose.rowLens = (x+3)::(y+2)::l := by
    simpa only [x,y,Nat.sub_add_cancel P,Nat.sub_add_cancel Q] using C
  have orig : μ = columnShape ((x+3)::(y+2)::l) := by rw [←eq,Shape.original_columns]
  by_cases good : r ≤ bandCapacity (columnShape (x::y::l)) 1 8
  · left
    refine ⟨x,y,l,orig,?_,good⟩
    have e : rowPrefix μ 1 = μ.rowLen 0 := by simp [rowPrefix]
    have stronger : 21 ≤ μ.rowLen 0 ∨ 0 < x := by
      by_cases tall : 4 ≤ μ.colLen 0
      · right;unfold x;omega
      have mass := rowPrefix_eq_card μ (by omega : μ.colLen 0 ≤ 3)
      simp only [rowPrefix,Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at mass
      have A := μ.rowLen_anti 0 1 (by decide)
      have B := μ.rowLen_anti 0 2 (by decide)
      omega
    nth_rw 1 [orig] at e
    rw [rowsum_columns] at e
    rw [rowsum_columns]
    simp only [List.map_cons,List.sum_cons] at e ⊢
    omega
  · exact Or.inr (direct_of_room rp ru size H N eq (by omega))

theorem wide_index {n : ℕ} (hn : 65 ≤ n) (hm : parityIndex n = 10)
    {μ : YoungDiagram} (t : Tableau n μ) (width : 20 ≤ μ.rowLen 0)
    (H : (2,0) ∈ μ) (N : (1,1) ∈ μ) : Band μ (armRadius n) ∨ Direct μ (armRadius n) := by
  have W := (index_radius_window hn).2 (by rw [hm])
  have E := index_decomposition hn
  rw [hm] at W E
  change n = 55+2*armRadius n at E
  have size : μ.card = n := by simpa using (Fintype.card_congr t).symm
  exact wide_routes (by omega) (by omega) (size.trans E) width H N

#print axioms wide_routes
#print axioms wide_index
end
end KiwiLean.S0047.TenWide
