import KiwiLean.R412.SearchPriceGrid

/-! Complexity and readback of the complete weighted-distance table.
Every cell is added and every old-cell/edge combination is actually tested.
The reachable-state sentinel is eliminated before publishing a price. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.Routing.Frame.Stored

variable {X F : Type} [DecidableEq X]

def tableStep (n e N L : ℕ) :=
  let W := (n+1)*(L*N+2)
  let C := 20*(e+1)*(W+1)+10
  1+W*(C+3)+5*W+7

theorem toll_work (es : List (Toll X)) (vs : List X) (N L : ℕ) (y : X) (j : ℕ) (jl : j≤L) :
    (tollLayers es vs N y j).2≤2+j*tableStep vs.length es.length N L := by
  induction j with
  | zero => simp [tollLayers]
  | succ j ih =>
    let W := (vs.length+1)*(L*N+2)
    let C := 20*(es.length+1)*(W+1)+10
    let p := tollLayers es vs N y j
    let G := vs ×ˢ List.range ((j+1)*N+1)
    have pj : j≤L := by omega
    have yj := Nat.mul_le_mul_right N pj
    have kj := Nat.mul_le_mul_right N jl
    have prev : p.1.length≤W := (layer_len ..).trans (Nat.mul_le_mul_left _ (by omega))
    have gc : G.length≤W := by
      simp only [G,List.length_product,List.length_range]
      exact Nat.mul_le_mul (Nat.le_succ _) (by omega)
    have qcap (a : Entry X) : (queries es p.1 a).2≤C := (queries_work ..).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.succ_le_succ prev)) 10)
    have small : (retain (queries es p.1) G).2≤1+W*(C+3) :=
      (retain_work (queries es p.1) G C qcap).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ gc) 1)
    have copy : 5*(vs.length+1)*((j+1)*N+2)≤5*W := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right kj 2))
    have hp : p.2≤2+j*tableStep vs.length es.length N L := ih pj
    change p.2+(retain (queries es p.1) G).2+5*(vs.length+1)*((j+1)*N+2)+7≤_
    rw [Nat.succ_mul j (tableStep vs.length es.length N L)]
    change _≤2+(j*tableStep vs.length es.length N L+(1+W*(C+3)+5*W+7))
    omega

def minCell (cap : ℕ) (x : X) : List (Entry X) → ℕ×ℕ
  | [] => (cap+1,1)
  | (a,b)::r =>
    let v := minCell cap x r
    (if x=a then min b v.1 else v.1,v.2+4)

theorem min_threshold (l : List (Entry X)) (x : X) (cap k : ℕ) :
    (minCell cap x l).1≤k ↔ cap+1≤k ∨ ∃j,(x,j)∈l ∧ j≤k := by
  induction l with
  | nil => simp [minCell]
  | cons p l ih =>
    rcases p with ⟨a,b⟩
    by_cases h : x=a
    · rw [minCell]; dsimp only; rw [ite_eq_left h,min_le_iff,ih]
      subst a
      constructor
      · rintro (hb|hc|⟨j,hj,hk⟩)
        · exact .inr ⟨b,List.mem_cons_self ..,hb⟩
        · exact .inl hc
        exact .inr ⟨j,List.mem_cons_of_mem _ hj,hk⟩
      rintro (hc|⟨j,hj,hk⟩)
      · exact .inr (.inl hc)
      rcases List.mem_cons.mp hj with e|e
      · have ej : j=b := congrArg Prod.snd e
        exact .inl (ej ▸ hk)
      exact .inr (.inr ⟨j,e,hk⟩)
    rw [minCell]; dsimp only; rw [ite_eq_right h,ih]
    simp only [List.mem_cons,Prod.mk.injEq,h,false_and,false_or]

theorem min_work (l : List (Entry X)) (x : X) (cap : ℕ) :
    (minCell cap x l).2=1+4*l.length := by
  induction l with
  | nil => rfl
  | cons p l ih => rcases p with ⟨a,b⟩; change (minCell cap x l).2+4=1+4*(l.length+1); rw [ih]; omega

def priceCell (es : List (Toll X)) (vs : List X) (N k : ℕ) (x y : X) : ℕ×ℕ :=
  let l := tollLayers es vs N y k
  let m := minCell (k*N) x l.1
  (if m.1≤k*N then m.1 else 0,l.2+m.2+5)

variable [Fintype F] [Fintype X] (Z : Frame X F)

theorem price_reads (es : List (Toll X)) (vs : List X) (all : ∀u,u∈vs)
    (foreign : ∀u v c,(u,v,c)∈es ↔ Arc Z.net u v c) (N : ℕ) (fees : Z.Fees N) (x y : X) :
    (priceCell es vs N (Fintype.card X) x y).1=Z.price x y := by
  let k := Fintype.card X; let cap := k*N
  let l := (tollLayers es vs N y k).1
  let m := (minCell cap x l).1
  have law (j : ℕ) : (x,j)∈l ↔ j∈Z.totals x y :=
    (layer_reads Z es vs all foreign N fees y k x j).trans (Z.mem_totals x y j).symm
  have reach (q : ℕ) : m≤q ↔ cap+1≤q ∨ ∃a,a∈Z.totals x y ∧ a≤q := by
    change (minCell cap x l).1≤q ↔ _
    rw [min_threshold]; simp only [law]
  change (if m≤cap then m else 0)=Z.price x y
  rw [Frame.price]
  by_cases ok : (Z.totals x y).Nonempty
  · rw [dite_eq_left ok]
    let z := (Z.totals x y).min' ok
    have hz : z∈Z.totals x y := Finset.min'_mem _ _
    have zc : z≤cap := Z.cap fees ((Z.mem_totals x y z).mp hz)
    have mz : m≤z := (reach z).mpr (.inr ⟨z,hz,le_rfl⟩)
    have mc : m≤cap := mz.trans zc
    have zm : z≤m := by
      rcases (reach m).mp le_rfl with absurd|⟨p,hp,le⟩
      · omega
      exact (Finset.min'_le _ _ hp).trans le
    exact (ite_eq_left mc).trans (le_antisymm mz zm)
  · rw [dite_eq_right ok]
    have no : ¬m≤cap := by
      intro ma
      rcases (reach cap).mp ma with h|⟨p,hp,_⟩
      · omega
      exact ok ⟨p,hp⟩
    exact ite_eq_right no

omit [Fintype X] in
theorem priceCell_work (es : List (Toll X)) (vs : List X) (N k : ℕ) (x y : X) :
    (priceCell es vs N k x y).2≤2+k*tableStep vs.length es.length N k+
      (1+4*((vs.length+1)*(k*N+1)))+5 := by
  let l := tollLayers es vs N y k
  have A : l.2≤_ := toll_work es vs N k y k le_rfl
  have B : (minCell (k*N) x l.1).2≤1+4*((vs.length+1)*(k*N+1)) := by
    rw [min_work]; exact Nat.add_le_add_left (Nat.mul_le_mul_left 4 (layer_len ..)) 1
  exact Nat.add_le_add_right (Nat.add_le_add A B) 5

#print axioms toll_work
#print axioms price_reads
#print axioms priceCell_work
end KiwiLean.R412.Routing.Frame.Stored
