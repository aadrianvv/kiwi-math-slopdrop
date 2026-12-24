import KiwiLean.R412.SearchPriceEdges

/-! A capped, fully materialized dynamic program for the physical toll
verifier. The table enumerates vertices and *potentials*, not walks or
subsets. It runs with the same caps even on unsuccessful layouts. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.Routing.Frame.Stored

variable {X F : Type} [DecidableEq X]

def probe {α : Type} (p : α → Bool) : List α → Bool×ℕ
  | [] => (false,1)
  | a::r => if p a then (true,2) else let z := probe p r; (z.1,z.2+2)

theorem probe_true {α : Type} (p : α → Bool) (l : List α) :
    (probe p l).1=true ↔ ∃a∈l,p a=true := by
  induction l with
  | nil => simp [probe]
  | cons a r h => cases e : p a <;> simp [probe,e,h]

theorem probe_work {α : Type} (p : α → Bool) (l : List α) :
    (probe p l).2≤2*l.length+1 := by
  induction l with
  | nil => simp [probe]
  | cons a r h => cases e : p a <;> simp [probe,e] <;> omega

abbrev Toll (X : Type) := X×X×ℕ
abbrev Entry (X : Type) := X×ℕ

def queries (edges : List (Toll X)) (old : List (Entry X)) (p : Entry X) : Bool×ℕ :=
  let same := probe (fun q => decide (q=p)) old
  let pairs := edges ×ˢ old
  let ne := probe (fun z : Toll X×Entry X =>
    decide (z.1.1=p.1 ∧ z.1.2.1=z.2.1 ∧ p.2=z.1.2.2+z.2.2)) pairs
  (same.1 || ne.1,same.2+ne.2+10*(edges.length+1)*(old.length+1)+7)

theorem queries_true (edges : List (Toll X)) (old : List (Entry X)) (x : X) (k : ℕ) :
    (queries edges old (x,k)).1=true ↔ (x,k)∈old ∨
      ∃z a b,(x,z,a)∈edges ∧ (z,b)∈old ∧ k=a+b := by
  simp only [queries,Bool.or_eq_true,probe_true,decide_eq_true_eq]
  constructor
  · rintro (⟨q,hq,rfl⟩|⟨⟨⟨u,v,c⟩,s,d⟩,hp,hu,hv,hk⟩)
    · exact .inl hq
    · change u=x at hu; change v=s at hv; subst x; subst s
      have h:=List.mem_product.mp hp
      exact .inr ⟨_,_,_,h.1,h.2,hk⟩
  rintro (h|⟨v,a,b,e,s,k⟩)
  · exact .inl ⟨_,h,rfl⟩
  · exact .inr ⟨((x,v,a),v,b),List.mem_product.mpr ⟨e,s⟩,rfl,rfl,k⟩

theorem queries_work (edges : List (Toll X)) (old : List (Entry X)) (p : Entry X) :
    (queries edges old p).2≤20*(edges.length+1)*(old.length+1)+10 := by
  unfold queries
  have P := probe_work (fun q => decide (q=p)) old
  have Q := probe_work (fun z : Toll X×Entry X =>
    decide (z.1.1=p.1 ∧ z.1.2.1=z.2.1 ∧ p.2=z.1.2.2+z.2.2)) (edges ×ˢ old)
  rw [List.length_product] at Q; nlinarith [Nat.zero_le (edges.length*old.length)]

def retain {α : Type} (c : α → Bool×ℕ) : List α → List α×ℕ
  | [] => ([],1)
  | a::r => let v := c a; let s := retain c r
            (if v.1 then a::s.1 else s.1, v.2+s.2+3)

theorem retain_mem {α : Type} (c : α → Bool×ℕ) (l : List α) (x : α) :
    x∈(retain c l).1 ↔ x∈l ∧ (c x).1=true := by
  induction l with
  | nil => simp [retain]
  | cons a l ih =>
    cases h : (c a).1 <;> simp [retain,h,ih] <;> grind

theorem retain_len {α : Type} (c : α → Bool×ℕ) (l : List α) :
    (retain c l).1.length≤l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : (c a).1 <;> simp [retain,h] <;> omega

theorem retain_work {α : Type} (c : α → Bool×ℕ) (l : List α) (k : ℕ) (h : ∀u,(c u).2≤k) :
    (retain c l).2≤1+l.length*(k+3) := by
  induction l with
  | nil => simp [retain]
  | cons u l ih =>
    change (c u).2+(retain c l).2+3≤1+(l.length+1)*(k+3)
    rw [Nat.succ_mul]; have := h u; omega

def tollLayers (edges : List (Toll X)) (vertices : List X) (N : ℕ) (y : X) : ℕ → List (Entry X)×ℕ
  | 0 => ([(y,0)],2)
  | j+1 =>
    let p := tollLayers edges vertices N y j
    let grid := vertices ×ˢ List.range ((j+1)*N+1)
    let z := retain (queries edges p.1) grid
    (z.1,p.2+z.2+5*(vertices.length+1)*((j+1)*N+2)+7)

theorem layer_len (edges : List (Toll X)) (vertices : List X) (N : ℕ) (y : X) (j : ℕ) :
    (tollLayers edges vertices N y j).1.length≤(vertices.length+1)*(j*N+1) := by
  cases j with
  | zero => simp [tollLayers]
  | succ j =>
    apply (retain_len ..).trans
    simp only [List.length_product,List.length_range]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)

variable [Fintype F] [Fintype X] (Z : Frame X F)

theorem layer_reads (edges : List (Toll X)) (vertices : List X) (hv : ∀x,x∈vertices)
    (foreign : ∀ x z a,(x,z,a)∈edges ↔ Arc Z.net x z a) (N : ℕ) (fees : Z.Fees N)
    (y : X) (j : ℕ) (x : X) (k : ℕ) :
    (x,k)∈(tollLayers edges vertices N y j).1 ↔ (x,k)∈Z.layer y j := by
  induction j generalizing x k with
  | zero => simp [tollLayers,Frame.layer]
  | succ n ih =>
    rw [tollLayers,retain_mem,List.mem_product,List.mem_range]
    rw [queries_true,Z.mem_layer]
    constructor
    · rintro ⟨_,h⟩
      rcases h with old|⟨z,a,b,he,hp,hn⟩
      · exact .inl ((ih ..).mp old)
      exact .inr ⟨z,a,b,(foreign ..).mp he,(ih ..).mp hp,hn⟩
    · intro step
      have lim := Z.cap fees (Z.mem_layer.mpr step)
      refine ⟨⟨hv x,Nat.lt_succ_of_le lim⟩,?_⟩
      rcases step with old|⟨z,a,b,he,hp,hn⟩
      · exact .inl ((ih ..).mpr old)
      exact .inr ⟨z,a,b,(foreign ..).mpr he,(ih ..).mpr hp,hn⟩

#print axioms layer_reads
#print axioms queries_work
end KiwiLean.R412.Routing.Frame.Stored
