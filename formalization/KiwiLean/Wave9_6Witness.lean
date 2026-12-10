module

public import KiwiLean.Wave9_6WitnessPaths
public import Mathlib.Logic.Equiv.Fin.Rotate

/-! Extend the odd core through each matching edge and designate those traversals. -/
@[expose] public section
namespace KiwiLean.Wave9_6

open Finset SimpleGraph
variable {V : Type*} {G : ColourGraph V} {C D : ColourComponent V}

private def Traversed {H : SimpleGraph V} {x y : V} (w : H.Walk x y) (e : V × V) : Prop :=
  ∃ i < w.length, w.getVert i = e.1 ∧ w.getVert (i+1) = e.2

private theorem Traversed.append_left {H : SimpleGraph V} {x y z : V}
    {p : H.Walk x y} (q : H.Walk y z) {e : V × V} (h : Traversed p e) :
    Traversed (p.append q) e := by
  obtain ⟨i,hi,hx,hy⟩ := h
  refine ⟨i,by rw [Walk.length_append]; omega,?_,?_⟩
  · rwa [Walk.getVert_append',ite_eq_left (by omega : i ≤ p.length)]
  · rwa [Walk.getVert_append',ite_eq_left (by omega : i+1 ≤ p.length)]

private theorem Traversed.append_right {H : SimpleGraph V} {x y z : V}
    (p : H.Walk x y) {q : H.Walk y z} {e : V × V} (h : Traversed q e) :
    Traversed (p.append q) e := by
  obtain ⟨i,hi,hx,hy⟩ := h
  refine ⟨p.length+i,by rw [Walk.length_append]; omega,?_,?_⟩
  · rwa [Walk.getVert_append,ite_eq_right (by omega : ¬p.length+i < p.length),
      show p.length+i-p.length = i by omega]
  · rwa [Walk.getVert_append,ite_eq_right (by omega : ¬p.length+i+1 < p.length),
      show p.length+i+1-p.length = i+1 by omega]

private theorem excursions [Fintype V] {s : V} (hs : s ∈ C.carrier G)
    (l : List (V × V)) (hl : ∀ e ∈ l, C.rel G e.1 e.2) :
    ∃ w : (C.graph G).Walk s s, w.length ≤ l.length*(2*Fintype.card V+2) ∧
      w.length % 2 = 0 ∧ ∀ e ∈ l, Traversed w e := by
  induction l with
  | nil => exact ⟨.nil,by simp,by simp,by simp⟩
  | cons e l ih =>
    have he : (C.graph G).Adj e.1 e.2 := hl e (List.mem_cons_self)
    obtain ⟨p,hp⟩ := C.short_path hs he.1
    obtain ⟨q,hq,hpar,hvis⟩ := ih (fun t ht => hl t (List.mem_cons_of_mem e ht))
    let w := (p.append (he.toWalk.append he.symm.toWalk)).append p.reverse
    have hw : w.length = 2*p.length+2 := by
      change ((p.append (he.toWalk.append he.symm.toWalk)).append p.reverse).length = _
      simp only [Walk.length_append,Walk.length_reverse,SimpleGraph.Adj.length_toWalk]
      omega
    have own : Traversed he.toWalk e := ⟨0,by simp,by simp,by simp⟩
    refine ⟨w.append q,?_,?_,?_⟩
    · rw [Walk.length_append,hw,List.length_cons,Nat.add_mul,one_mul]
      omega
    · rw [Walk.length_append,hw]
      omega
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact (((own.append_left _).append_right p).append_left _).append_left _
      · exact (hvis t ht).append_right w

/-- The witness length is uniformly bounded in the reduced graph order. -/
def reducedWitnessBound (r : ℕ) : ℕ := 2*r + r*r*(2*r+2)

private theorem rotate_value {n : ℕ} (i : Fin n) :
    (finRotate n i).val = if i.val+1<n then i.val+1 else 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    by_cases hi : i.val<n
    · have h : i = ⟨i.val,hi.trans_le n.le_succ⟩ := rfl
      conv_lhs => rw [h,finRotate_of_lt hi]
      simp [hi]
    · have hi' : i = Fin.last n := Fin.ext (by simp; omega)
      simp [hi']

private theorem stitched_witness [DecidableEq V] {s t : V} (p : (C.graph G).Walk s t)
    (q : (D.graph G).Walk t s) (ho : (p.length+q.length)%2=1) :
    ∃ w : Fin (p.length+q.length) → V, ∃ edge : Fin (p.length+q.length) → Fin 3,
      3 ≤ p.length+q.length ∧
      (∀ i, G.colour (w i) (w (finRotate _ i)) = some (edge i)) ∧
      ((univ.filter fun i => edge i ≠ edge (finRotate _ i)).card ≤ 2) ∧
      (∀ e, Traversed p e ∨ Traversed q e →
        ∃ i, w i = e.1 ∧ w (finRotate _ i) = e.2) := by
  classical
  let n := p.length + q.length
  let a (i : ℕ) := if i < p.length then p.getVert i else q.getVert (i-p.length)
  let w (i : Fin n) := a i.val
  let edge (i : Fin n) := if i.val < p.length then C.c else D.c
  have left {i : ℕ} (hi : i ≤ p.length) : a i = p.getVert i := by
    dsimp [a]
    split
    · rfl
    · rename_i hh
      obtain rfl : i = p.length := by omega
      simp
  have right {i : ℕ} (hi : p.length ≤ i) : a i = q.getVert (i-p.length) := by
    simp [a,show ¬i < p.length by omega]
  have closes : a n = a 0 := by
    rw [left (Nat.zero_le _),right (by dsimp [n]; omega : p.length ≤ n)]
    simp [n]
  have succ_eq (i : Fin n) : w (finRotate n i) = a (i.val+1) := by
    dsimp [w]
    rw [rotate_value]
    split
    · rfl
    · rename_i hi
      obtain he : i.val+1=n := by have := i.isLt; omega
      rw [he,closes]
  have col (i : Fin n) : G.colour (w i) (w (finRotate n i)) = some (edge i) := by
    rw [succ_eq]
    change G.colour (a i.val) (a (i.val+1)) = some (edge i)
    by_cases hi : i.val < p.length
    · rw [left (by omega),left (by omega)]
      simpa only [edge,ite_eq_left hi,ColourGraph.adj] using (p.adj_getVert_succ hi).2
    · rw [right (by omega),right (by omega)]
      have hi' : i.val-p.length < q.length := by have := i.isLt; dsimp [n] at this; omega
      rw [show i.val+1-p.length=i.val-p.length+1 by omega]
      simpa only [edge,ite_eq_right hi,ColourGraph.adj] using (q.adj_getVert_succ hi').2
  have n3 : 3 ≤ n := by
    by_contra! hs
    have n1 : n=1 := by change n%2=1 at ho; omega
    let i : Fin n := ⟨0,by omega⟩
    have r : finRotate n i = i := Fin.ext (by rw [rotate_value]; simp [i,n1])
    have impossible := col i
    rw [r,G.diag] at impossible
    simp at impossible
  refine ⟨w,edge,n3,col,?_,?_⟩
  · let bad : Finset (Fin n) := univ.filter fun i => edge i ≠ edge (finRotate n i)
    have bounds : bad.image Fin.val ⊆ ({p.length-1,n-1} : Finset ℕ) := by
      intro k hk
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
      have hc := (mem_filter.mp hi).2
      simp only [mem_insert,mem_singleton]
      by_cases hr : i.val+1=n
      · exact Or.inr (by omega)
      · left
        have hr' : i.val+1<n := by have := i.isLt; omega
        dsimp [edge] at hc
        rw [rotate_value,ite_eq_left hr'] at hc
        by_contra! hb
        by_cases hi' : i.val < p.length
        · rw [ite_eq_left hi',ite_eq_left (by omega : i.val+1<p.length)] at hc
          exact hc rfl
        · rw [ite_eq_right hi',ite_eq_right (by omega : ¬i.val+1<p.length)] at hc
          exact hc rfl
    change bad.card ≤ 2
    rw [← card_image_of_injective bad Fin.val_injective]
    exact (card_le_card bounds).trans (by simpa using card_insert_le (p.length-1) ({n-1} : Finset ℕ))
  · intro e he
    rcases he with ⟨i,hi,hx,hy⟩ | ⟨i,hi,hx,hy⟩
    · let j : Fin n := ⟨i,by dsimp [n]; omega⟩
      refine ⟨j,?_,?_⟩
      · simpa only [w,j,left (by omega : i ≤ p.length)] using hx
      · rw [succ_eq]
        simpa only [j,left (by omega : i+1 ≤ p.length)] using hy
    · let j : Fin n := ⟨p.length+i,by dsimp [n]; omega⟩
      refine ⟨j,?_,?_⟩
      · simpa only [w,j,right (by omega : p.length ≤ p.length+i),
          show p.length+i-p.length=i by omega] using hx
      · rw [succ_eq]
        simpa only [j,right (by omega : p.length ≤ p.length+i+1),
          show p.length+i+1-p.length=i+1 by omega] using hy

/-- An eligible reduced component pair and a matching give a uniformly bounded
odd closed walk with at most two colour changes. Its marked traversals are
exactly the ordered matching edges, so their pairs of clusters are disjoint. -/
theorem reduced_odd_witness [Fintype V] [DecidableEq V] {M : Finset (V × V)}
    (h : EligiblePair G C D) (hM : IsMatching (componentUnion G C D) M) :
    ∃ n, 3 ≤ n ∧ n % 2 = 1 ∧ n ≤ reducedWitnessBound (Fintype.card V) ∧
      ∃ w : Fin n → V, ∃ edge : Fin n → Fin 3, ∃ marks : Finset (Fin n),
        marks.card = M.card ∧
        (∀ i, G.colour (w i) (w (finRotate n i)) = some (edge i)) ∧
        ((univ.filter fun i => edge i ≠ edge (finRotate n i)).card ≤ 2) ∧
        (∀ i ∈ marks, ∀ j ∈ marks, i ≠ j →
          Disjoint (ends (w i,w (finRotate n i))) (ends (w j,w (finRotate n j)))) ∧
        marks.image (fun i => (w i,w (finRotate n i))) = M := by
  classical
  obtain ⟨s,t,hsC,hsD,htC,htD,p,q,hbound,ho⟩ := eligible_odd_core h
  let L := M.filter (fun e => C.rel G e.1 e.2)
  let R := M.filter (fun e => ¬C.rel G e.1 e.2)
  have hr (e : V × V) (he : e ∈ R) : D.rel G e.1 e.2 := by
    obtain ⟨hm,hn⟩ := mem_filter.mp he
    exact ((hM.1 e hm).1).resolve_left hn
  obtain ⟨x,hx,hparX,hvx⟩ := excursions hsC L.toList
    (by intro e he; exact (mem_filter.mp (mem_toList.mp he)).2)
  obtain ⟨y,hy,hparY,hvy⟩ := excursions htD R.toList
    (fun e he => hr e (mem_toList.mp he))
  let p' := x.append p
  let q' := y.append q
  let n := p'.length+q'.length
  have hpn : n%2=1 := by
    dsimp [n,p',q']
    simp only [Walk.length_append]
    omega
  have hn : n ≤ reducedWitnessBound (Fintype.card V) := by
    have cardLR : L.card + R.card = M.card := card_filter_add_card_filter_not _
    have cardM : M.card ≤ Fintype.card V * Fintype.card V := by
      simpa [Fintype.card_prod] using M.card_le_univ
    rw [length_toList] at hx hy
    have cards := Nat.mul_le_mul_right (2*Fintype.card V+2) cardM
    rw [← cardLR,Nat.add_mul] at cards
    dsimp [n,p',q',reducedWitnessBound]
    simp only [Walk.length_append]
    omega
  have hall (e : V × V) (he : e∈M) : Traversed p' e ∨ Traversed q' e := by
    by_cases hc : C.rel G e.1 e.2
    · exact Or.inl ((hvx e (mem_toList.mpr (mem_filter.mpr ⟨he,hc⟩))).append_left p)
    · exact Or.inr ((hvy e (mem_toList.mpr (mem_filter.mpr ⟨he,hc⟩))).append_left q)
  obtain ⟨w,edge,hn3,hcol,hchanges,hv⟩ := stitched_witness p' q' hpn
  let atIndex (i : Fin n) := (w i,w (finRotate n i))
  have existsIndex (e : ↥M) : ∃ i, atIndex i = e.val := by
    obtain ⟨i,hi₁,hi₂⟩ := hv e (hall e e.property)
    exact ⟨i,Prod.ext hi₁ hi₂⟩
  let mark (e : ↥M) := Classical.choose (existsIndex e)
  have mark_spec (e : ↥M) : atIndex (mark e) = e.val := Classical.choose_spec (existsIndex e)
  have mark_inj : Function.Injective mark := by
    intro e f hf
    exact Subtype.ext ((mark_spec e).symm.trans (hf ▸ mark_spec f))
  let marks := univ.image mark
  refine ⟨n,hn3,hpn,hn,w,edge,marks,?_,hcol,hchanges,?_,?_⟩
  · simp [marks,card_image_of_injective _ mark_inj]
  · intro i hi j hj hij
    obtain ⟨e,he,rfl⟩ := mem_image.mp hi
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hj
    change Disjoint (ends (atIndex (mark e))) (ends (atIndex (mark f)))
    rw [mark_spec,mark_spec]
    exact hM.2 e.property f.property (by
      intro heq
      exact hij (congrArg mark (Subtype.ext heq)))
  · ext e
    change e ∈ marks.image atIndex ↔ _
    constructor
    · intro he
      obtain ⟨j,hj,rfl⟩ := mem_image.mp he
      obtain ⟨f,hf,rfl⟩ := mem_image.mp hj
      rw [mark_spec]
      exact f.property
    · intro he
      let f : ↥M := ⟨e,he⟩
      exact mem_image.mpr ⟨mark f,mem_image_of_mem _ (mem_univ _),mark_spec f⟩

#print axioms reduced_odd_witness

end KiwiLean.Wave9_6
