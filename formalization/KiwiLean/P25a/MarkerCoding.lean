import KiwiLean.P25a.LateMarkers

/-! R407. Thin a late-column table so every earlier column has the
same responses on each later cell, for all retained row choices.
Pair each retained column with its successor. Activity followed by
inactivity now tests the exact row and column with two anchors. -/

namespace KiwiLean.P25a.NoPairCoding
open Finset KiwiLean.R418
set_option autoImplicit false

private theorem color_pairs (γ : Type) [Fintype γ] (m : ℕ) :
    ∃ n ≥ m, ∀ C : Fin n → Fin n → γ, ∃ d : Fin m ↪o Fin n,
      ∀ i j k l, i < j → k < l → C (d i) (d j) = C (d k) (d l) := by
  classical
  obtain ⟨N,hn⟩ := KiwiLean.R052.ramsey ℕ (Fintype.card γ) 2 m
  let n := N + m
  refine ⟨n,Nat.le_add_left _ _,fun C => ?_⟩
  let code (i j : ℕ) := if hi : i < n then if hj : j < n then
    (Fintype.equivFin γ (C ⟨i,hi⟩ ⟨j,hj⟩)).val else 0 else 0
  let lab (s : Finset ℕ) := if h : s.Nonempty then code (s.min' h) (s.max' h) else 0
  have cap (s) : lab s ≤ Fintype.card γ := by
    simp only [lab,code]
    split_ifs <;> first | exact Nat.zero_le _ | exact (Fin.isLt _).le
  obtain ⟨U,sub,size,col,hcol⟩ := hn (range n) (by simp [n]) lab (fun s _ _ => cap s)
  obtain ⟨V,vu,hv⟩ := exists_subset_card_eq size
  let p := V.orderEmbOfFin hv
  have inU (i) : p i ∈ U := vu (V.orderEmbOfFin_mem hv i)
  have bound (i) : p i < n := mem_range.mp (sub (inU i))
  let d : Fin m ↪o Fin n := .ofStrictMono (fun i => ⟨p i,bound i⟩)
    (fun _ _ lt => p.strictMono lt)
  have eq (i j) (lt : i < j) : (Fintype.equivFin γ (C (d i) (d j))).val = col := by
    have pq := p.strictMono lt
    have h := hcol {p i,p j} (insert_subset (inU i) (singleton_subset_iff.mpr (inU j)))
      (by simp [pq.ne])
    change (Fintype.equivFin γ (C ⟨p i,bound i⟩ ⟨p j,bound j⟩)).val = col
    simpa only [lab,dite_eq_left (insert_nonempty _ _),min'_pair,max'_pair,
      min_eq_left pq.le,max_eq_right pq.le,code,dite_eq_left (bound i),dite_eq_left (bound j)]
      using h
  exact ⟨d,fun i j k l a b =>
    (Fintype.equivFin γ).injective (Fin.ext ((eq _ _ a).trans (eq _ _ b).symm))⟩

variable {α : Type*} {G : GroupOn α} [DecidableEq α] [Infinite α]

theorem no_marker (h : NoPairCoding G Set.univ) (oligo : ∀ n, Finite (TupleOrbits G α n))
    {F : Finset α} (A : DiagonalMarkerFamily G F) : False := by
  classical
  let test (r : Fin A.width → α) (c : Fin 2 → α) (z : α) :=
    A.test r z (c 0) ∧ ¬ A.test r z (c 1)
  apply h F test
  · intro g fg r c z
    exact and_congr (A.invariant g fg r z (c 0)) (not_congr (A.invariant g fg r z (c 1)))
  intro m
  obtain ⟨n,size,thin⟩ := color_pairs (Fin m → Fin m → Bool) (m + m)
  obtain ⟨T⟩ := late_marker_table A oligo h n
  let e : Fin m ↪ Fin n := Fin.castLEEmb ((Nat.le_add_right _ _).trans size)
  let pick (i j : Fin n) (r s : Fin m) :=
    A.test (T.left (e r)) (T.cell (j,e s)) (T.right i)
  obtain ⟨d,constant⟩ := thin (fun i j r s => decide (pick i j r s))
  let u (i : Fin m) : Fin (m+m) := ⟨2*i.val,by omega⟩
  let v (i : Fin m) : Fin (m+m) := ⟨2*i.val+1,by omega⟩
  have uv (i) : u i < v i := Nat.lt_succ_self _
  have gap (i j) (lt : i < j) : v i < u j := by
    change 2*i.val+1 < 2*j.val
    omega
  let cols (i : Fin m) (t : Fin 2) := if t = 0 then T.right (d (u i)) else T.right (d (v i))
  refine ⟨T.left ∘ e,cols,fun z => T.cell (d (u z.2),e z.1),fun _ => Set.mem_univ _,?_⟩
  rintro r i ⟨s,j⟩
  change pick (d (u i)) (d (u j)) r s ∧ ¬ pick (d (v i)) (d (u j)) r s ↔ (s,j) = (r,i)
  constructor
  · rintro ⟨on,off⟩
    rcases lt_trichotomy i j with lt|rfl|lt
    · have eq := congrFun (congrFun (constant (u i) (u j) (v i) (u j)
        ((uv i).trans (gap i j lt)) (gap i j lt)) r) s
      exact (off (of_decide_eq_true (eq.symm.trans (decide_eq_true on)))).elim
    · exact Prod.ext (e.injective ((T.active (d (u i),e s) (e r)).mp on).symm) rfl
    · exact (T.late (d (u j),e s) _ _ (d.strictMono ((uv j).trans (gap j i lt))) on).elim
  · intro eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨(T.active (d (u j),e s) (e s)).mpr rfl,T.late _ _ _ (d.strictMono (uv j))⟩

#print axioms no_marker
end KiwiLean.P25a.NoPairCoding
