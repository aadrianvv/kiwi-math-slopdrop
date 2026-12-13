module

public import KiwiLean.R052.OrderedGeometry

@[expose] public section

open Finset Module
namespace KiwiLean.R052

noncomputable section
open scoped Classical
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- All points inside a class hole except its vertices form a closed subset
of the ambient point set. -/
private theorem closed_nonvertices {P A Z : Finset V} (za : Z ⊆ A)
    (hole : EmptyOn (ambient A) Z) :
    (ambient P).cl ((ambient P).cl Z \ Z) ⊆ (ambient P).cl Z \ Z := by
  intro x hx
  refine mem_sdiff.mpr ⟨(ambient P).trans sdiff_subset hx, fun xz => ?_⟩
  apply ambient_extreme (P := P) xz
  · intro hm
    exact notMem_erase x Z (hole _ (erase_subset ..) (mem_cl.mpr ⟨za xz,(mem_cl.mp hm).2⟩))
  apply (ambient P).mono _ hx
  intro y hy
  obtain ⟨hm,hz⟩ := mem_sdiff.mp hy
  exact mem_erase.mpr ⟨fun e => hz (e.symm ▸ xz),hm⟩

/-- Each failed block of n vertices consumes a distinct extra point. -/
private theorem few_nonvertices {P A : Finset V} (ap : A ⊆ P) (n m : ℕ)
    {Z : Finset V} (za : Z ⊆ A) (hole : EmptyOn (ambient A) Z)
    (big : n*m ≤ Z.card) (few : ((ambient P).cl Z \ Z).card < m) :
    ∃ S ⊆ P, S.card = n ∧ EmptyOn (ambient P) S := by
  induction m generalizing Z with
  | zero => omega
  | succ m ih =>
    rw [Nat.mul_succ,Nat.add_comm] at big
    obtain ⟨L,R,_,dis,lc,rc,B,bz,bl,bc,D,dz,dr,dc⟩ :=
      split_ambient P Z (za.trans ap) n (n*m) big
    have extra {T : Finset V} (tz : T ⊆ Z) {x : V} (hx : x ∈ (ambient P).cl T)
        (out : x ∉ T) : x ∈ (ambient P).cl Z \ Z :=
      mem_sdiff.mpr ⟨(ambient P).mono tz hx, fun xz =>
        out (hole T tz (mem_cl.mpr ⟨za xz,(mem_cl.mp hx).2⟩))⟩
    by_cases ok : EmptyOn (ambient P) B
    · exact ⟨B,(bz.trans za).trans ap,bc,ok⟩
    unfold EmptyOn at ok
    push Not at ok
    obtain ⟨T,tb,bad⟩ := ok
    obtain ⟨x,hx,out⟩ := not_subset.mp bad
    have xm := extra (tb.trans bz) hx out
    have xl := lc ((ambient P).mono (tb.trans bl) hx)
    apply ih (dz.trans za) (fun U hu => hole U (hu.trans dz)) dc.ge
    have sub : (ambient P).cl D \ D ⊆ ((ambient P).cl Z \ Z).erase x := by
      intro y hy
      obtain ⟨hy,yo⟩ := mem_sdiff.mp hy
      have yr := rc ((ambient P).mono dr hy)
      exact mem_erase.mpr ⟨fun e => disjoint_left.mp dis xl (e ▸ yr),extra dz hy yo⟩
    have lt := (card_le_card sub).trans_lt (card_erase_lt_of_mem xm)
    omega

variable (V : Type*) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- Valtr's induction on the size of a cover. The classes may overlap, and
the induction allows an arbitrary subset of their union as the ambient set. -/
theorem holes_of_bounded_cover (C c n : ℕ)
    (one : ∀ n : ℕ, ∃ N : ℕ, ∀ P : Finset V, N ≤ P.card →
      (∀ T ⊆ P, T.card = finrank ℝ V + 1 → ((ambient P).cl T).card ≤ C) →
      ∃ S ⊆ P, S.card = n ∧ EmptyOn (ambient P) S) :
    ∃ N : ℕ, ∀ {ι : Type*} (I : Finset ι), I.card = c →
      ∀ (f : ι → Finset V) (P : Finset V), P ⊆ I.biUnion f → N ≤ P.card →
      (∀ i ∈ I, ∀ T ⊆ f i, T.card = finrank ℝ V + 1 → ((ambient (f i)).cl T).card ≤ C) →
      ∃ S ⊆ P, S.card = n ∧ EmptyOn (ambient P) S := by
  induction c with
  | zero =>
    refine ⟨1,fun I hi f P cover big _ => ?_⟩
    have := card_le_card cover
    simp [card_eq_zero.mp hi] at this
    simp [this] at big
  | succ c ih =>
    obtain ⟨m,step⟩ := ih
    obtain ⟨k,base⟩ := one (n*m)
    refine ⟨(c+1)*k+1,fun {ι} I hi f P cover big cap => ?_⟩
    let A (i : ι) := P ∩ f i
    have sub : P ⊆ I.biUnion A := by
      intro x hx
      obtain ⟨i,hi,xi⟩ := mem_biUnion.mp (cover hx)
      exact mem_biUnion.mpr ⟨i,hi,mem_inter.mpr ⟨hx,xi⟩⟩
    obtain ⟨i,im,largest⟩ := I.exists_max_image (fun j => (A j).card)
      (card_pos.mp (by omega))
    have large : k ≤ (A i).card := by
      by_contra! h
      have bound : P.card ≤ (c+1)*k := calc
        _ ≤ _ := card_le_card sub
        _ ≤ _ := card_biUnion_le
        _ ≤ ∑ _j ∈ I, k := sum_le_sum (fun j hj => (largest j hj).trans h.le)
        _ = _ := by simp [hi]
      omega
    have ap : A i ⊆ P := inter_subset_left
    have af : A i ⊆ f i := inter_subset_right
    have inherited (T) (ht : T ⊆ A i) (tc : T.card = finrank ℝ V + 1) :
        ((ambient (A i)).cl T).card ≤ C := by
      apply le_trans _ (cap i im T (ht.trans af) tc)
      exact card_le_card fun _ h => mem_cl.mpr ⟨af (mem_cl.mp h).1,(mem_cl.mp h).2⟩
    obtain ⟨Z,za,zc,hole⟩ := base (A i) large inherited
    let Q := (ambient P).cl Z \ Z
    by_cases few : Q.card < m
    · exact few_nonvertices ap n m za hole zc.ge few
    have qp : Q ⊆ P := sdiff_subset.trans ((ambient P).inside _)
    have rest : Q ⊆ (I.erase i).biUnion f := by
      intro x hx
      obtain ⟨j,jm,xj⟩ := mem_biUnion.mp (cover (qp hx))
      refine mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨?_,jm⟩,xj⟩
      rintro rfl
      obtain ⟨hm,hz⟩ := mem_sdiff.mp hx
      exact hz (hole Z Subset.rfl (mem_cl.mpr ⟨mem_inter.mpr ⟨qp hx,xj⟩,(mem_cl.mp hm).2⟩))
    obtain ⟨S,sq,sc,empty⟩ := step (I.erase i) (by rw [card_erase_of_mem im,hi]; omega)
      f Q rest (le_of_not_gt few) (fun j hj => cap j (mem_erase.mp hj).2)
    refine ⟨S,sq.trans qp,sc,fun T ts x hx => empty T ts (mem_cl.mpr ⟨?_,(mem_cl.mp hx).2⟩)⟩
    exact closed_nonvertices za hole ((ambient P).mono (ts.trans sq) hx)

/-- The union of any fixed number of classes with the same cap has a hole
when its cardinality is sufficiently large. -/
theorem holes_of_bounded_unions (C c n : ℕ)
    (one : ∀ n : ℕ, ∃ N : ℕ, ∀ P : Finset V, N ≤ P.card →
      (∀ T ⊆ P, T.card = finrank ℝ V + 1 → ((ambient P).cl T).card ≤ C) →
      ∃ S ⊆ P, S.card = n ∧ EmptyOn (ambient P) S) :
    ∃ N : ℕ, ∀ f : Fin c → Finset V, N ≤ (univ.biUnion f).card →
      (∀ i, ∀ T ⊆ f i, T.card = finrank ℝ V + 1 → ((ambient (f i)).cl T).card ≤ C) →
      ∃ S ⊆ univ.biUnion f, S.card = n ∧ EmptyOn (ambient (univ.biUnion f)) S := by
  obtain ⟨N,hN⟩ := holes_of_bounded_cover V C c n one
  exact ⟨N,fun f big cap => hN univ (by simp) f _ Subset.rfl big (fun i _ => cap i)⟩

#print axioms holes_of_bounded_unions

end
end KiwiLean.R052
