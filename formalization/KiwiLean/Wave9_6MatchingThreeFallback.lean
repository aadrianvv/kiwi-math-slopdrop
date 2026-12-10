module

public import KiwiLean.Wave9_6MatchingPatterns
public import KiwiLean.Wave9_6Multipartite

/-! The final large-private-part case of the reduced matching theorem. -/
public section
namespace KiwiLean.Wave9_6

open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : ColourGraph V} {S : Finset V} {σ : Equiv.Perm (Fin 3)}

/-- When neither cross colour can supply enough edges to combine with the
private clique, reserve fewer cross edges and use the nonbipartite multipartite
region on its exterior instead. -/
theorem late_three_fallback (P : ThreeParts G S σ) {b : ℕ}
    (hb : G.HasMissingBound b) (hlarge : ∀ k, 2*b+2<(P.part k).card)
    (i : Fin 3) (t : ℕ) (ht : 3*t+6*b+6≤S.card) (ha : t≤(P.part i).card)
    (hBi : Bipartite (P.cutRel i)) (j : Fin 3) (hj : j≠i)
    (M : Finset (V×V)) (hM : IsMatching ((P.main j).rel G) M)
    (hcross : ∀ e∈M, e.1∈P.part i ∧ e.2∈S\P.part i)
    (hdegree : min (P.part i).card (S\P.part i).card≤2*M.card+b)
    (hshort : M.card+3*b+3<2*t-(P.part i).card)
    (hother : ∀ k, k≠i → (P.part k).card≤M.card+b) :
    ∃ (C D : ColourComponent V) (N : Finset (V×V)), EligiblePair G C D ∧
      IsMatching (componentUnion G C D) N ∧ used N⊆S ∧ t≤N.card+6*b+6 := by
  classical
  let A := P.part i
  let B := S\A
  let d := 2*t-A.card
  let r := A.card-t-b
  have hAB : B.card+A.card=S.card := card_sdiff_add_card_eq_card (P.inside i)
  have short : M.card+3*b+3<d := hshort
  have largeA : t≤A.card := ha
  have degree : min A.card B.card ≤ 2*M.card+b := hdegree
  have hr : r≤M.card := by
    dsimp only [r,d] at short ⊢
    rcases le_total A.card B.card with h | h
    · rw [min_eq_left h] at degree
      omega
    · rw [min_eq_right h] at degree
      omega
  obtain ⟨J,hJM,hJc⟩ := exists_subset_card_eq hr
  have hJ := hM.subset hJM
  have joinJ (e : V×V) (he : e∈J) : e.1∈A ∧ e.2∈B := hcross e (hJM he)
  have huB := (hJ.card_used_inter_join (show Disjoint A B from disjoint_sdiff_self_right) joinJ).2
  let R := B\used J
  have hR : R.card+J.card=B.card := by
    have hle := (huB.symm.trans_le (card_le_card inter_subset_right))
    dsimp [R]
    rw [card_sdiff,huB]
    omega
  have rlarge : 2*d+6*b+6≤R.card := by
    dsimp only [d,r] at hJc ⊢
    omega
  have hBlarge : 2*b+2 < B.card := by omega
  obtain ⟨k,hki,hkj,hk⟩ :=
    (by decide : ∀ i j : Fin 3, i≠j → ∃ k : Fin 3,
      k≠i ∧ k≠j ∧ ∀ l : Fin 3, l=i ∨ l=j ∨ l=k) i j hj.symm
  let X := R ∩ P.part j
  let Y := R ∩ P.part k
  let Z := R \ (X∪Y)
  have hxy : Disjoint X Y :=
    (P.disjoint j k hkj.symm).mono inter_subset_right inter_subset_right
  have xz : Disjoint X Z := (show Disjoint (X∪Y) Z from disjoint_sdiff_self_right).mono_left subset_union_left
  have yz : Disjoint Y Z := (show Disjoint (X∪Y) Z from disjoint_sdiff_self_right).mono_left subset_union_right
  have hXY : X∪Y ⊆ R := union_subset inter_subset_left inter_subset_left
  have hcover : X∪Y∪Z = R := by rw [union_comm]; exact sdiff_union_of_subset hXY
  have hsum : X.card+Y.card+Z.card = R.card := by
    rw [←card_union_of_disjoint hxy,Nat.add_comm]
    exact card_sdiff_add_card_eq_card hXY
  have hxcap : X.card≤d := by
    apply (card_le_card (show X ⊆ P.part j from inter_subset_right)).trans
    have := hother j hj
    omega
  have hycap : Y.card≤d := by
    apply (card_le_card (show Y ⊆ P.part k from inter_subset_right)).trans
    have := hother k hki
    omega
  have hzlarge : 2*b+2 < Z.card := by omega
  have noX {x : V} (hx : x∈R) (hn : x∉X) : x∉P.part j :=
    fun h => hn (mem_inter.mpr ⟨hx,h⟩)
  obtain ⟨_,constraints⟩ := P.bipartite_cut_constraints hb i (hlarge i) hBlarge hBi
  have notPrivate {x y : V} (hx : x∈R) (hy : y∈R) (hxX : ¬(x∈X ∧ y∈X))
      (hxY : ¬(x∈Y ∧ y∈Y)) (l : Fin 3) : ¬(x∈P.part l ∧ y∈P.part l) := by
    rintro ⟨hxl,hyl⟩
    rcases hk l with rfl | rfl | rfl
    · exact (mem_sdiff.mp (mem_sdiff.mp hx).1).2 hxl
    · exact hxX ⟨mem_inter.mpr ⟨hx,hxl⟩,mem_inter.mpr ⟨hy,hyl⟩⟩
    · exact hxY ⟨mem_inter.mpr ⟨hx,hxl⟩,mem_inter.mpr ⟨hy,hyl⟩⟩
  have allowed {x y : V} (hx : x∈R) (hy : y∈R) (hxX : ¬(x∈X ∧ y∈X))
      (hxY : ¬(x∈Y ∧ y∈Y)) (hp : G.colour x y≠none) : (P.main i).rel G x y :=
    constraints x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1 (notPrivate hx hy hxX hxY) hp
  have hZedge (x) (hx : x∈Z) (y) (hy : y∈Z) (hp : G.colour x y≠none) :
      G.adj (P.main i).c x y := by
    exact (allowed (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1
      (fun hh => (mem_sdiff.mp hx).2 (mem_union_left _ hh.1))
      (fun hh => (mem_sdiff.mp hx).2 (mem_union_right _ hh.1)) hp).2
  obtain ⟨C,hC,hCZ,hnon⟩ := dense_clique_component G hb (P.main i).c Z hzlarge hZedge
  obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < Z.card)
  have hzR := (mem_sdiff.mp hz).1
  have hzB := (mem_sdiff.mp hzR).1
  have hzi := (P.in_main i z (mem_sdiff.mp hzB).1).mpr (mem_sdiff.mp hzB).2
  have hzj := (P.in_main j z (mem_sdiff.mp hzB).1).mpr
    (noX hzR (fun h => (mem_sdiff.mp hz).2 (mem_union_left _ h)))
  have same := ColourComponent.same_carrier hC (hCZ z hz) hzi
  have hInon : ¬Bipartite ((P.main i).rel G) := by
    simpa only [Bipartite,ColourComponent.rel,hC,same] using hnon
  have colourNe : (P.main i).c ≠ (P.main j).c := by
    rw [P.colour,P.colour]
    exact fun he => hj (σ.injective he).symm
  have helig : EligiblePair G (P.main i) (P.main j) :=
    eligible_of_nonbipartite_left (Or.inl colourNe) ⟨z,hzi,hzj⟩ hInon
  obtain ⟨K,hK,hKu,hKc⟩ := dense_two_parts_and_clique G hb ((P.main i).rel G) X Y Z
    hxy xz yz (by
      intro x hx y hy _ hxX hxY hp
      rw [hcover] at hx hy
      exact allowed hx hy hxX hxY hp)
  rw [hcover] at hKu
  have hKsize : d≤K.card := by
    rcases hKc with h | h
    · omega
    · rcases le_total X.card Y.card with h' | h'
      · rw [min_eq_left h'] at h
        omega
      · rw [min_eq_right h'] at h
        omega
  have jsub : used J⊆S := by
    intro x hx
    obtain ⟨e,he,hxe⟩ := mem_biUnion.mp hx
    obtain ⟨ha,hb⟩ := joinJ e he
    rcases (show x=e.1 ∨ x=e.2 from by simpa [ends] using hxe) with rfl | rfl
    · exact P.inside i ha
    · exact (mem_sdiff.mp hb).1
  obtain ⟨hN,hNc⟩ := (hJ.mono (F := componentUnion G (P.main i) (P.main j))
    (fun {_ _} h => Or.inr h)).union (hK.mono (fun {_ _} h => Or.inl h))
    ((show Disjoint (used J) R from disjoint_sdiff_self_right).mono_right hKu)
  refine ⟨_,_,J∪K,helig,hN,?_,?_⟩
  · rw [used_union]
    exact union_subset jsub (hKu.trans (sdiff_subset.trans sdiff_subset))
  · rw [hNc,hJc]
    dsimp only [d,r] at hJc short hKsize ⊢
    omega

#print axioms late_three_fallback

end KiwiLean.Wave9_6
