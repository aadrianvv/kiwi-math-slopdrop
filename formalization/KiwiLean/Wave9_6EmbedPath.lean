module

public import KiwiLean.Wave9_6EmbedDefs
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.SDiff

/-! Greedy pairs followed by a reserved three-edge finish give paths of
every specified odd length under the typical-degree conditions of a regular pair. -/
public section
namespace KiwiLean.Wave9_6
open Finset

variable {α : Type*} [DecidableEq α] (E : α → α → Prop) [DecidableRel E]

@[expose] def neighborsIn (x : α) (Y : Finset α) : Finset α := Y.filter (E x)

/-- Every sufficiently large target pool makes at most b source vertices
have at most b neighbors in that pool. -/
@[expose] def FewBadNeighbors (A B : Finset α) (threshold b : ℕ) : Prop :=
  ∀ Y ⊆ B, threshold ≤ Y.card →
    (A.filter fun x => (neighborsIn E x Y).card ≤ b).card ≤ b

/-- Large subsets on opposite sides have at least one edge between them. -/
@[expose] def LargePairsMeet (A B : Finset α) (b : ℕ) : Prop :=
  ∀ X ⊆ A, ∀ Y ⊆ B, b < X.card → b < Y.card →
    ∃ x ∈ X, ∃ y ∈ Y, E x y

omit [DecidableEq α] in
private theorem pick_typical {A B C Y : Finset α} {threshold b : ℕ}
    (h : FewBadNeighbors E A B threshold b)
    (hC : C ⊆ A) (hY : Y ⊆ B) (hsmall : threshold ≤ Y.card) (hbig : b < C.card) :
    ∃ x ∈ C, b < (neighborsIn E x Y).card := by
  let bad := A.filter fun x => (neighborsIn E x Y).card ≤ b
  obtain ⟨x,hx,hn⟩ := exists_mem_notMem_of_card_lt_card ((h Y hY hsmall).trans_lt hbig)
  refine ⟨x,hx,lt_of_not_ge ?_⟩
  intro h
  exact hn (mem_filter.mpr ⟨hC hx,h⟩)

private structure GreedyState (A₀ B₀ : Finset α) (u : α) (b k : ℕ) where
  finish : α
  tail : List α
  freeA : Finset α
  freeB : Finset α
  usedLength : (finish :: tail).length = 2*k+1
  simple : (finish :: tail).Nodup
  chain : (finish :: tail).IsChain E
  starts : (finish :: tail).getLast? = some u
  in_support : ∀ x ∈ finish :: tail, x = u ∨ x ∈ A₀ ∨ x ∈ B₀
  freeA_sub : freeA ⊆ A₀
  freeB_sub : freeB ⊆ B₀
  sizeA : freeA.card+k = A₀.card
  sizeB : freeB.card+k = B₀.card
  freshA : ∀ x ∈ freeA, x ∉ finish :: tail
  freshB : ∀ x ∈ freeB, x ∉ finish :: tail
  degree : b < (neighborsIn E finish freeB).card

private theorem grow_even_path {A B A₀ B₀ : Finset α} {u : α} {threshold b : ℕ}
    (symm : ∀ {x y}, E x y → E y x) (hAB : Disjoint A B) (hA₀ : A₀ ⊆ A) (hB₀ : B₀ ⊆ B)
    (huA : u ∉ A₀) (huB : u ∉ B₀) (hstart : b < (neighborsIn E u B₀).card)
    (hA : FewBadNeighbors E A B threshold b) (hB : FewBadNeighbors E B A threshold b)
    (k : ℕ) (hsizeA : threshold+k ≤ A₀.card) (hsizeB : threshold+k ≤ B₀.card) :
    Nonempty (GreedyState E A₀ B₀ u b k) := by
  induction k with
  | zero =>
    refine ⟨u,[],A₀,B₀,by simp,by simp,by simp,by simp,?_,Subset.rfl,Subset.rfl,
      by simp,by simp,?_,?_,hstart⟩
    · intro x hx
      exact Or.inl (List.mem_singleton.mp hx)
    · intro x hx
      exact fun he => huA ((List.mem_singleton.mp he) ▸ hx)
    · intro x hx
      exact fun he => huB ((List.mem_singleton.mp he) ▸ hx)
  | succ k ih =>
    obtain ⟨P⟩ := ih (by omega) (by omega)
    have ha : threshold ≤ P.freeA.card := by have := P.sizeA; omega
    obtain ⟨y,hy,hdegY⟩ := pick_typical E hB
      ((filter_subset _ _).trans (P.freeB_sub.trans hB₀)) (P.freeA_sub.trans hA₀) ha P.degree
    obtain ⟨hyB,hey⟩ := mem_filter.mp hy
    have hb : threshold ≤ (P.freeB.erase y).card := by rw [card_erase_of_mem hyB]; have := P.sizeB; omega
    obtain ⟨x,hx,hdegX⟩ := pick_typical E hA
      ((filter_subset _ _).trans (P.freeA_sub.trans hA₀))
      ((erase_subset _ _).trans (P.freeB_sub.trans hB₀)) hb hdegY
    obtain ⟨hxA,hex⟩ := mem_filter.mp hx
    have hxy : x ≠ y := fun he => disjoint_left.mp hAB
      (hA₀ (P.freeA_sub hxA)) (he ▸ hB₀ (P.freeB_sub hyB))
    refine ⟨{
      finish := x
      tail := y :: P.finish :: P.tail
      freeA := P.freeA.erase x
      freeB := P.freeB.erase y
      usedLength := by
        have hh := P.usedLength
        simp only [List.length_cons] at hh ⊢
        omega
      simple := List.nodup_cons.mpr ⟨by simp [hxy,P.freshA x hxA],
        List.nodup_cons.mpr ⟨P.freshB y hyB,P.simple⟩⟩
      chain := List.isChain_cons_cons.mpr ⟨symm hex,
        List.isChain_cons_cons.mpr ⟨symm hey,P.chain⟩⟩
      starts := by simpa only [List.getLast?_cons_cons] using P.starts
      in_support := ?_
      freeA_sub := (erase_subset _ _).trans P.freeA_sub
      freeB_sub := (erase_subset _ _).trans P.freeB_sub
      sizeA := by rw [card_erase_of_mem hxA]; have := P.sizeA; have := card_pos.mpr ⟨x,hxA⟩; omega
      sizeB := by rw [card_erase_of_mem hyB]; have := P.sizeB; have := card_pos.mpr ⟨y,hyB⟩; omega
      freshA := ?_
      freshB := ?_
      degree := hdegX }⟩
    · intro z hz
      rw [List.mem_cons,List.mem_cons] at hz
      rcases hz with rfl | rfl | hz
      · exact Or.inr (Or.inl (P.freeA_sub hxA))
      · exact Or.inr (Or.inr (P.freeB_sub hyB))
      · exact P.in_support z hz
    · intro z hz
      have hnot : z ≠ y := fun he => disjoint_left.mp hAB
        (hA₀ (P.freeA_sub (mem_erase.mp hz).2)) (he ▸ hB₀ (P.freeB_sub hyB))
      simp only [List.mem_cons,not_or]
      have hh := P.freshA z (mem_erase.mp hz).2
      simp only [List.mem_cons,not_or] at hh
      exact ⟨(mem_erase.mp hz).1,hnot,hh⟩
    · intro z hz
      have hnot : z ≠ x := fun he => disjoint_left.mp hAB
        (he ▸ hA₀ (P.freeA_sub hxA)) (hB₀ (P.freeB_sub (mem_erase.mp hz).2))
      simp only [List.mem_cons,not_or]
      have hh := P.freshB z (mem_erase.mp hz).2
      simp only [List.mem_cons,not_or] at hh
      exact ⟨hnot,(mem_erase.mp hz).1,hh⟩

/-- A balanced pair is not needed for the local search. Given a reserve
of more than b neighbors of the target and enough unreserved vertices
on both sides, a simple prescribed-endpoint path of length 2k+3 exists. -/
theorem odd_path_with_reserve_on {A B X Y R : Finset α} {u v : α} {threshold b k : ℕ}
    (symm : ∀ {x y}, E x y → E y x) (hAB : Disjoint A B) (hu : u ∈ A) (hv : v ∈ B)
    (hX : X ⊆ A) (hY : Y ⊆ B) (huX : u ∉ X) (hvY : v ∉ Y)
    (hR : R ⊆ X) (hRv : ∀ x ∈ R, E x v) (hRsize : b < R.card)
    (hA : FewBadNeighbors E A B threshold b) (hB : FewBadNeighbors E B A threshold b)
    (hjoin : LargePairsMeet E A B b)
    (hstart : b < (neighborsIn E u Y).card)
    (hsizeA : threshold+k ≤ (X \ R).card)
    (hsizeB : threshold+k ≤ Y.card) :
    HasPathIn E (insert u (insert v (X ∪ Y))) u v (2*k+3) := by
  let A₀ := X \ R
  let B₀ := Y
  have hA₀ : A₀ ⊆ A := sdiff_subset.trans hX
  have hB₀ : B₀ ⊆ B := hY
  have huR : u ∉ R := fun hu => huX (hR hu)
  have hvA : v ∉ A := fun h => disjoint_left.mp hAB h hv
  have huB : u ∉ B := fun h => disjoint_left.mp hAB hu h
  have huv : u ≠ v := fun h => huB (h ▸ hv)
  obtain ⟨P⟩ := grow_even_path E symm hAB hA₀ hB₀ (fun h => huX (mem_sdiff.mp h).1) (fun h => huB (hB₀ h))
    hstart hA hB k hsizeA hsizeB
  obtain ⟨r,hr,y,hy,hey⟩ := hjoin R (hR.trans hX) (neighborsIn E P.finish P.freeB)
    ((filter_subset _ _).trans (P.freeB_sub.trans hB₀)) hRsize P.degree
  obtain ⟨hyB,hexy⟩ := mem_filter.mp hy
  have hyr : y ≠ r := fun he => disjoint_left.mp hAB
    (he ▸ hX (hR hr)) (hB₀ (P.freeB_sub hyB))
  have hry : r ≠ y := hyr.symm
  have hyv : y ≠ v := fun he => hvY (he ▸ P.freeB_sub hyB)
  have hrv : r ≠ v := fun he => hvA (he ▸ hX (hR hr))
  have hrf : r ∉ P.finish :: P.tail := by
    intro hx
    rcases P.in_support r hx with rfl | h | h
    · exact huR hr
    · exact (mem_sdiff.mp h).2 hr
    · exact disjoint_left.mp hAB (hX (hR hr)) (hB₀ h)
  have hvf : v ∉ P.finish :: P.tail := by
    intro hx
    rcases P.in_support v hx with rfl | h | h
    · exact huB hv
    · exact hvA (hA₀ h)
    · exact hvY h
  let rev := v :: r :: y :: P.finish :: P.tail
  have hnodup : rev.Nodup := by
    refine List.nodup_cons.mpr ⟨by simp [hrv.symm,hyv.symm,hvf],?_⟩
    refine List.nodup_cons.mpr ⟨by simp [hry,hrf],?_⟩
    exact List.nodup_cons.mpr ⟨P.freshB y hyB,P.simple⟩
  have hchain : rev.IsChain (fun x y => E y x) :=
    List.isChain_cons_cons.mpr ⟨hRv r hr,List.isChain_cons_cons.mpr ⟨symm hey,
      List.isChain_cons_cons.mpr ⟨hexy,P.chain.imp fun _ _ h => symm h⟩⟩⟩
  refine ⟨rev.reverse,?_,List.nodup_reverse.mpr hnodup,List.isChain_reverse.mpr hchain,?_,by simp [rev],?_⟩
  · rw [List.length_reverse]
    have hh := P.usedLength
    simp only [rev,List.length_cons] at hh ⊢
    omega
  · simpa only [List.head?_reverse,rev,List.getLast?_cons_cons] using P.starts
  · intro z hz
    simp only [List.mem_reverse,rev,List.mem_cons] at hz
    rcases hz with rfl | rfl | rfl | hz
    · simp
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ (hR hr)))
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ (P.freeB_sub hyB)))
    · rcases P.in_support z (List.mem_cons.mpr hz) with rfl | h | h
      · simp
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ (mem_sdiff.mp h).1))
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ h))

/-- Use all vertices except the reserve and the prescribed endpoint on
each side as the initial available pools. -/
theorem odd_path_with_reserve {A B R : Finset α} {u v : α} {threshold b k : ℕ}
    (symm : ∀ {x y}, E x y → E y x) (hAB : Disjoint A B) (hu : u ∈ A) (hv : v ∈ B)
    (hR : R ⊆ A) (huR : u ∉ R) (hRv : ∀ x ∈ R, E x v) (hRsize : b < R.card)
    (hA : FewBadNeighbors E A B threshold b) (hB : FewBadNeighbors E B A threshold b)
    (hjoin : LargePairsMeet E A B b)
    (hstart : b < (neighborsIn E u (B.erase v)).card)
    (hsizeA : threshold+k ≤ ((A \ R).erase u).card)
    (hsizeB : threshold+k ≤ (B.erase v).card) :
    HasPathIn E (A ∪ B) u v (2*k+3) := by
  have he : (A.erase u) \ R = (A \ R).erase u := by
    ext x
    simp only [mem_erase,mem_sdiff]
    tauto
  have hR' : R ⊆ A.erase u := fun x hx => mem_erase.mpr
    ⟨fun h => huR (h ▸ hx),hR hx⟩
  have h := odd_path_with_reserve_on E symm hAB hu hv (erase_subset _ _) (erase_subset _ _)
    (fun h => (mem_erase.mp h).1 rfl) (fun h => (mem_erase.mp h).1 rfl)
    hR' hRv hRsize hA hB hjoin hstart (he ▸ hsizeA) hsizeB
  refine h.mono (fun _ _ h => h) ?_
  intro x hx
  simp only [mem_insert,mem_union,mem_erase] at hx ⊢
  rcases hx with rfl | rfl | ⟨_,hx⟩ | ⟨_,hx⟩
  · exact Or.inl hu
  · exact Or.inr hv
  · exact Or.inl hx
  · exact Or.inr hx

#print axioms odd_path_with_reserve_on
#print axioms odd_path_with_reserve
end KiwiLean.Wave9_6
