import KiwiLean.R418.LocalTransport
import KiwiLean.R418.BankOrder

/-! Concrete finite anchor frames in an arbitrary permutation subgroup.
The point and tuple/set collections may live in an infinite domain. -/
namespace KiwiLean.R418

open Finset
variable {ι α : Type*} [LinearOrder ι] {G : Subgroup (Equiv.Perm α)}

private noncomputable def enumPoints (K : Finset α) {n : ℕ} (h : K.card = n) : Fin n ↪ α :=
  (Fintype.equivFinOfCardEq (α := ↑K) (by simpa only [Fintype.card_coe] using h)).symm.toEmbedding.trans
    (Function.Embedding.subtype _)

private lemma enum_mem (K : Finset α) {n : ℕ} (h : K.card = n) (j : Fin n) : enumPoints K h j ∈ K :=
  (Fintype.equivFinOfCardEq (α := ↑K) (by simpa only [Fintype.card_coe] using h)).symm j |>.property

private lemma enum_onto (K : Finset α) {n : ℕ} (h : K.card = n) {x : α} (hx : x ∈ K) :
    ∃ j, enumPoints K h j = x := by
  let e := Fintype.equivFinOfCardEq (α := ↑K) (by simpa only [Fintype.card_coe] using h)
  exact ⟨e ⟨x,hx⟩,congrArg Subtype.val (e.symm_apply_apply ⟨x,hx⟩)⟩

private def mkIndex (h k : ℕ) : Fin (k+1) ↪o Fin (bankSize h k) :=
  OrderEmbedding.ofStrictMono (bankMark h k) (fun i j Hij => by change h+i.val < h+j.val; omega)

private def srcEmb {h k : ℕ} (a b : Fin (bankSize h k) ↪o ι) (sep : ∀ i j, a i < b j)
    (i : Fin k) : Fin (k+1) ↪o ι := (mkIndex h k).trans (bankList a b sep (h+i.val+1))

private lemma src_apply {h k : ℕ} (a b : Fin (bankSize h k) ↪o ι) (sep : ∀ i j, a i < b j)
    (i : Fin k) (j : Fin (k+1)) : srcEmb a b sep i j = bankMarker a b i j := by
  change (if h+j.val < h+i.val+1 then _ else _) = (if j.val ≤ i.val then _ else _)
  by_cases H : j.val ≤ i.val
  · rw [ite_eq_left H,ite_eq_left (by omega)]; rfl
  · rw [ite_eq_right H,ite_eq_right (by omega)]; rfl

/-- Put the actual banks and the D-pointwise transports into a concrete
frame. Its permanent width is exactly |D|+2h; no dependence on k. -/
theorem realized_bank_frame (I : ι ↪ α) (D U : Finset α) (DJ J : Set ι)
    (indD : OrbitIndiscernibleOn G I DJ D) {h k n : ℕ} (hk : 0 < k) (u : Fin n)
    (ord : ∀ p q : Fin (n+1) ↪o ι, (∀ j, p j ∈ J) → (∀ j, q j ∈ J) →
      ¬MatchOrbit G ∅ (I ∘ p) ((I ∘ q) ∘ Equiv.swap u.castSucc u.succ))
    (hl : u.val ≤ h) (hr : n-(u.val+1) ≤ h) (a b : Fin (bankSize h k) ↪o ι)
    (sep : ∀ i j, a i < b j) (haD : ∀ j, a j ∈ DJ) (hbD : ∀ j, b j ∈ DJ)
    (haJ : ∀ j, a j ∈ J) (hbJ : ∀ j, b j ∈ J)
    (offa : ∀ j, I (a j) ∉ D ∧ I (a j) ∉ U) (offb : ∀ j, I (b j) ∉ D ∧ I (b j) ∉ U)
    (disDU : Disjoint D U)
    (cut : ∀ x ∈ U, ∀ i j : Fin k,
      (¬MarkerMatch G I x (bankPadSet a b) (bankMarker a b i j.castSucc) (bankMarker a b i j.succ)) ↔ j = i) :
    ∃ F : LocalTransports G α (D.card+(h+h)) k, F.D = D ∧
      (∀ x ∈ U, ∀ j, x ≠ F.pads j) ∧ (∀ x ∈ U, ∀ i j, x ≠ F.source i j) ∧
      ∀ x ∈ U, ∀ i j, CutChange G F.test (F.source i) j x ↔ j = i := by
  classical
  let A := univ.map ((leftPadEmb h k).trans a).toEmbedding
  let B := univ.map ((rightPadEmb h k).trans b).toEmbedding
  let P := bankPadSet a b
  let V := P.map I
  let K := D ∪ V
  have low {x : ι} (hx : x ∈ A) : ∃ t : Fin h, a (bankLeft h k t) = x := by
    obtain ⟨t,_,ht⟩ := mem_map.mp hx; exact ⟨t,ht⟩
  have high {x : ι} (hx : x ∈ B) : ∃ t : Fin h, b (bankRight h k t) = x := by
    obtain ⟨t,_,ht⟩ := mem_map.mp hx; exact ⟨t,ht⟩
  have ab : Disjoint A B := disjoint_left.mpr (fun x ha hb => by
    obtain ⟨t,ht⟩ := low ha; obtain ⟨s,hs⟩ := high hb
    exact (sep (bankLeft h k t) (bankRight h k s)).ne (ht.trans hs.symm))
  have hP : P.card = h+h := by change (A ∪ B).card = _; rw [card_union_of_disjoint ab]; simp [A,B]
  have hV : V.card = h+h := (card_map I).trans hP
  have padOff {x : ι} (hx : x ∈ P) : I x ∉ D ∧ I x ∉ U := by
    rcases mem_union.mp hx with HH | HH
    · obtain ⟨t,rfl⟩ := low HH; exact offa _
    · obtain ⟨t,rfl⟩ := high HH; exact offb _
  have dV : Disjoint D V := disjoint_left.mpr (fun x hd hv => by
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hv; exact (padOff hz).1 hd)
  have hK : K.card = D.card+(h+h) := (card_union_of_disjoint dV).trans (congrArg (D.card+·) hV)
  let test := enumPoints V hV
  let pads := enumPoints K hK
  let m := ((mkIndex h k).trans a).toEmbedding.trans I
  let Ms (i : Fin k) := (srcEmb a b sep i).toEmbedding.trans I
  have ma (j) : m j = I (a (bankMark h k j)) := rfl
  have sa i j : Ms i j = I (bankMarker a b i j) := congrArg I (src_apply a b sep i j)
  have getTest (x : ι) (hx : x ∈ P) : ∃ t, test t = I x := enum_onto V hV (mem_map_of_mem I hx)
  have testSource (t : Fin (h+h)) : ∃ z ∈ P, I z = test t := mem_map.mp (enum_mem V hV t)
  have avoidM (j) : I (a (bankMark h k j)) ∉ V := by
    intro H; obtain ⟨z,hz,he⟩ := mem_map.mp H
    have vv := I.injective he
    rcases mem_union.mp hz with HH | HH
    · obtain ⟨t,ht⟩ := low HH
      have heq := a.injective (ht.trans vv)
      have hi := congrArg Fin.val heq; change t.val = h+j.val at hi; omega
    · obtain ⟨t,ht⟩ := high HH; exact (sep _ _).ne (ht.trans vv).symm
  choose tr htr hD hasL hasR hasM using fun i => bank_gap_placements I DJ D indD h k a b sep haD hbD i
  let F : LocalTransports G α (D.card+(h+h)) k := {
    pads := pads, D := D, exterior := fun _ hx => enum_onto K hK (mem_union_left _ hx),
    e := h+h, test := test,
    testIn := fun j => enum_onto K hK (mem_union_right _ (enum_mem V hV j)),
    m := m, source := Ms,
    disjoint := fun d j he => by
      have H : I (a (bankMark h k j)) ∈ K := (he.trans (ma j)) ▸ enum_mem K hK d
      exact (mem_union.mp H).elim (offa _).1 (avoidM j),
    orderTest := fun g hp i j i' j' h1 h2 hh => bank_marker_order I J hk u ord hl hr a b sep haJ hbJ g.val g.property
      (fun z hz => by obtain ⟨t,ht⟩ := getTest z hz; rw [← ht]; exact hp t) h1 h2 hh,
    tr := fun i => ⟨tr i,htr i⟩,
    fixes := fun i j => by
      rcases mem_union.mp (enum_mem K hK j) with HD | HV
      · exact hD i _ HD
      · obtain ⟨z,hz,He⟩ := mem_map.mp HV; rw [← He]
        rcases mem_union.mp hz with HH | HH
        · obtain ⟨t,rfl⟩ := low HH; exact hasL i t
        · obtain ⟨t,rfl⟩ := high HH; exact hasR i t,
    sends := fun i j => by rw [sa,ma]; exact hasM i j }
  refine ⟨F,rfl,?_,?_,?_⟩
  · intro x hx j he
    have H : F.pads j ∈ U := he ▸ hx
    rcases mem_union.mp (enum_mem K hK j) with hd | hv
    · exact Finset.disjoint_left.mp disDU hd H
    · obtain ⟨z,hz,He⟩ := mem_map.mp hv; exact (padOff hz).2 (He.symm ▸ H)
  · intro x hx i j he
    have H : I (bankMarker a b i j) ∈ U := (he.trans (sa i j)) ▸ hx
    unfold bankMarker at H; split at H <;> first | exact (offa _).2 H | exact (offb _).2 H
  · intro x hx i j
    apply Iff.trans _ (cut x hx i j)
    apply not_congr; constructor
    · rintro ⟨g,hgTest,hgx,hgm⟩
      refine ⟨g.val,g.property,hgx,?_,?_⟩
      · intro z hz; obtain ⟨t,ht⟩ := getTest z hz; rw [← ht]; exact hgTest t
      · change g.val (Ms i j.castSucc)=Ms i j.succ at hgm
        rw [sa,sa] at hgm
        exact hgm
    · rintro ⟨g,hg,hgx,hgTest,hgm⟩
      refine ⟨⟨g,hg⟩,?_,hgx,?_⟩
      · intro t; obtain ⟨z,hz,ht⟩ := testSource t; rw [← ht]; exact hgTest z hz
      · change g (Ms i j.castSucc)=Ms i j.succ
        rw [sa,sa]
        exact hgm

#print axioms realized_bank_frame
end KiwiLean.R418
