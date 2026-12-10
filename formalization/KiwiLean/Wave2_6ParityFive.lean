module

public import KiwiLean.Wave2_6Parity

/-! The five-distinct-parity case of the lattice-polytope vertex bound. -/

@[expose] public section
namespace KiwiLean.Wave2_6

open Finset

private theorem xor_eq_of_zero {d : ℕ} {a b : ParitySignature d} (h : a+b=0) : b=a :=
  add_left_cancel (h.trans (paritySignature_add_self a).symm)

private theorem one_omitted {α : Type*} [DecidableEq α] {X Y : Finset α}
    (hYX : Y ⊆ X) (hcard : X.card = Y.card + 1) :
    ∃ e ∈ X, e ∉ Y ∧ X = insert e Y := by
  have hd : (X \ Y).card = 1 := by rw [card_sdiff_of_subset hYX, hcard]; omega
  obtain ⟨e, he⟩ := card_eq_one.mp hd
  have hem : e ∈ X \ Y := by simp [he]
  obtain ⟨heX, heY⟩ := mem_sdiff.mp hem
  refine ⟨e,heX,heY,?_⟩
  rw [← singleton_union, ← he, sdiff_union_of_subset hYX]

private theorem zero_quad_unique {d : ℕ} {X Q R : Finset (LatticePoint d)}
    (hX : X.card = 5) (hp : Set.InjOn paritySignature (X : Set (LatticePoint d)))
    (hQ : Q ⊆ X) (hcQ : Q.card = 4) (hsQ : ∑ x ∈ Q, paritySignature x = 0)
    (hR : R ⊆ X) (hcR : R.card = 4) (hsR : ∑ x ∈ R, paritySignature x = 0) : Q = R := by
  obtain ⟨a,ha,han,hXa⟩ := one_omitted hQ (by omega)
  obtain ⟨b,hb,hbn,hXb⟩ := one_omitted hR (by omega)
  have ha' : (∑ x ∈ X, paritySignature x) = paritySignature a := by
    rw [hXa, sum_insert han, hsQ, add_zero]
  have hb' : (∑ x ∈ X, paritySignature x) = paritySignature b := by
    rw [hXb, sum_insert hbn, hsR, add_zero]
  have hab := hp ha hb (ha'.symm.trans hb')
  have hQa : X.erase a = Q := by rw [hXa, erase_insert han]
  have hRb : X.erase b = R := by rw [hXb, erase_insert hbn]
  rw [← hQa, ← hRb, hab]

private theorem midpoint_quad {d : ℕ} {V X : Finset (LatticePoint d)}
    (hm : MidpointClosed V X) (hd : Disjoint V X)
    (hi : Set.InjOn paritySignature (X : Set (LatticePoint d)))
    {u v w : LatticePoint d} (hu : u ∈ V) (hv : v ∈ V) (hw : w ∈ X) (huv : u ≠ v)
    (huw : paritySignature u = paritySignature w)
    (hvw : paritySignature v = paritySignature w) :
    ∃ Q : Finset (LatticePoint d), Q ⊆ X ∧ Q.card = 4 ∧
      (∑ x ∈ Q, paritySignature x) = 0 ∧ w ∈ Q ∧
      (∑ x ∈ Q, x) = (w + latticeMidpoint u v) + (w + latticeMidpoint u v) := by
  let m := latticeMidpoint u v
  let a := latticeMidpoint u w
  let b := latticeMidpoint v w
  have huv' := huw.trans hvw.symm
  have hun : u ≠ w := fun he => (disjoint_left.mp hd) (he ▸ hu) hw
  have hvn : v ≠ w := fun he => (disjoint_left.mp hd) (he ▸ hv) hw
  have hmX : m ∈ X := hm (Or.inl hu) (Or.inl hv) huv huv'
  have haX : a ∈ X := hm (Or.inl hu) (Or.inr hw) hun huw
  have hbX : b ∈ X := hm (Or.inl hv) (Or.inr hw) hvn hvw
  have hmm : m+m = u+v := twice_latticeMidpoint huv'
  have haa : a+a = u+w := twice_latticeMidpoint huw
  have hbb : b+b = v+w := twice_latticeMidpoint hvw
  have hma : m ≠ a := fun he => hvn (half_sum_injective huv' huw he)
  have hmb : m ≠ b := fun he => hun (half_sum_injective huv'.symm hvw
    ((latticeMidpoint_comm v u).trans he))
  have hab : a ≠ b := fun he => huv (half_sum_injective huw.symm hvw.symm
    ((latticeMidpoint_comm w u).trans (he.trans (latticeMidpoint_comm v w))))
  have hwa : w ≠ a := fun he => hun (add_right_cancel (by rw [← he] at haa; exact haa.symm))
  have hwb : w ≠ b := fun he => hvn (add_right_cancel (by rw [← he] at hbb; exact hbb.symm))
  have hsum : w+m = a+b := by
    funext i
    have hmi := congrFun hmm i
    have hai := congrFun haa i
    have hbi := congrFun hbb i
    simp only [Pi.add_apply] at hmi hai hbi ⊢
    omega
  have hwm : w ≠ m := by
    intro he
    have h := congrArg paritySignature hsum
    rw [← he] at h
    simp only [paritySignature_add, paritySignature_add_self] at h
    exact hab (hi haX hbX (xor_eq_of_zero h.symm).symm)
  let Q : Finset _ := {w,m,a,b}
  have hwQ : w ∉ ({m,a,b} : Finset _) := by simp [hwm,hwa,hwb]
  have hmQ : m ∉ ({a,b} : Finset _) := by simp [hma,hmb]
  have haQ : a ∉ ({b} : Finset _) := by simp [hab]
  refine ⟨Q, ?_, ?_, ?_, mem_insert_self _ _, ?_⟩
  · intro x hx
    simp only [Q, mem_insert, mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> assumption
  · dsimp [Q]
    rw [card_insert_of_notMem hwQ,card_insert_of_notMem hmQ,card_insert_of_notMem haQ]
    simp
  · dsimp [Q]
    rw [sum_insert hwQ, sum_insert hmQ, sum_insert haQ, sum_singleton, ← add_assoc]
    have hs := congrArg paritySignature hsum
    simp only [paritySignature_add] at hs
    rw [add_assoc (paritySignature w), ← hs, ← add_assoc, paritySignature_add_self]
  · dsimp [Q]
    rw [sum_insert hwQ, sum_insert hmQ, sum_insert haQ, sum_singleton, ← hsum, ← add_assoc]

private theorem class_in_X_le_one_of_no_quad {d : ℕ} {V X : Finset (LatticePoint d)}
    (hm : MidpointClosed V X) (hd : Disjoint V X)
    (hi : Set.InjOn paritySignature (X : Set (LatticePoint d)))
    {w : LatticePoint d} (hw : w ∈ X)
    (hn : ¬ ∃ Q : Finset (LatticePoint d), Q ⊆ X ∧ Q.card = 4 ∧
      (∑ x ∈ Q, paritySignature x) = 0 ∧ w ∈ Q) :
    (parityClass V (paritySignature w)).card ≤ 1 := by
  by_contra! h
  obtain ⟨u,v,hu,hv,huv⟩ := one_lt_card_iff.mp h
  obtain ⟨huV,huP⟩ := mem_filter.mp hu
  obtain ⟨hvV,hvP⟩ := mem_filter.mp hv
  obtain ⟨Q,hsub,hcard,hzero,hmem,_⟩ := midpoint_quad hm hd hi huV hvV hw huv huP hvP
  exact hn ⟨Q,hsub,hcard,hzero,hmem⟩

private theorem class_in_X_le_two {d : ℕ} {V X : Finset (LatticePoint d)}
    (hX : X.card = 5) (hm : MidpointClosed V X) (hd : Disjoint V X)
    (hi : Set.InjOn paritySignature (X : Set (LatticePoint d)))
    {w : LatticePoint d} (hw : w ∈ X) :
    (parityClass V (paritySignature w)).card ≤ 2 := by
  by_contra! h
  obtain ⟨u,v,t,hu,hv,ht,huv,hut,hvt⟩ := two_lt_card_iff.mp h
  obtain ⟨huV,huP⟩ := mem_filter.mp hu
  obtain ⟨hvV,hvP⟩ := mem_filter.mp hv
  obtain ⟨htV,htP⟩ := mem_filter.mp ht
  obtain ⟨Q,hQsub,hQcard,hQzero,_,hQsum⟩ := midpoint_quad hm hd hi huV hvV hw huv huP hvP
  obtain ⟨R,hRsub,hRcard,hRzero,_,hRsum⟩ := midpoint_quad hm hd hi huV htV hw hut huP htP
  have hQR := zero_quad_unique hX hi hQsub hQcard hQzero hRsub hRcard hRzero
  rw [hQR] at hQsum
  have he : latticeMidpoint u v = latticeMidpoint u t := by
    funext i
    have hh := congrFun (hQsum.symm.trans hRsum) i
    simp only [Pi.add_apply] at hh
    omega
  exact hvt (half_sum_injective (huP.trans hvP.symm) (huP.trans htP.symm) he)

private theorem outside_triple_card_le_three {d : ℕ} {X Q : Finset (LatticePoint d)}
    (hX : X.card = 5) (hQ : Q ⊆ X) (hcQ : Q.card = 4)
    (hsQ : ∑ x ∈ Q, paritySignature x = 0) :
    (tripleSignatures X \ X.image paritySignature).card ≤ 3 := by
  obtain ⟨e,heX,heQ,hXe⟩ := one_omitted hQ (by omega)
  obtain ⟨a,haQ⟩ := card_pos.mp (by omega : 0 < Q.card)
  let S := (Q.erase a).image (fun b => paritySignature e + paritySignature a + paritySignature b)
  have hsub : tripleSignatures X \ X.image paritySignature ⊆ S := by
    intro r hr
    obtain ⟨hrT,hrX⟩ := mem_sdiff.mp hr
    obtain ⟨Y,hY,rfl⟩ := mem_image.mp hrT
    obtain ⟨hYsub,hYcard⟩ := mem_powersetCard.mp hY
    have hremove {z : LatticePoint d} (hz : z ∈ X) (hze : z ≠ e) : z ∈ Q := by
      rw [hXe] at hz
      exact (mem_insert.mp hz).resolve_left hze
    by_cases heY : e ∈ Y
    · let P := Y.erase e
      have hPsub : P ⊆ Q := fun z hz => hremove (hYsub (mem_of_mem_erase hz)) (ne_of_mem_erase hz)
      have hPcard : P.card = 2 := by rw [card_erase_of_mem heY,hYcard]
      have hYeq : Y = insert e P := (insert_erase heY).symm
      have hPe : e ∉ P := notMem_erase _ _
      have hpair : ∃ A : Finset (LatticePoint d), A ⊆ Q ∧ A.card = 2 ∧ a ∈ A ∧
          (∑ x ∈ A, paritySignature x) = ∑ x ∈ P, paritySignature x := by
        by_cases haP : a ∈ P
        · exact ⟨P,hPsub,hPcard,haP,rfl⟩
        refine ⟨Q \ P,sdiff_subset,by rw [card_sdiff_of_subset hPsub,hcQ,hPcard],
          mem_sdiff.mpr ⟨haQ,haP⟩,?_⟩
        exact (xor_eq_of_zero ((sum_sdiff hPsub).trans hsQ)).symm
      obtain ⟨A,hAQ,hAcard,haA,hAsum⟩ := hpair
      obtain ⟨b,hAb⟩ := card_eq_one.mp (show (A.erase a).card = 1 by
        rw [card_erase_of_mem haA,hAcard])
      have hbA' : b ∈ A.erase a := by rw [hAb]; exact mem_singleton_self b
      have hbA := mem_of_mem_erase hbA'
      have hba := ne_of_mem_erase hbA'
      have hAeq : A = {a,b} := by rw [← hAb,insert_erase haA]
      refine mem_image.mpr ⟨b, mem_erase.mpr ⟨hba,hAQ hbA⟩, ?_⟩
      rw [hYeq, sum_insert hPe, ← hAsum, hAeq,
        sum_insert (by simpa using hba.symm), sum_singleton, add_assoc]
    · have hYQ : Y ⊆ Q := fun z hz => hremove (hYsub hz) (fun h => heY (h ▸ hz))
      obtain ⟨w,hwQ,hwY,hQY⟩ := one_omitted hYQ (by omega)
      rw [hQY, sum_insert hwY] at hsQ
      exact False.elim (hrX (mem_image.mpr ⟨w,hQ hwQ,(xor_eq_of_zero hsQ).symm⟩))
  exact (card_le_card hsub).trans (card_image_le.trans_eq (by rw [card_erase_of_mem haQ,hcQ]))

private theorem five_parity_budget {d : ℕ} {V X : Finset (LatticePoint d)}
    (hX : X.card = 5) (hmid : MidpointClosed V X) (hdis : Disjoint V X)
    (hfive : (X.image paritySignature).card = 5) :
    (V.card + 5 ≤ 2^(d+1) + min 10 (2^d-5)) ∨
      (V.card + 1 ≤ 2^(d+1) + 3) := by
  let P := X.image paritySignature
  let E := tripleSignatures X \ P
  have hi := (card_image_iff.mp (hfive.trans hX.symm))
  have hc3 (r : ParitySignature d) : (parityClass V r).card ≤ 3 :=
    class_card_le_three_of_four_le_parities hX hmid (by omega) r
  have hc2 {r : ParitySignature d} (hr : r ∉ E) : (parityClass V r).card ≤ 2 := by
    by_cases hrX : r ∈ P
    · obtain ⟨w,hw,rfl⟩ := mem_image.mp hrX
      exact class_in_X_le_two hX hmid hdis hi hw
    · by_contra! h
      exact hr (mem_sdiff.mpr ⟨class_mem_tripleSignatures hmid h,hrX⟩)
  by_cases hex : ∃ Q : Finset (LatticePoint d), Q ⊆ X ∧ Q.card = 4 ∧
    (∑ x ∈ Q, paritySignature x) = 0
  · obtain ⟨Q,hQ,hcQ,hsQ⟩ := hex
    obtain ⟨x,hxX,hxQ,_⟩ := one_omitted hQ (by omega)
    have hx1 : (parityClass V (paritySignature x)).card ≤ 1 :=
      class_in_X_le_one_of_no_quad hmid hdis hi hxX (by
        rintro ⟨R,hR,hcR,hsR,hxR⟩
        exact hxQ ((zero_quad_unique hX hi hQ hcQ hsQ hR hcR hsR).symm ▸ hxR))
    have hdef := vertex_card_le_by_charges V E {paritySignature x} (fun r => by
      by_cases hr : r = paritySignature x
      · subst r
        simp only [mem_singleton_self,ite_true]
        have he : paritySignature x ∉ E := fun h =>
          (mem_sdiff.mp h).2 (mem_image_of_mem _ hxX)
        rw [ite_eq_right he]
        omega
      · rw [ite_eq_right (mt mem_singleton.mp hr),add_zero]
        by_cases hrE : r ∈ E
        · simpa [hrE] using hc3 r
        · simpa [hrE] using hc2 hrE)
    have hEm : E.card ≤ 3 := outside_triple_card_le_three hX hQ hcQ hsQ
    right
    have hdef' : V.card + 1 ≤ 2^(d+1) + E.card := by simpa using hdef
    omega
  · have hdef := vertex_card_le_by_charges V E P (fun r => by
      by_cases hrP : r ∈ P
      · obtain ⟨w,hw,rfl⟩ := mem_image.mp hrP
        have hh : (parityClass V (paritySignature w)).card ≤ 1 :=
          class_in_X_le_one_of_no_quad hmid hdis hi hw (by
            rintro ⟨Q,hQ,hcQ,hsQ,_⟩
            exact hex ⟨Q,hQ,hcQ,hsQ⟩)
        have he : paritySignature w ∉ E := fun z => (mem_sdiff.mp z).2 (mem_image_of_mem _ hw)
        simp only [hrP,ite_true,ite_eq_right he]
        omega
      · rw [ite_eq_right hrP,add_zero]
        by_cases hrE : r ∈ E
        · simpa [hrE] using hc3 r
        · simpa [hrE] using hc2 hrE)
    have hEt : E.card ≤ 10 := by
      apply (card_le_card sdiff_subset).trans
      exact card_image_le.trans_eq (by rw [card_powersetCard,hX]; decide)
    have hEall : E.card ≤ 2^d-5 := by
      have hEs : E ⊆ univ \ P := fun x hx =>
        mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hx).2⟩
      apply (card_le_card hEs).trans_eq
      rw [card_sdiff_of_subset (subset_univ _),card_univ]
      simp [P,hfive,ZMod.card]
    left
    have hdef' : V.card + 5 ≤ 2^(d+1) + E.card := by simpa [P,hfive] using hdef
    exact hdef'.trans (Nat.add_le_add_left (le_min hEt hEall) _)

/-- Five different nonvertex parities give the sharp general upper bound. -/
theorem vertex_card_le_sharp_of_five_parities {d : ℕ} {V X : Finset (LatticePoint d)}
    (hX : X.card = 5) (hmid : MidpointClosed V X) (hdis : Disjoint V X)
    (hfive : (X.image paritySignature).card = 5) :
    V.card ≤ 2^(d+1) + 5 := by
  rcases five_parity_budget hX hmid hdis hfive with h | h
  · have ht := min_le_left 10 (2^d-5)
    omega
  · omega

/-- The same case gives the sharper bound in dimension three. -/
theorem vertex_card_le_eighteen_of_five_parities {V X : Finset (LatticePoint 3)}
    (hX : X.card = 5) (hmid : MidpointClosed V X) (hdis : Disjoint V X)
    (hfive : (X.image paritySignature).card = 5) : V.card ≤ 18 := by
  rcases five_parity_budget hX hmid hdis hfive with h | h <;> omega

#print axioms vertex_card_le_sharp_of_five_parities
#print axioms vertex_card_le_eighteen_of_five_parities

end KiwiLean.Wave2_6
