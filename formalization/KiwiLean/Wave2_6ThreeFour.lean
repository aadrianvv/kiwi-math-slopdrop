module

public import KiwiLean.Wave2_6ParityFour

/-! The dimension-three refinement when the five nonvertices occupy four
parity classes. The argument uses only the midpoint closure and parity data. -/

public section
namespace KiwiLean.Wave2_6

open Finset

private theorem parity_eq_of_sum_zero {d : ℕ} {p q : ParitySignature d}
    (h : p+q=0) : p = q := by
  calc
    p = p + (q+q) := by rw [paritySignature_add_self, add_zero]
    _ = q := by rw [← add_assoc, h, zero_add]

private theorem xor_three_mem_of_zero_sum {d : ℕ} {S : Finset (ParitySignature d)}
    (hc : S.card = 4) (hS : ∑ t ∈ S, t = 0) {x y z : ParitySignature d}
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) : x+y+z ∈ S := by
  by_cases hxy : x = y
  · subst y
    rwa [paritySignature_add_self, zero_add]
  by_cases hxz : x = z
  · subst z
    rw [add_comm x y, add_assoc, paritySignature_add_self, add_zero]
    exact hy
  by_cases hyz : y = z
  · subst z
    rw [add_assoc, paritySignature_add_self, add_zero]
    exact hx
  let T : Finset (ParitySignature d) := {x,y,z}
  have hsub : T ⊆ S := by
    intro r hr
    simp only [T, mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hz
  have hTc : T.card = 3 := card_eq_three.mpr ⟨x,y,z,hxy,hxz,hyz,rfl⟩
  have hdiff : (S \ T).card = 1 := by rw [card_sdiff_of_subset hsub, hc, hTc]
  obtain ⟨r, hr⟩ := card_eq_one.mp hdiff
  have hrS : r ∈ S := (mem_sdiff.mp (hr.symm ▸ mem_singleton_self r)).1
  have hsum := sum_sdiff hsub (f := fun t => t)
  rw [hr, sum_singleton, hS] at hsum
  have ht : (∑ t ∈ T, t) = x+y+z := by
    dsimp only [T]
    rw [sum_insert (by simp [hxy,hxz]), sum_insert (by simpa using hyz), sum_singleton, add_assoc]
  rw [ht] at hsum
  exact parity_eq_of_sum_zero hsum ▸ hrS

private theorem tripleSignatures_subset_of_zero_sum {d : ℕ} {X : Finset (LatticePoint d)}
    (hc : (X.image paritySignature).card = 4)
    (hzero : ∑ r ∈ X.image paritySignature, r = 0) :
    tripleSignatures X ⊆ X.image paritySignature := by
  intro r hr
  obtain ⟨Y, hY, rfl⟩ := mem_image.mp hr
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hY
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := card_eq_three.mp hcard
  rw [sum_insert (by simp [hxy,hxz]), sum_insert (by simpa using hyz), sum_singleton, ← add_assoc]
  exact xor_three_mem_of_zero_sum hc hzero
    (mem_image_of_mem _ (hsub (by simp))) (mem_image_of_mem _ (hsub (by simp)))
    (mem_image_of_mem _ (hsub (by simp)))

private theorem vertex_three_four_zero {V X : Finset (LatticePoint 3)}
    (hX : X.card = 5) (hm : MidpointClosed V X)
    (hfour : (X.image paritySignature).card = 4)
    (hzero : ∑ r ∈ X.image paritySignature, r = 0)
    {a : LatticePoint 3} (ha : a ∈ X) (haV : (parityClass V (paritySignature a)).card ≤ 1) :
    V.card ≤ 18 := by
  let S := X.image paritySignature
  let E := S.erase (paritySignature a)
  have hS : paritySignature a ∈ S := mem_image_of_mem _ ha
  have hE : E.card = 3 := by dsimp [E,S]; rw [card_erase_of_mem hS, hfour]
  have hbudget := vertex_card_le_by_charges V E {paritySignature a} (fun r => by
    by_cases hra : r = paritySignature a
    · subst r
      rw [ite_eq_left (mem_singleton_self _), ite_eq_right (notMem_erase _ _)]
      omega
    · rw [ite_eq_right (mt mem_singleton.mp hra)]
      by_cases hrs : r ∈ S
      · rw [ite_eq_left (mem_erase.mpr ⟨hra,hrs⟩)]
        have h := class_card_le_three_of_four_le_parities hX hm hfour.ge r
        omega
      · rw [ite_eq_right (fun h => hrs (mem_of_mem_erase h))]
        have hsmall : (parityClass V r).card ≤ 2 := by
          by_contra! hw
          exact hrs (tripleSignatures_subset_of_zero_sum hfour hzero (class_mem_tripleSignatures hm hw))
        omega)
  rw [card_singleton, hE] at hbudget
  omega

private theorem only_repeated_pair {d : ℕ} {X : Finset (LatticePoint d)}
    {a b x y : LatticePoint d} (hb : b ∈ X) (hab : a ≠ b)
    (hpar : paritySignature a = paritySignature b)
    (hinj : Set.InjOn paritySignature (X.erase a : Set (LatticePoint d)))
    (hx : x ∈ X) (hy : y ∈ X) (hne : x ≠ y) (hs : paritySignature x = paritySignature y) :
    (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  have hb' : b ∈ X.erase a := mem_erase.mpr ⟨hab.symm,hb⟩
  by_cases hxa : x = a
  · subst x
    exact Or.inl ⟨rfl, hinj (mem_erase.mpr ⟨hne.symm,hy⟩) hb' (hs.symm.trans hpar)⟩
  · by_cases hya : y = a
    · subst y
      exact Or.inr ⟨hinj (mem_erase.mpr ⟨hxa,hx⟩) hb' (hs.trans hpar),rfl⟩
    · exact (hne (hinj (mem_erase.mpr ⟨hxa,hx⟩) (mem_erase.mpr ⟨hya,hy⟩) hs)).elim

private theorem four_subset_nonzero_sum {d : ℕ} {X Y : Finset (LatticePoint d)}
    (hfour : (X.image paritySignature).card = 4)
    (hzero : (∑ r ∈ X.image paritySignature, r) ≠ 0)
    {a b : LatticePoint d} (hb : b ∈ X) (hab : a ≠ b)
    (hpar : paritySignature a = paritySignature b)
    (hinj : Set.InjOn paritySignature (X.erase a : Set (LatticePoint d)))
    (hY : Y ⊆ X) (hYcard : Y.card = 4) :
    (∑ p ∈ Y, paritySignature p) ≠ 0 := by
  by_cases hdup : a ∈ Y ∧ b ∈ Y
  · obtain ⟨haY,hbY⟩ := hdup
    have hb' : b ∈ Y.erase a := mem_erase.mpr ⟨hab.symm,hbY⟩
    let T := (Y.erase a).erase b
    have hTc : T.card = 2 := by
      dsimp [T]
      rw [card_erase_of_mem hb', card_erase_of_mem haY, hYcard]
    obtain ⟨p,q,hpq,he⟩ := card_eq_two.mp hTc
    have hsub : T ⊆ X.erase a := by
      intro z hz
      have hz' : z ∈ Y.erase a := mem_of_mem_erase hz
      exact mem_erase.mpr ⟨ne_of_mem_erase hz', hY (mem_of_mem_erase hz')⟩
    have hp : p ∈ X.erase a := hsub (he.symm ▸ mem_insert_self _ _)
    have hq : q ∈ X.erase a := hsub (he.symm ▸ mem_insert_of_mem (mem_singleton_self _))
    have hpn : paritySignature p ≠ paritySignature q := fun h => hpq (hinj hp hq h)
    have hsa := sum_erase_add Y paritySignature haY
    have hsb := sum_erase_add (Y.erase a) paritySignature hb'
    rw [← hsa, ← hsb, show (Y.erase a).erase b = T from rfl, he,
      sum_insert (by simpa using hpq), sum_singleton]
    simp only [hpar, add_assoc, paritySignature_add_self, add_zero]
    exact fun h => hpn (parity_eq_of_sum_zero h)
  · have hYinj : Set.InjOn paritySignature (Y : Set (LatticePoint d)) := by
      intro p hp q hq hs
      by_contra hne
      rcases only_repeated_pair hb hab hpar hinj (hY hp) (hY hq) hne hs with
          ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hdup ⟨hp,hq⟩
      · exact hdup ⟨hq,hp⟩
    have hImage : Y.image paritySignature = X.image paritySignature := by
      apply Finset.eq_of_subset_of_card_le (Finset.image_subset_image hY)
      rw [card_image_of_injOn hYinj, hYcard, hfour]
    have he : (∑ p ∈ Y, paritySignature p) = ∑ r ∈ Y.image paritySignature, r := by
      rw [sum_image]
      exact hYinj
    rwa [he, hImage]

private theorem pair_forces_center {d : ℕ} {V X : Finset (LatticePoint d)}
    (hmid : MidpointClosed V X) (hdis : Disjoint V X)
    (hfour : (X.image paritySignature).card = 4)
    (hzero : (∑ r ∈ X.image paritySignature, r) ≠ 0)
    {a b c : LatticePoint d} (hb : b ∈ X) (hab : a ≠ b)
    (hpar : paritySignature a = paritySignature b) (hc : c+c=a+b)
    (hinj : Set.InjOn paritySignature (X.erase a : Set (LatticePoint d)))
    {w u v : LatticePoint d} (hw : w ∈ X) (hu : u ∈ V) (hv : v ∈ V)
    (huv : u ≠ v) (huP : paritySignature u = paritySignature w)
    (hvP : paritySignature v = paritySignature w) :
    w = c ∧ latticeMidpoint u v = c := by
  let p := latticeMidpoint w u
  let q := latticeMidpoint w v
  let z := latticeMidpoint u v
  have huw : u ≠ w := fun h => disjoint_left.mp hdis hu (h.symm ▸ hw)
  have hvw : v ≠ w := fun h => disjoint_left.mp hdis hv (h.symm ▸ hw)
  have huvP := huP.trans hvP.symm
  have hp : p ∈ X := hmid (Or.inr hw) (Or.inl hu) huw.symm huP.symm
  have hq : q ∈ X := hmid (Or.inr hw) (Or.inl hv) hvw.symm hvP.symm
  have hz : z ∈ X := hmid (Or.inl hu) (Or.inl hv) huv huvP
  have hpq : p ≠ q := fun h => huv (half_sum_injective huP.symm hvP.symm h)
  have hpz : p ≠ z := by
    intro h
    have he : latticeMidpoint u w = latticeMidpoint u v := (latticeMidpoint_comm u w).trans h
    exact hvw (half_sum_injective huP huvP he).symm
  have hqz : q ≠ z := by
    intro h
    have he : latticeMidpoint v w = latticeMidpoint v u :=
      (latticeMidpoint_comm v w).trans (h.trans (latticeMidpoint_comm u v))
    exact huw (half_sum_injective hvP huvP.symm he).symm
  have hpw : p ≠ w := fun h => by
    have he := twice_latticeMidpoint huP.symm
    change p + p = w + u at he
    rw [h] at he
    exact huw (add_left_cancel he).symm
  have hqw : q ≠ w := fun h => by
    have he := twice_latticeMidpoint hvP.symm
    change q + q = w + v at he
    rw [h] at he
    exact hvw (add_left_cancel he).symm
  have hmidEq : p+q = z+w := by
    funext i
    have h1 := congrFun (twice_latticeMidpoint huP.symm) i
    have h2 := congrFun (twice_latticeMidpoint hvP.symm) i
    have h3 := congrFun (twice_latticeMidpoint huvP) i
    change p i + p i = w i + u i at h1
    change q i + q i = w i + v i at h2
    change z i + z i = u i + v i at h3
    change p i + q i = z i + w i
    omega
  have hpeq : paritySignature p + paritySignature q = paritySignature z + paritySignature w := by
    rw [← paritySignature_add, ← paritySignature_add, hmidEq]
  have hzw : z = w := by
    by_contra hne
    let Y : Finset (LatticePoint d) := {p,q,z,w}
    have hY : Y ⊆ X := by
      intro v hv
      simp only [Y, mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact hp
      · exact hq
      · exact hz
      · exact hw
    have hcard : Y.card = 4 := by
      dsimp [Y]
      simp [hpq,hpz,hpw,hqz,hqw,hne]
    have hsum : ∑ y ∈ Y, paritySignature y = 0 := by
      dsimp [Y]
      rw [sum_insert (by simp [hpq,hpz,hpw]), sum_insert (by simp [hqz,hqw]),
        sum_insert (by simpa using hne), sum_singleton, ← add_assoc, hpeq, paritySignature_add_self]
    exact four_subset_nonzero_sum hfour hzero hb hab hpar hinj hY hcard hsum
  have hpqP : paritySignature p = paritySignature q := by
    apply parity_eq_of_sum_zero
    rw [hpeq, hzw, paritySignature_add_self]
  have he : p+q=a+b := by
    rcases only_repeated_pair hb hab hpar hinj hp hq hpq hpqP with ⟨hp',hq'⟩ | ⟨hp',hq'⟩
    · rw [hp',hq']
    · rw [hp',hq',add_comm]
  have hcw : w = c := by
    rw [hzw, he, ← hc] at hmidEq
    funext i
    have hi := congrFun hmidEq i
    simp only [Pi.add_apply] at hi
    omega
  exact ⟨hcw,hzw.trans hcw⟩

private theorem vertex_three_four_nonzero {V X : Finset (LatticePoint 3)}
    (hX : X.card = 5) (hm : MidpointClosed V X) (hdis : Disjoint V X)
    (hfour : (X.image paritySignature).card = 4)
    (hzero : (∑ r ∈ X.image paritySignature, r) ≠ 0)
    {a b c : LatticePoint 3} (hb : b ∈ X) (hcX : c ∈ X) (hab : a ≠ b)
    (hpar : paritySignature a = paritySignature b) (hc : c+c=a+b)
    (hinj : Set.InjOn paritySignature (X.erase a : Set (LatticePoint 3))) :
    V.card ≤ 17 := by
  let S := X.image paritySignature
  let E : Finset (ParitySignature 3) := univ \ S
  let D := S.erase (paritySignature c)
  have hcS : paritySignature c ∈ S := mem_image_of_mem _ hcX
  have hE : E.card = 4 := by
    dsimp [E,S]
    rw [card_sdiff_of_subset (Finset.subset_univ _), card_univ, hfour]
    simp [ZMod.card]
  have hD : D.card = 3 := by dsimp [D]; rw [card_erase_of_mem hcS, hfour]
  have center_cap : (parityClass V (paritySignature c)).card ≤ 2 := by
    by_contra! h
    obtain ⟨u,v,w,hu,hv,hw,huv,huw,hvw⟩ := two_lt_card_iff.mp h
    obtain ⟨huV,huP⟩ := mem_filter.mp hu
    obtain ⟨hvV,hvP⟩ := mem_filter.mp hv
    obtain ⟨hwV,hwP⟩ := mem_filter.mp hw
    have hvC := (pair_forces_center hm hdis hfour hzero hb hab hpar hc hinj hcX
      huV hvV huv huP hvP).2
    have hwC := (pair_forces_center hm hdis hfour hzero hb hab hpar hc hinj hcX
      huV hwV huw huP hwP).2
    exact hvw (half_sum_injective (huP.trans hvP.symm) (huP.trans hwP.symm) (hvC.trans hwC.symm))
  have no_center_cap (r : ParitySignature 3) (hr : r ∈ D) : (parityClass V r).card ≤ 1 := by
    obtain ⟨hrc, hrS⟩ := mem_erase.mp hr
    obtain ⟨w, hw, hwP⟩ := mem_image.mp hrS
    by_contra! h
    obtain ⟨u,v,hu,hv,huv⟩ := one_lt_card_iff.mp h
    obtain ⟨huV,huP⟩ := mem_filter.mp hu
    obtain ⟨hvV,hvP⟩ := mem_filter.mp hv
    have hwc := (pair_forces_center hm hdis hfour hzero hb hab hpar hc hinj hw
      huV hvV huv (huP.trans hwP.symm) (hvP.trans hwP.symm)).1
    exact hrc (hwP.symm.trans (congrArg paritySignature hwc))
  have hbudget := vertex_card_le_by_charges V E D (fun r => by
    by_cases hr : r ∈ S
    · rw [ite_eq_right (fun h => (mem_sdiff.mp h).2 hr)]
      by_cases hrc : r = paritySignature c
      · subst r
        rw [ite_eq_right (notMem_erase _ _)]
        omega
      · have h := mem_erase.mpr ⟨hrc,hr⟩
        rw [ite_eq_left h]
        have := no_center_cap r h
        omega
    · rw [ite_eq_left (mem_sdiff.mpr ⟨mem_univ _,hr⟩), ite_eq_right (fun h => hr (mem_of_mem_erase h))]
      have := class_card_le_three_of_four_le_parities hX hm hfour.ge r
      omega)
  rw [hD, hE] at hbudget
  omega

/-- The four-signature case contributes at most eighteen vertices in three dimensions.
The zero-XOR case uses closure of the four signatures under triple sums. In the
other case a vertex pair in a represented class must have the repeated pair's center. -/
theorem vertex_three_le_eighteen_of_four_parities {V X : Finset (LatticePoint 3)}
    (hX : X.card = 5) (hm : MidpointClosed V X) (hdis : Disjoint V X)
    (hfour : (X.image paritySignature).card = 4) :
    V.card ≤ 18 := by
  obtain ⟨a,b,c,ha,hb,hcX,hab,_,_,hpar,hc,_,hinj,hdef⟩ :=
    four_signature_witness hX hm hdis hfour
  by_cases hzero : ∑ r ∈ X.image paritySignature, r = 0
  · exact vertex_three_four_zero hX hm hfour hzero ha hdef
  · exact (vertex_three_four_nonzero hX hm hdis hfour hzero hb hcX hab hpar hc hinj).trans (by decide)

#print axioms vertex_three_le_eighteen_of_four_parities

end KiwiLean.Wave2_6
