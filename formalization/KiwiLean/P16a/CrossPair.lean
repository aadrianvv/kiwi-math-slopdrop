module

public import KiwiLean.P16a.CrossPairBasic

/-! Preliminary pairing at the largest primes for the crossover bound. -/

@[expose] public section
namespace KiwiLean.P16a.Cross
open Finset Real
open scoped Nat.Prime
variable {ι : Type} [DecidableEq ι] {E F : Finset ι} {P : ι → Finset ℕ}
    {n t X : ℕ} {D d : ℝ} {i : Bool}

/-- Pair the selected labels at their very large prime. The remainders
are unions of two supports, each with a smaller logarithmic budget. -/
theorem pair_large (_hn : 1 ≤ n) (hX : π X ≤ t/10^12) (hD : 10^8 ≤ D)
    (_hDL : D ≤ 0.18*log n) (hX' : log n/3+D-100 ≤ log (X+1:ℝ))
    (hd : d = if i then log n/3-1.25*D else log n/3-D)
    (he : t/1000 ≤ E.card) (he' : E.card ≤ t)
    (hp : ∀ j ∈ E, P j ⊆ Nat.primesLE X)
    (ha : ∀ j ∈ E, admissible i n X (P j))
    (hf : F ⊆ E) (hf' : E.card ≤ 4*F.card)
    (hb : ∀ j ∈ F, 3 ≤ (tail d P j).card ∧ ∃ p ∈ tail d P j, log n/3 + 0.8*D < log p) :
    ∃ (x : ι → ℕ) (G : Finset (ι × ι)), labels G ⊆ E ∧ Pairing x G ∧
      t/10^6 ≤ G.card ∧ G.card ≤ t ∧
      ∀ e ∈ G, paired d P x e ⊆ Nat.primesLE X ∧
        (∀ p ∈ paired d P x e, log p ≤ log n/3+0.8*D) ∧
        ∃ B C : Finset ℕ, paired d P x e = B ∪ C ∧
          (∑ p ∈ B, log p) ≤ (if i then log n-(log n/3+D)+100 else log n-(log n/3+0.8*D)) ∧
          (∑ p ∈ C, log p) ≤ (if i then log n-(log n/3+D)+100 else log n-(log n/3+0.8*D)) := by
  choose! x hx hx' using fun j hj => (hb j hj).2
  obtain ⟨G,hG,hpair,hcard⟩ := pair_labels F x
  have hxsub : F.image x ⊆ Nat.primesLE X := by
    intro p h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact hp j (hf hj) (tail_sub d P j (hx j hj))
  have hxcard := card_le_card hxsub
  rw [Nat.primesLE_card_eq_primeCounting] at hxcard
  have hgcard := card_le_card (hG.trans hf)
  rw [hpair.count] at hgcard
  refine ⟨x,G,hG.trans hf,hpair,?_,by omega,?_⟩
  · norm_num at hX ⊢
    omega
  intro e heG
  have h₁ := hG ((Bicycle.mem_vertices _ _).mpr ⟨e,heG,Or.inl rfl⟩)
  have h₂ := hG ((Bicycle.mem_vertices _ _).mpr ⟨e,heG,Or.inr rfl⟩)
  have hrem (j) (h : j ∈ F) := remainder hD hX' hd (hp j (hf h)) (ha j (hf h))
    (hb j h).1 (hx j h) (hx' j h)
  obtain ⟨hb₁,hs₁⟩ := hrem _ h₁
  obtain ⟨hb₂,hs₂⟩ := hrem _ h₂
  rw [← hpair.same e heG] at hb₂ hs₂
  refine ⟨(erase_subset _ _).trans (union_subset
    ((tail_sub d P e.1).trans (hp _ (hf h₁))) ((tail_sub d P e.2).trans (hp _ (hf h₂)))),
    ?_,_,_,erase_union_distrib _ _ _,hs₁,hs₂⟩
  rw [paired,erase_union_distrib]
  exact fun p h => (mem_union.mp h).elim (hb₁ p) (hb₂ p)

/-- Recover both original labels per pair, paying at most one common
prime per pair and a single reservoir of all the small primes. -/
theorem lift_pairs {G T : Finset (ι × ι)} {x : ι → ℕ} {S : ℕ}
    (hp : ∀ j ∈ E, P j ⊆ Nat.primesLE X) (he : labels G ⊆ E) (hg : Pairing x G)
    (ht : T ⊆ G) (ha : (T.biUnion (paired d P x)).card + 2*S ≤ T.card)
    (hs : π ⌊exp (d+10000)⌋₊ ≤ S) :
    ((labels T).biUnion P).card + S ≤ (labels T).card := by
  let W := Nat.primesLE ⌊exp (d+10000)⌋₊
  have hW : W.card ≤ S := (Nat.primesLE_card_eq_primeCounting _).le.trans hs
  have hsub : labels T ⊆ E := (Bicycle.vertices_mono _ _ ht).trans he
  have hin : (labels T).biUnion P ⊆
      (T.biUnion (paired d P x) ∪ (labels T).image x) ∪ W := by
    intro p h
    obtain ⟨j,hj,hp'⟩ := mem_biUnion.mp h
    by_cases hbig : exp (d+10000) < (p:ℝ)
    · apply mem_union_left
      by_cases hpx : p = x j
      · exact mem_union_right _ (mem_image.mpr ⟨j,hj,hpx.symm⟩)
      have hq : p ∈ tail d P j := mem_filter.mpr ⟨hp',hbig⟩
      apply mem_union_left
      obtain ⟨e,he',rfl|rfl⟩ := (Bicycle.mem_vertices _ _).mp hj
      · exact mem_biUnion.mpr ⟨e,he',mem_erase.mpr ⟨hpx,mem_union_left _ hq⟩⟩
      · exact mem_biUnion.mpr ⟨e,he',mem_erase.mpr
          ⟨fun h => hpx (h.trans (hg.same e (ht he'))),mem_union_right _ hq⟩⟩
    · exact mem_union_right _ (Nat.mem_primesLE.mpr ⟨Nat.le_floor (not_lt.mp hbig),
        Nat.prime_of_mem_primesLE (hp j (hsub hj) hp')⟩)
  have hc := ((card_le_card hin).trans (card_union_le _ _)).trans
    (Nat.add_le_add (card_union_le _ _) hW)
  have := (hg.subset ht).first_le
  rw [(hg.subset ht).count]
  omega

end KiwiLean.P16a.Cross
