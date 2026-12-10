import KiwiLean.Wave32_6SteinerSupport.Haven

namespace KiwiLean.Wave32_6

open Finset
variable {V : Type*} [DecidableEq V] [Fintype V]

omit [Fintype V] in
theorem PSDForces.trans {G : SimpleGraph V} {A B C : Finset V}
    (h : PSDForces G A B) (k : PSDForces G B C) : PSDForces G A C := by
  induction k with
  | start => exact h
  | step _ e IH => exact .step IH e

theorem PSDForces.by_progress (G : SimpleGraph V) (A : Finset V)
    (h : ∀ B, A ⊆ B → B ≠ Finset.univ → ∃ u w, PSDMove G B u w) :
    PSDForces G A Finset.univ := by
  have H (B : Finset V) (hs : A ⊆ B) : PSDForces G B Finset.univ := by
    induction hn : Fintype.card V-B.card using Nat.strong_induction_on generalizing B with
    | h n ih =>
      by_cases he : B = Finset.univ
      · subst B; exact .start _
      · obtain ⟨u,w,hm⟩ := h B hs he
        have hcard : B.card < Fintype.card V := by
          rw [← Finset.card_univ]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,he⟩)
        have hN : Fintype.card V - (insert w B).card < n := by
          rw [Finset.card_insert_of_notMem hm.2.1]
          omega
        have HH := ih _ hN (insert w B) (hs.trans (Finset.subset_insert _ _)) rfl
        exact PSDForces.trans (.step (.start _) hm) HH
  exact H A (Finset.Subset.refl _)

open Finset
variable {P B : Type*} [DecidableEq P] [DecidableEq B] [Fintype P] [Fintype B]

def almostAllPoints (x y : P) : Finset (P ⊕ B) :=
  ((Finset.univ : Finset P) \ {x,y}).disjSum (∅ : Finset B)

omit [DecidableEq B] [Fintype B] in
theorem white_point_is_missing {x y p : P} {S : Finset (P ⊕ B)}
    (hS : almostAllPoints x y ⊆ S) (hp : Sum.inl p ∉ S) : p = x ∨ p = y := by
  by_contra! h
  exact hp (hS (by simp [almostAllPoints,h.1,h.2]))

omit [Fintype B] in
omit [Fintype B] in
theorem TripleSystem.exists_blue_in_block (D : TripleSystem P B) (b : B) (x y : P)
    {S : Finset (P ⊕ B)} (hS : almostAllPoints x y ⊆ S) :
    ∃ z ∈ D.pts b, Sum.inl z ∈ S := by
  by_contra! h
  have Hsub : D.pts b ⊆ {x,y} := by
    intro z hz
    exact Finset.mem_insert.mpr ((white_point_is_missing hS (h z hz)).imp id Finset.mem_singleton.mpr)
  have hc := Finset.card_le_card Hsub
  rw [D.three] at hc
  by_cases hh : x = y
  · simp [hh] at hc
  · rw [Finset.card_pair hh] at hc
    omega

omit [DecidableEq P] [DecidableEq B] [Fintype P] [Fintype B] in
theorem TripleSystem.last_white_point (D : TripleSystem P B) (S : Finset (P ⊕ B)) {b c : B}
    (h : Away D.graph S (.inr b) (.inr c)) (hne : c ≠ b) :
    ∃ p ∈ D.pts c, Sum.inl p ∉ S := by
  cases h with
  | refl => exact (hne rfl).elim
  | @tail v _ a e _ =>
    cases v with
    | inl p => exact ⟨p,(D.adj_PB _ _).mp e,a.finish⟩
    | inr d => exact (show False from e).elim

omit [DecidableEq P] [DecidableEq B] [Fintype P] [Fintype B] in
theorem TripleSystem.away_from_white_block (D : TripleSystem P B) (S : Finset (P ⊕ B)) (b : B)
    (hdegree : ∀ c, Sum.inr c ∉ S → ∀ u v, Sum.inl u ∉ S → Sum.inl v ∉ S →
      u ∈ D.pts c → v ∈ D.pts c → u = v)
    {v : P ⊕ B} (h : Away D.graph S (.inr b) v) :
    match v with
    | .inl p => p ∈ D.pts b
    | .inr c => c = b ∨ ∃ p, Sum.inl p ∉ S ∧ p ∈ D.pts b ∧ p ∈ D.pts c := by
  induction h with
  | refl => exact Or.inl rfl
  | @tail v w h e hw IH =>
    cases v with
    | inl p =>
      cases w with
      | inl q => exact (show False from e).elim
      | inr c =>
        exact Or.inr ⟨p,h.finish,IH,(D.adj_PB _ _).mp e⟩
    | inr c =>
      cases w with
      | inl q =>
        rcases IH with rfl | ⟨p,hp,hpb,hpc⟩
        · exact (D.adj_BP _ _).mp e
        · have he := hdegree c h.finish p q hp hw hpc ((D.adj_BP _ _).mp e)
          exact he ▸ hpb
      | inr e' => exact (show False from e).elim

theorem TripleSystem.psd_progress (D : TripleSystem P B) (x y : P) (hxy : x ≠ y)
    (S : Finset (P ⊕ B)) (hS : almostAllPoints x y ⊆ S) (hfull : S ≠ Finset.univ) :
    ∃ u w, PSDMove D.graph S u w := by
  classical
  let b := D.pairBlock x y hxy
  have hb := D.pairBlock_owns x y hxy
  by_cases hB : Sum.inr b ∈ S
  · have hdegree (c : B) (hc : Sum.inr c ∉ S) (u v : P)
        (hu : Sum.inl u ∉ S) (hv : Sum.inl v ∉ S) (huc : u ∈ D.pts c) (hvc : v ∈ D.pts c) : u = v := by
      rcases white_point_is_missing hS hu with hx | hx <;>
      rcases white_point_is_missing hS hv with hy | hy
      · exact hx.trans hy.symm
      · have He : c = b := D.pairBlock_eq x y hxy (hx ▸ huc) (hy ▸ hvc)
        exact (hc (He.symm ▸ hB)).elim
      · have He : c = b := D.pairBlock_eq x y hxy (hy ▸ hvc) (hx ▸ huc)
        exact (hc (He.symm ▸ hB)).elim
      · exact hx.trans hy.symm
    by_cases hwhite : ∃ c : B, Sum.inr c ∉ S
    · obtain ⟨c,hc⟩ := hwhite
      obtain ⟨p,hp,hpb⟩ := D.exists_blue_in_block c x y hS
      refine ⟨.inl p,.inr c,hpb,hc,(D.adj_PB _ _).mpr hp,?_⟩
      intro v hav ha
      cases v with
      | inl q => exact (show False from ha).elim
      | inr e =>
        rcases D.away_from_white_block S c hdegree hav with he | ⟨q,hq,hqc,hqe⟩
        · exact congrArg Sum.inr he
        · have hpq : p ≠ q := fun H => hq (H ▸ hpb)
          have h1 := D.pairBlock_eq p q hpq hp hqc
          have h2 := D.pairBlock_eq p q hpq ((D.adj_PB _ _).mp ha) hqe
          exact congrArg Sum.inr (h2.trans h1.symm)
    · push Not at hwhite
      have hsome : ∃ w : P ⊕ B, w ∉ S := by
        by_contra! H
        exact hfull (Finset.eq_univ_of_forall H)
      obtain ⟨w,hw⟩ := hsome
      cases w with
      | inr c => exact (hw (hwhite c)).elim
      | inl z =>
        have hz : z ∈ D.pts b := by
          rcases white_point_is_missing hS hw with rfl | rfl
          · exact hb.1
          · exact hb.2
        refine ⟨.inr b,.inl z,hB,hw,(D.adj_BP _ _).mpr hz,?_⟩
        intro v hv hadj
        have isol (v : P ⊕ B) (h : D.graph.Adj (.inl z) v) : v ∈ S := by
          cases v with
          | inl p => exact (show False from h).elim
          | inr c => exact hwhite c
        clear hadj
        induction hv with
        | refl => rfl
        | @tail v w _ e hw' IH =>
          rw [IH] at e
          exact (hw' (isol _ e)).elim
  · obtain ⟨z,hz,hzS⟩ := D.exists_blue_in_block b x y hS
    refine ⟨.inl z,.inr b,hzS,hB,(D.adj_PB _ _).mpr hz,?_⟩
    intro v hv hvz
    cases v with
    | inl q => exact (show False from hvz).elim
    | inr c =>
      by_cases he : c = b
      · exact congrArg Sum.inr he
      · obtain ⟨p,hpc,hpS⟩ := D.last_white_point S hv he
        rcases white_point_is_missing hS hpS with heX | heY
        · have hxS : Sum.inl x ∉ S := heX ▸ hpS
          have hne : z ≠ x := fun H => hxS (H ▸ hzS)
          have H1 := D.pairBlock_eq z x hne hz hb.1
          have H2 := D.pairBlock_eq z x hne ((D.adj_PB _ _).mp hvz) (heX ▸ hpc)
          exact congrArg Sum.inr (H2.trans H1.symm)
        · have hyS : Sum.inl y ∉ S := heY ▸ hpS
          have hne : z ≠ y := fun H => hyS (H ▸ hzS)
          have H1 := D.pairBlock_eq z y hne hz hb.2
          have H2 := D.pairBlock_eq z y hne ((D.adj_PB _ _).mp hvz) (heY ▸ hpc)
          exact congrArg Sum.inr (H2.trans H1.symm)

end KiwiLean.Wave32_6
