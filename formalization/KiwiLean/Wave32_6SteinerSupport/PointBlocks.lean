import KiwiLean.Wave32_6SteinerSupport.Forcing

namespace KiwiLean.Wave32_6

open Finset
variable {P B : Type*}

structure TripleSystem (P B : Type*) where
  pts : B → Finset P
  three : ∀ b, (pts b).card = 3
  pair_unique : ∀ x y, x ≠ y → ∃! b, x ∈ pts b ∧ y ∈ pts b

def TripleSystem.graph (D : TripleSystem P B) : SimpleGraph (P ⊕ B) where
  Adj
    | .inl x, .inr b => x ∈ D.pts b
    | .inr b, .inl x => x ∈ D.pts b
    | _, _ => False
  symm := ⟨by intros a b h; cases a <;> cases b <;> exact h⟩
  loopless := ⟨by intro a h; cases a <;> exact h⟩

@[simp] theorem TripleSystem.adj_PB (D : TripleSystem P B) (p : P) (b : B) :
    D.graph.Adj (.inl p) (.inr b) ↔ p ∈ D.pts b := Iff.rfl

@[simp] theorem TripleSystem.adj_BP (D : TripleSystem P B) (p : P) (b : B) :
    D.graph.Adj (.inr b) (.inl p) ↔ p ∈ D.pts b := Iff.rfl

noncomputable def TripleSystem.pairBlock (D : TripleSystem P B) (u v : P) (h : u ≠ v) : B :=
  Classical.choose (D.pair_unique u v h)

theorem TripleSystem.pairBlock_owns (D : TripleSystem P B) (u v : P) (h : u ≠ v) :
    u ∈ D.pts (D.pairBlock u v h) ∧ v ∈ D.pts (D.pairBlock u v h) :=
  (Classical.choose_spec (D.pair_unique u v h)).1

theorem TripleSystem.pairBlock_eq (D : TripleSystem P B) (u v : P) (h : u ≠ v) {b : B}
    (hu : u ∈ D.pts b) (hv : v ∈ D.pts b) : b = D.pairBlock u v h :=
  (Classical.choose_spec (D.pair_unique u v h)).2 b ⟨hu,hv⟩

theorem TripleSystem.join_pair (D : TripleSystem P B) (S : Finset (P ⊕ B)) {u v : P}
    (h : u ≠ v) (hu : Sum.inl u ∉ S) (hv : Sum.inl v ∉ S)
    (hb : Sum.inr (D.pairBlock u v h) ∉ S) : Away D.graph S (.inl u) (.inl v) :=
  Away.tail (Away.tail (Away.refl hu) ((D.adj_PB _ _).mpr (D.pairBlock_owns u v h).1) hb)
    ((D.adj_BP _ _).mpr (D.pairBlock_owns u v h).2) hv

variable [DecidableEq P] [DecidableEq B] [Fintype P]

def survivors (S : Finset (P ⊕ B)) : Finset P := Finset.univ \ S.toLeft

omit [DecidableEq B] in
@[simp] theorem mem_survivors {S : Finset (P ⊕ B)} {p : P} :
    p ∈ survivors S ↔ Sum.inl p ∉ S := by simp [survivors]

omit [DecidableEq B] in
theorem survivors_budget (S : Finset (P ⊕ B)) :
    (survivors S).card + S.card = Fintype.card P + S.toRight.card := by
  have H := Finset.card_toLeft_add_card_toRight (u := S)
  have ht := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S.toLeft)
  rw [Finset.card_univ] at ht
  change (survivors S).card + S.toLeft.card = _ at ht
  omega

open Finset
variable {P B : Type*} [DecidableEq P] [DecidableEq B] [Fintype P]

theorem TripleSystem.split_bound (D : TripleSystem P B) (S : Finset (P ⊕ B)) (A C : Finset P)
    (hA : A ⊆ survivors S) (hC : C ⊆ survivors S) (hd : Disjoint A C)
    (hsep : ∀ u ∈ A, ∀ v ∈ C, ¬ Away D.graph S (.inl u) (.inl v)) :
    A.card * C.card ≤ 2 * S.toRight.card := by
  classical
  let W := A ×ˢ C
  have neq (w : P × P) (hw : w ∈ W) : w.1 ≠ w.2 := by
    intro he
    have H := Finset.mem_product.mp hw
    exact (Finset.disjoint_left.mp hd H.1) (he ▸ H.2)
  let f (w : P×P) : Option B := if h : w.1 ≠ w.2 then some (D.pairBlock w.1 w.2 h) else none
  let T := S.toRight.image some
  have Hmaps : (W : Set (P × P)).MapsTo f T := by
    intro w hw
    have hn := neq w hw
    have H := Finset.mem_product.mp hw
    have hdel : Sum.inr (D.pairBlock w.1 w.2 hn) ∈ S := by
      by_contra hb
      exact hsep w.1 H.1 w.2 H.2 (D.join_pair S hn (mem_survivors.mp (hA H.1))
        (mem_survivors.mp (hC H.2)) hb)
    change f w ∈ T
    simp [f,hn,T,hdel]
  have hcard : W.card = ∑ b ∈ T, (W.filter (fun w => f w = b)).card :=
    Finset.card_eq_sum_card_fiberwise Hmaps
  have each (z : Option B) (hz : z ∈ T) : (W.filter fun w => f w = z).card ≤ 2 := by
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hz
    let L := A ∩ D.pts b
    let R := C ∩ D.pts b
    have Hsub : (W.filter fun w => f w = some b) ⊆ L ×ˢ R := by
      intro w hw
      obtain ⟨hw,he⟩ := Finset.mem_filter.mp hw
      have hh := Finset.mem_product.mp hw
      have hN := neq w hw
      have heB : D.pairBlock w.1 w.2 hN = b := by simpa [f,hN] using he
      have H := D.pairBlock_owns w.1 w.2 hN
      rw [heB] at H
      exact Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨hh.1,H.1⟩,Finset.mem_inter.mpr ⟨hh.2,H.2⟩⟩
    have hdLR : Disjoint L R := Finset.disjoint_left.mpr (fun x hx hy =>
      Finset.disjoint_left.mp hd (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).1)
    have hbnd : L.card + R.card ≤ 3 := by
      rw [← Finset.card_union_of_disjoint hdLR, ← D.three b]
      exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
    have H : L.card * R.card ≤ 2 := by
      have hL : L.card ≤ 3 := by omega
      interval_cases he : L.card <;> omega
    exact (Finset.card_le_card Hsub).trans (by simpa using H)
  calc
    _ = W.card := (Finset.card_product _ _).symm
    _ = _ := hcard
    _ ≤ ∑ _ ∈ T, (2 : ℕ) := Finset.sum_le_sum each
    _ = _ := by
      have ht : T.card = S.toRight.card := Finset.card_image_of_injective _ (Option.some_injective B)
      simp [ht,mul_comm]

open Finset
variable {P B : Type*} [DecidableEq P] [DecidableEq B] [Fintype P]

noncomputable def TripleSystem.pointComp (D : TripleSystem P B) (S : Finset (P ⊕ B)) (p : P) :
    Finset P := by
  classical
  exact (survivors S).filter (fun q => Away D.graph S (.inl p) (.inl q))

omit [DecidableEq B] in
theorem TripleSystem.mem_pointComp (D : TripleSystem P B) {S : Finset (P ⊕ B)} {p q : P} :
    q ∈ D.pointComp S p ↔ Away D.graph S (.inl p) (.inl q) := by
  classical
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    exact Finset.mem_filter.mpr ⟨mem_survivors.mpr h.finish,h⟩

omit [DecidableEq B] in
theorem TripleSystem.pointComp_subset (D : TripleSystem P B) (S : Finset (P ⊕ B)) (p : P) :
    D.pointComp S p ⊆ survivors S :=
  fun _ h => mem_survivors.mpr (D.mem_pointComp.mp h).finish

theorem TripleSystem.no_large_split (D : TripleSystem P B) (S : Finset (P ⊕ B))
    (hS : S.card ≤ Fintype.card P - 3) (hv : 3 ≤ Fintype.card P) (A C : Finset P)
    (hA : A ⊆ survivors S) (hC : C ⊆ survivors S) (hd : Disjoint A C) (hcover : A ∪ C = survivors S)
    (hsep : ∀ u ∈ A, ∀ v ∈ C, ¬ Away D.graph S (.inl u) (.inl v)) :
    ¬ (2 ≤ A.card ∧ 2 ≤ C.card) := by
  intro ⟨a,c⟩
  have H := D.split_bound S A C hA hC hd hsep
  have Hsum := Finset.card_union_of_disjoint hd
  rw [hcover] at Hsum
  have Hbud := survivors_budget S
  have hz : (2 : ℤ)*(A.card+C.card-2) ≤ (A.card : ℤ)*C.card := by
    nlinarith [mul_nonneg (show 0 ≤ (A.card : ℤ)-2 by omega) (show 0 ≤ (C.card : ℤ)-2 by omega)]
  have hi : (A.card : ℤ)*C.card ≤ 2*(S.toRight.card : ℤ) := by exact_mod_cast H
  omega

theorem TripleSystem.dominant_of_pair (D : TripleSystem P B) (S : Finset (P ⊕ B))
    (hS : S.card ≤ Fintype.card P - 3) (hv : 3 ≤ Fintype.card P) (p : P)
    (hpair : 2 ≤ (D.pointComp S p).card) :
    (survivors S).card ≤ (D.pointComp S p).card+1 := by
  let A := D.pointComp S p
  let C := survivors S \ A
  have hA := D.pointComp_subset S p
  have hC : C ⊆ survivors S := Finset.sdiff_subset
  have hdis : Disjoint A C := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.mem_sdiff.mp hy).2 hx
  have hcover : A ∪ C = survivors S := by
    exact Finset.union_sdiff_of_subset hA
  have hsep : ∀ u ∈ A, ∀ v ∈ C, ¬ Away D.graph S (.inl u) (.inl v) := by
    intro u hu v hv h
    exact (Finset.mem_sdiff.mp hv).2 (D.mem_pointComp.mpr ((D.mem_pointComp.mp hu).trans h))
  have H := D.no_large_split S hS hv A C hA hC hdis hcover hsep
  have hc : C.card ≤ 1 := by
    by_contra! h
    exact H ⟨hpair,by omega⟩
  have hsum := Finset.card_union_of_disjoint hdis
  rw [hcover] at hsum
  change (survivors S).card ≤ A.card+1
  omega

open Finset
variable {P B : Type*} [DecidableEq P] [DecidableEq B] [Fintype P]

theorem TripleSystem.exists_pair_on_small_cut (D : TripleSystem P B) (S : Finset (P ⊕ B))
    (hS : S.card ≤ Fintype.card P - 3) (hv : 3 ≤ Fintype.card P) :
    ∃ p, 2 ≤ (D.pointComp S p).card := by
  classical
  have Hbud := survivors_budget S
  have ht : 3 ≤ (survivors S).card := by omega
  by_contra! hno
  have hsep (x y : P) (hx : x ∈ survivors S) (hxy : x ≠ y) :
      ¬ Away D.graph S (.inl x) (.inl y) := by
    intro hp
    have Hsub : ({x,y} : Finset P) ⊆ D.pointComp S x := by
      intro z hz
      rcases Finset.mem_insert.mp hz with he | he
      · subst z
        exact D.mem_pointComp.mpr (Away.refl (mem_survivors.mp hx))
      · have : z = y := Finset.mem_singleton.mp he
        subst z
        exact D.mem_pointComp.mpr hp
    have H := Finset.card_le_card Hsub
    rw [Finset.card_pair hxy] at H
    exact (hno x).not_ge H
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (survivors S).card)
  by_cases h3 : (survivors S).card = 3
  · have hb : S.toRight.card = 0 := by omega
    have hdel : Sum.inr (D.pairBlock x y hxy) ∉ S := by
      intro H
      have hh := Finset.card_pos.mpr ⟨_,Finset.mem_toRight.mpr H⟩
      omega
    exact hsep x y hx hxy (D.join_pair S hxy (mem_survivors.mp hx) (mem_survivors.mp hy) hdel)
  · let A : Finset P := {x,y}
    let C := survivors S \ A
    have hA : A ⊆ survivors S := Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hy⟩
    have hC : C ⊆ survivors S := Finset.sdiff_subset
    have ha : A.card = 2 := Finset.card_pair hxy
    have hsum : C.card + A.card = (survivors S).card := Finset.card_sdiff_add_card_eq_card hA
    have hc : 2 ≤ C.card := by omega
    have hdis : Disjoint A C := Finset.disjoint_left.mpr
      (fun p hp hq => (Finset.mem_sdiff.mp hq).2 hp)
    have hcover := Finset.union_sdiff_of_subset hA
    apply D.no_large_split S hS hv A C hA hC hdis hcover _ ⟨by omega,hc⟩
    intro u hu v hvc
    apply hsep u v (hA hu)
    intro he
    exact (Finset.disjoint_left.mp hdis hu) (he ▸ hvc)

omit [DecidableEq B] in
theorem TripleSystem.monotone_pointComp (D : TripleSystem P B)
    {S T : Finset (P ⊕ B)} (hs : S ⊆ T) (p : P) :
    D.pointComp T p ⊆ D.pointComp S p :=
  fun _ h => D.mem_pointComp.mpr ((D.mem_pointComp.mp h).antitone hs)

omit [DecidableEq B] in
theorem TripleSystem.meets_dominant (D : TripleSystem P B)
    {S T : Finset (P ⊕ B)} (hs : S ⊆ T) (p q : P)
    (hp : (survivors S).card ≤ (D.pointComp S p).card+1)
    (hq : 2 ≤ (D.pointComp T q).card) :
    Away D.graph S (.inl p) (.inl q) := by
  let C := D.pointComp S p
  let W := D.pointComp T q
  have hsub : W ⊆ survivors S := (D.monotone_pointComp hs q).trans (D.pointComp_subset S q)
  by_contra! hb
  have H : Disjoint C W := by
    apply Finset.disjoint_left.mpr
    intro z hcz hwz
    have h1 := D.mem_pointComp.mp hcz
    have h2 := (D.mem_pointComp.mp hwz).antitone hs
    exact hb (h1.trans h2.symm)
  have hc := Finset.card_le_card (Finset.union_subset (D.pointComp_subset S p) hsub)
  rw [Finset.card_union_of_disjoint H] at hc
  change _ ≤ C.card+1 at hp
  change 2 ≤ W.card at hq
  omega

end KiwiLean.Wave32_6
