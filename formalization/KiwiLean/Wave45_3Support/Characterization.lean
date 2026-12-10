import KiwiLean.Wave45_3Support.Witness

namespace KiwiLean.Wave45_3

variable {n : ℕ} {c : Fin n}
open Finset Function

section Rank
variable {N : ℕ} {W : Type*} [LinearOrder W]

def Ending (π : Fin N → W) (x : Fin N) (k : ℕ) : Prop :=
  ∃ f : Fin (k+1) → Fin N, StrictMono f ∧ StrictMono (π ∘ f) ∧ f (Fin.last k) = x

noncomputable def rank (π : Fin N → W) (x : Fin N) : ℕ :=
  @Nat.findGreatest (Ending π x) (Classical.decPred _) N

theorem ending_rank (π : Fin N → W) (x : Fin N) : Ending π x (rank π x) := by
  classical
  apply Nat.findGreatest_spec (Nat.zero_le N)
  exact ⟨fun _ => x, fun i j h => (h.ne (Fin.ext (by have := i.isLt; have := j.isLt; omega))).elim,
    fun i j h => (h.ne (Fin.ext (by have := i.isLt; have := j.isLt; omega))).elim, rfl⟩

theorem rank_ge (π : Fin N → W) (x : Fin N) {k : ℕ} (h : Ending π x k) : k ≤ rank π x := by
  classical
  obtain ⟨f,hf,_,_⟩ := h
  have hh : k+1 ≤ N := by simpa using Fintype.card_le_of_injective f hf.injective
  exact Nat.le_findGreatest (by omega) ⟨f,hf,‹_›,‹_›⟩

theorem strictMono_snoc_last {k : ℕ} {T : Type*} [Preorder T] {g : Fin (k+1) → T}
    (hg : StrictMono g) {x : T} (hx : g (Fin.last k) < x) : StrictMono (Fin.snoc g x) := by
  intro i j hij
  rcases Fin.eq_castSucc_or_eq_last i with ⟨i,rfl⟩|rfl <;>
    rcases Fin.eq_castSucc_or_eq_last j with ⟨j,rfl⟩|rfl
  · rw [Fin.snoc_castSucc,Fin.snoc_castSucc]
    exact hg hij
  · rw [Fin.snoc_castSucc,Fin.snoc_last]
    exact (hg.monotone (Fin.le_last i)).trans_lt hx
  · exfalso
    exact (not_lt_of_ge (Fin.le_last j.castSucc)) hij
  · exact (hij.false).elim

theorem rank_lt (π : Fin N → W) {x y : Fin N} (hxy : x < y) (hv : π x < π y) :
    rank π x < rank π y := by
  obtain ⟨f,hf,hfv,he⟩ := ending_rank π x
  let g : Fin (rank π x + 1 + 1) → Fin N := Fin.snoc f y
  have hfg : π ∘ g = Fin.snoc (π ∘ f) (π y) := by
    funext j
    rcases Fin.eq_castSucc_or_eq_last j with ⟨j,rfl⟩|rfl <;> simp [g]
  have hel : f (Fin.last (rank π x)) < y := he.symm ▸ hxy
  have hev : (π ∘ f) (Fin.last (rank π x)) < π y := by simpa [he] using hv
  apply rank_ge (k := rank π x + 1) π y
  exact ⟨g, strictMono_snoc_last hf hel, hfg ▸ strictMono_snoc_last hfv hev, Fin.snoc_last _ _⟩

theorem truncate_first {k m : ℕ} (h : m ≤ k) :
    ∃ f : Fin (m+1) → Fin (k+1), StrictMono f ∧ (f (Fin.last m)).val = m := by
  exact ⟨Fin.castLE (by omega), fun _ _ ht => ht, rfl⟩

theorem truncate_last {k m : ℕ} (h : m ≤ k) :
    ∃ f : Fin (m+1) → Fin (k+1), StrictMono f ∧ f (Fin.last m) = Fin.last k := by
  refine ⟨fun i => ⟨k-m+i.val,by have := i.isLt; omega⟩, ?_, ?_⟩
  · intro i j h
    change k-m+i.val < k-m+j.val
    exact Nat.add_lt_add_left h _
  · apply Fin.ext
    change k-m+m=k
    omega

end Rank

section FixedPerm

local notation "Nₙ" => n*n+1

def down (π : Equiv.Perm (Fin Nₙ)) (x : Fin Nₙ) : (Fin Nₙ)ᵒᵈ := π x

theorem rank_down_le {π : Equiv.Perm (Fin Nₙ)}
    (h : ¬∃ f : Fin (n+1) ↪o Fin Nₙ, StrictAnti (π ∘ f)) (x : Fin Nₙ) :
    rank (down π) x < n := by
  by_contra hn
  obtain ⟨f,hf,hvf,_⟩ := ending_rank (down π) x
  obtain ⟨k,hk,_⟩ := truncate_last (le_of_not_gt hn)
  exact h ⟨(OrderEmbedding.ofStrictMono _ (hf.comp hk)), hvf.comp hk⟩

theorem rank_up_le {e : Fin (n+1) ↪o Fin Nₙ} {π : Equiv.Perm (Fin Nₙ)}
    (h : ∀ f : Fin (n+1) ↪o Fin Nₙ, StrictMono (π ∘ f) → f = e) (x : Fin Nₙ) :
    rank π x ≤ n := by
  by_contra hn
  obtain ⟨f,hf,hvf,_⟩ := ending_rank π x
  have h' : n ≤ rank π x := by omega
  obtain ⟨k,hk,h1⟩ := truncate_first h'
  obtain ⟨l,hl,h2⟩ := truncate_last h'
  have e1 := h (OrderEmbedding.ofStrictMono _ (hf.comp hk)) (hvf.comp hk)
  have e2 := h (OrderEmbedding.ofStrictMono _ (hf.comp hl)) (hvf.comp hl)
  have he : f (k (Fin.last n)) = f (l (Fin.last n)) :=
    (congrArg (fun (g : Fin (n+1) ↪o Fin Nₙ) => g (Fin.last n)) (e1.trans e2.symm))
  have hh := hf.injective he
  rw [h2] at hh
  have hv := congrArg Fin.val hh
  change (k (Fin.last n)).val = rank π x at hv
  omega

theorem rank_up_eq_n_only {e : Fin (n+1) ↪o Fin Nₙ} {π : Equiv.Perm (Fin Nₙ)}
    (h : ∀ f : Fin (n+1) ↪o Fin Nₙ, StrictMono (π ∘ f) → f = e)
    (x : Fin Nₙ) (hx : rank π x = n) :
    x = e (Fin.last n) := by
  obtain ⟨f,hf,hvf,hx'⟩ := ending_rank π x
  obtain ⟨k,hk,hl⟩ := truncate_last hx.ge
  have h' := h (OrderEmbedding.ofStrictMono _ (hf.comp hk)) (hvf.comp hk)
  have hh := congrArg (fun (g : Fin (n+1) ↪o Fin Nₙ) => g (Fin.last n)) h'
  change f (k (Fin.last n)) = e (Fin.last n) at hh
  rwa [hl,hx'] at hh

theorem rank_up_on_marked {e : Fin (n+1) ↪o Fin Nₙ} {π : Equiv.Perm (Fin Nₙ)}
    (hu : StrictMono (π ∘ e))
    (h : ∀ f : Fin (n+1) ↪o Fin Nₙ, StrictMono (π ∘ f) → f = e)
    (i : Fin (n+1)) :
    rank π (e i) = i.val := by
  let f (i : Fin (n+1)) : Fin (n+1) := ⟨rank π (e i),Nat.lt_succ_of_le (rank_up_le h _)⟩
  have hf : StrictMono f := by
    intro a b ht
    exact rank_lt π (e.strictMono ht) (hu ht)
  exact congrArg Fin.val (congrFun (fin_strictMono_self hf) i)

end FixedPerm

section RankGrid
local notation "Nₙ" => n*n+1


theorem before_of_coordinate {e : Fin (n+1) ↪o Fin Nₙ} {π : Equiv.Perm (Fin Nₙ)} (hup : ∀ f : Fin (n+1) ↪o Fin Nₙ, StrictMono (π ∘ f) → f = e)
    (hdown : ¬∃ f : Fin (n+1) ↪o Fin Nₙ, StrictAnti (π ∘ f)) :
    ∃ (c : Fin n) (p : Cell n c ≃ Fin Nₙ),
      (∀ a, rank π (p a) = a.row.val ∧ rank (down π) (p a) = a.col.val) ∧
      (∀ a b, a.row ≤ b.row → a.col ≤ b.col → a ≠ b → p a < p b) ∧
      (∀ a b, a.row < b.row → b.col < a.col → π (p a) < π (p b)) := by
  let c : Fin n := ⟨rank (down π) (e (Fin.last n)), rank_down_le hdown _⟩
  let lab (x : Fin Nₙ) : Cell n c :=
    ⟨⟨rank π x,Nat.lt_succ_of_le (rank_up_le hup x)⟩,⟨rank (down π) x,rank_down_le hdown x⟩,
      fun h => Fin.ext (by rw [rank_up_eq_n_only hup x h])⟩
  have labinj : Function.Injective lab := by
    have aux (x y : Fin Nₙ) (he : lab x = lab y) (ht : x < y) : False := by
      have hrow := congrArg (fun a : Cell n c => a.row.val) he
      have hcol := congrArg (fun a : Cell n c => a.col.val) he
      rcases lt_or_gt_of_ne (fun h => ht.ne (π.injective h)) with h | h
      · exact (rank_lt π ht h).ne hrow
      · exact (rank_lt (down π) ht h).ne hcol
    intro x y he
    rcases lt_trichotomy x y with h | h | h
    · exact (aux x y he h).elim
    · exact h
    · exact (aux y x he.symm h).elim
  let lp : Fin Nₙ ≃ Cell n c := Equiv.ofBijective lab
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨labinj, by simp [card_cells]⟩)
  let p := lp.symm
  have hp (a : Cell n c) : lab (p a) = a := lp.apply_symm_apply a
  have prow (a : Cell n c) : rank π (p a) = a.row.val :=
    congrArg (fun v : Cell n c => v.row.val) (hp a)
  have pcol (a : Cell n c) : rank (down π) (p a) = a.col.val :=
    congrArg (fun v : Cell n c => v.col.val) (hp a)
  refine ⟨c,p,fun a => ⟨prow a,pcol a⟩,?_,?_⟩
  · intro a b hr hcol hne
    by_contra ht
    have hPos : p b < p a := lt_of_le_of_ne (le_of_not_gt ht) (fun h => hne (p.injective h.symm))
    rcases lt_or_gt_of_ne (fun h => hne (p.injective (π.injective h))) with h | h
    · have hrank := rank_lt (down π) hPos h
      rw [pcol,pcol] at hrank
      exact (not_lt_of_ge hcol) hrank
    · have hrank := rank_lt π hPos h
      rw [prow,prow] at hrank
      exact (not_lt_of_ge hr) hrank
  · intro a b hr hcol
    by_contra ht
    have hva : π (p b) < π (p a) := lt_of_le_of_ne (le_of_not_gt ht)
      (fun he => hr.ne (congrArg Cell.row (p.injective (π.injective he.symm))))
    rcases lt_or_gt_of_ne
      (fun he => hr.ne (congrArg Cell.row (p.injective he))) with hpos | hpos
    · have h := rank_lt (down π) hpos hva
      rw [pcol,pcol] at h
      exact (not_lt_of_gt hcol) h
    · have h := rank_lt π hpos hva
      rw [prow,prow] at h
      exact (not_lt_of_gt hr) h

/-- Concatenate a prefix ending at x with the marked suffix past row i. -/
theorem prefix_splice {e : Fin (n+1) ↪o Fin Nₙ} {π : Equiv.Perm (Fin Nₙ)} {i : Fin (n+1)} (hn : i.val < n) {x : Fin Nₙ}
    (hu : StrictMono (π ∘ e)) (h : Ending π x i.val)
    (hx : x < e ⟨i.val+1,by omega⟩) (hv : π x < π (e ⟨i.val+1,by omega⟩)) :
    ∃ f : Fin (n+1) ↪o Fin Nₙ, StrictMono (π ∘ f) ∧ f i = x := by
  obtain ⟨g,hg,hgv,he⟩ := h
  let j : Fin (n+1) := ⟨i.val+1, by omega⟩
  let f (z : Fin (n+1)) : Fin Nₙ :=
    if h : z.val ≤ i.val then g ⟨z.val,by omega⟩ else e z
  have split {T : Type} [Preorder T] (w : Fin Nₙ → T)
      (hg' : StrictMono (w ∘ g)) (he' : StrictMono (w ∘ e))
      (hcut : w x < w (e j)) : StrictMono (w ∘ f) := by
    intro a b hab
    have hab' : a.val < b.val := hab
    change w (f a) < w (f b)
    by_cases ha : a.val ≤ i.val <;> by_cases hb : b.val ≤ i.val
    · simp only [f,dite_eq_left ha,dite_eq_left hb]
      exact hg' hab'
    · simp only [f,dite_eq_left ha,dite_eq_right hb]
      have h1 : j ≤ b := by change i.val+1 ≤ b.val; omega
      have h2 := hg'.monotone (Fin.le_last (⟨a.val,by omega⟩ : Fin (i.val+1)))
      change w (g ⟨a.val,by omega⟩) ≤ w (g (Fin.last i.val)) at h2
      rw [he] at h2
      exact (h2.trans_lt hcut).trans_le (he'.monotone h1)
    · omega
    · simp only [f,dite_eq_right ha,dite_eq_right hb]
      exact he' hab
  have hf : StrictMono f := split (fun x : Fin Nₙ => x) hg e.strictMono hx
  refine ⟨OrderEmbedding.ofStrictMono f hf, split π hgv hu hv, ?_⟩
  change f i = x
  simp only [f,dite_eq_left le_rfl]
  exact he

#print axioms before_of_coordinate
#print axioms prefix_splice
end RankGrid

theorem card_unmarked_before {m N : ℕ} (e : Fin m ↪o Fin N) (r : Fin m) :
    (offSlots e ∩ Finset.Iio (e r)).card = (e r).val - r.val := by
  let A := offSlots e
  have he : Finset.univ.image e ∩ Finset.Iio (e r) = (Finset.Iio r).image e := by
    ext x; simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Iio]
    constructor
    · rintro ⟨⟨a,rfl⟩,h⟩
      exact ⟨a,e.lt_iff_lt.mp h,rfl⟩
    · rintro ⟨a,h,rfl⟩
      exact ⟨⟨a,rfl⟩, e.strictMono h⟩
  have hpart : (A ∩ Finset.Iio (e r)) ∪ (Finset.univ.image e ∩ Finset.Iio (e r)) =
      Finset.Iio (e r) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, A, offSlots, Finset.mem_compl]
    tauto
  have hdis : Disjoint (A ∩ Finset.Iio (e r)) (Finset.univ.image e ∩ Finset.Iio (e r)) := by
    apply Finset.disjoint_left.mpr
    intro x h1 h2
    exact (Finset.mem_compl.mp (Finset.mem_inter.mp h1).1) (Finset.mem_inter.mp h2).1
  have hcnt := Finset.card_union_of_disjoint hdis
  rw [hpart,he,Finset.card_image_of_injective _ e.injective, Fin.card_Iio, Fin.card_Iio] at hcnt
  change (e r).val = (offSlots e ∩ Finset.Iio (e r)).card + r.val at hcnt
  omega

section BoundsNecessity
local notation "Nₙ" => n*n+1

def leftCell (c : Fin n) (i : Fin n) (j : Fin (leftWidth c)) : Cell n c :=
  ⟨Fin.castSucc i, ⟨j.val,j.isLt.trans c.isLt⟩, by intro h; exact (i.isLt.ne h).elim⟩

def rightCell (c : Fin n) (i : Fin n) (j : Fin (rightWidth c)) : Cell n c :=
  ⟨Fin.castSucc i, ⟨c.val+1+j.val, by
    have := j.isLt
    have := c.isLt
    unfold rightWidth at *
    omega⟩, by intro h; exact (i.isLt.ne h).elim⟩

theorem bounds_of_unique {e : Fin (n+1) ↪o Fin Nₙ} (h : UniqueAt e) :
    ∃ c : Fin n, Bounds c e := by
  classical
  obtain ⟨π, hu,huni,hdown⟩ := h
  obtain ⟨c,p,hrank,hpos,hdiag⟩ := before_of_coordinate huni hdown
  have hmark : ∀ i, p (marked (c := c) i) = e i := by
    let f (i : Fin (n+1)) := p (marked (c := c) i)
    have hf : StrictMono f := by
      intro i j h
      exact hpos _ _ h.le le_rfl (fun he => h.ne (congrArg Cell.row he))
    have hv : StrictMono (π ∘ f) := by
      intro i j h
      change π (f i) < π (f j)
      by_contra ht
      have hh : π (f j) < π (f i) := lt_of_le_of_ne (le_of_not_gt ht)
        (fun he => h.ne (hf.injective (π.injective he.symm)))
      have hc1 := (hrank (marked i)).2
      have hc2 := (hrank (marked j)).2
      have hbad := rank_lt (down π) (hf h) hh
      change rank (down π) (p (marked i)) < rank (down π) (p (marked j)) at hbad
      rw [hc1,hc2] at hbad
      exact (lt_irrefl _) hbad
    exact fun i => congrArg (fun g : Fin (n+1) ↪o Fin Nₙ => g i) (huni (OrderEmbedding.ofStrictMono f hf) hv)
  have delay (a : Cell n c) (ha : c < a.col) (j : Fin (n+1)) (hj : j.val = a.row.val+1) :
      e j < p a := by
    have har : a.row.val < n := by
      have := a.row.isLt
      by_contra hn
      exact ha.ne (a.last_col (by omega)).symm
    have ej : j = ⟨a.row.val+1,by omega⟩ := Fin.ext hj
    have hv : π (p a) < π (e j) := by
      rw [← hmark j]
      exact hdiag a (marked j) (show a.row.val < j.val by omega) ha
    by_contra hn
    have hne : p a ≠ e j := fun he => hv.ne (congrArg π he)
    have hbefore : p a < e j := lt_of_le_of_ne (le_of_not_gt hn) hne
    obtain ⟨f,hf,hfa⟩ := prefix_splice har hu ((hrank a).1 ▸ ending_rank π (p a))
      (ej ▸ hbefore) (ej ▸ hv)
    have hff := huni f hf
    rw [hff, ← hmark] at hfa
    have he := p.injective hfa
    exact ha.ne (congrArg Cell.col he)
  refine ⟨c,fun r => ?_⟩
  let U := offSlots e ∩ Finset.Iio (e r)
  have hU : U.card = (e r).val-r.val := card_unmarked_before e r
  let l (k : ℕ) (hkn : k ≤ n) (a : Fin k × Fin (leftWidth c)) : Fin Nₙ :=
    p (leftCell c (Fin.castLE hkn a.1) a.2)
  let rr (k : ℕ) (hkn : k ≤ n) (a : Fin k × Fin (rightWidth c)) : Fin Nₙ :=
    p (rightCell c (Fin.castLE hkn a.1) a.2)
  have hli (k : ℕ) (hkn : k ≤ n) : Function.Injective (l k hkn) := by
    intro a b he
    have hh := p.injective he
    apply Prod.ext
    · exact Fin.ext (congrArg (fun a : Cell n c => a.row.val) hh)
    · exact Fin.ext (congrArg (fun a : Cell n c => a.col.val) hh)
  have hnot (a : Cell n c) (h : a.col ≠ c) : p a ∈ offSlots e := by
    apply Finset.mem_compl.mpr
    intro he
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp he
    rw [← hmark] at hi
    exact h (congrArg Cell.col (p.injective hi.symm))
  constructor
  · let k := min (r.val+1) n
    let B : Finset (Fin Nₙ) := Finset.univ.image (l k (min_le_right _ _))
    have hsub : B ⊆ U := by
      intro x hx
      obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hx
      let a := leftCell c (Fin.castLE (min_le_right _ _) q.1) q.2
      have hcol : a.col < c := q.2.isLt
      have hrow : a.row ≤ r := by
        change q.1.val ≤ r.val
        exact Nat.lt_succ_iff.mp (q.1.isLt.trans_le (min_le_left _ _))
      refine Finset.mem_inter.mpr ⟨hnot a hcol.ne, Finset.mem_Iio.mpr ?_⟩
      rw [← hmark]
      exact hpos a (marked r) hrow hcol.le (fun he => hcol.ne (congrArg Cell.col he))
    have hc := Finset.card_le_card hsub
    rw [hU] at hc
    simpa [B, Finset.card_image_of_injective _ (hli _ _), Lower,k] using hc
  · have hnr : r.val-1 ≤ n := by have := r.isLt; omega
    let B : Finset (Fin Nₙ) := Finset.univ.image (l n le_rfl)
    let C : Finset (Fin Nₙ) := Finset.univ.image (rr (r.val-1) hnr)
    have hsub : U ⊆ B ∪ C := by
      intro x hx
      have hx1 := Finset.mem_compl.mp (Finset.mem_inter.mp hx).1
      have hx2 := Finset.mem_Iio.mp (Finset.mem_inter.mp hx).2
      let a := p.symm x
      have ha : p a = x := p.apply_symm_apply x
      have hcol : a.col ≠ c := by
        intro he
        have hcell : a = marked a.row := Cell.ext_coords rfl he
        exact hx1 (Finset.mem_image.mpr ⟨a.row,Finset.mem_univ _, by rw [← hmark,← hcell,ha]⟩)
      have hrn : a.row.val < n := by
        have := a.row.isLt
        by_contra hn
        exact hcol (a.last_col (by omega))
      rcases lt_or_gt_of_ne hcol with hlt | hgt
      · apply Finset.mem_union.mpr
        apply Or.inl
        refine Finset.mem_image.mpr ⟨(⟨a.row.val,hrn⟩,⟨a.col.val,hlt⟩),Finset.mem_univ _,?_⟩
        rw [← ha]
        apply congrArg p
        exact Cell.ext_coords (Fin.ext rfl) (Fin.ext rfl)
      · let j : Fin (n+1) := ⟨a.row.val+1, by omega⟩
        have hj := delay a hgt j rfl
        rw [ha] at hj
        have hlt : j < r := e.lt_iff_lt.mp (hj.trans hx2)
        have hk : a.row.val < r.val-1 := by
          change a.row.val+1 < r.val at hlt
          omega
        have hb : a.col.val-c.val-1 < rightWidth c := by
          unfold rightWidth
          have := a.col.isLt
          have hg : c.val < a.col.val := hgt
          omega
        apply Finset.mem_union.mpr
        apply Or.inr
        refine Finset.mem_image.mpr ⟨(⟨a.row.val,hk⟩,⟨a.col.val-c.val-1,hb⟩),Finset.mem_univ _,?_⟩
        rw [← ha]
        apply congrArg p
        apply Cell.ext_coords
        · exact Fin.ext rfl
        · apply Fin.ext
          change c.val+1+(a.col.val-c.val-1) = a.col.val
          have hg : c.val < a.col.val := hgt
          omega
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le B C)
    rw [hU] at hc
    have hb : B.card ≤ n*leftWidth c := by
      simpa [B] using Finset.card_image_le (s := (Finset.univ : Finset (Fin n × Fin (leftWidth c))))
        (f := l n le_rfl)
    have hd : C.card ≤ (r.val-1)*rightWidth c := by
      simpa [C] using Finset.card_image_le (s := (Finset.univ : Finset (Fin (r.val-1) × Fin (rightWidth c))))
        (f := rr (r.val-1) hnr)
    exact hc.trans (Nat.add_le_add hb hd)

theorem position_characterization (e : Fin (n+1) ↪o Fin Nₙ) :
    UniqueAt e ↔ ∃ c : Fin n, Bounds c e :=
  ⟨bounds_of_unique, fun ⟨c,h⟩ => realize_bounds (c := c) e h⟩

#print axioms position_characterization
end BoundsNecessity

section Orientation
local notation "Nₙ" => n*n+1

def UniqueMonotoneAt (e : Fin (n+1) ↪o Fin Nₙ) : Prop :=
  ∃ π : Equiv.Perm (Fin Nₙ),
    (StrictMono (π ∘ e) ∨ StrictAnti (π ∘ e)) ∧
    ∀ f : Fin (n+1) ↪o Fin Nₙ, StrictMono (π ∘ f) ∨ StrictAnti (π ∘ f) → f = e

theorem unique_monotone_iff_oriented (hn : 0 < n) (e : Fin (n+1) ↪o Fin Nₙ) :
    UniqueMonotoneAt e ↔ UniqueAt e := by
  constructor
  · rintro ⟨π,hπ,hu⟩
    have contra {f : Fin (n+1) → Fin Nₙ} (h1 : StrictMono f) (h2 : StrictAnti f) : False := by
      let i : Fin (n+1) := ⟨0,by omega⟩
      let j : Fin (n+1) := ⟨1,by omega⟩
      have hh : i < j := by change 0 < 1; decide
      exact (not_lt_of_gt (h1 hh)) (h2 hh)
    rcases hπ with hinc | hdec
    · refine ⟨π,hinc,fun f hf => hu f (Or.inl hf),?_⟩
      rintro ⟨f,hf⟩
      rw [hu f (Or.inr hf)] at hf
      exact contra hinc hf
    · let q := π.trans Fin.revPerm
      refine ⟨q,Fin.rev_strictAnti.comp hdec,?_ ,?_⟩
      · intro f hf
        apply hu f
        right
        intro a b hab
        have h := Fin.rev_strictAnti (hf hab)
        change (π (f b)).rev.rev < (π (f a)).rev.rev at h
        simpa using h
      · rintro ⟨f,hf⟩
        have hi : StrictMono (π ∘ f) := by
          intro a b hab
          have h := Fin.rev_strictAnti (hf hab)
          change (π (f a)).rev.rev < (π (f b)).rev.rev at h
          simpa using h
        rw [hu f (Or.inl hi)] at hi
        exact contra hi hdec
  · rintro ⟨π,hinc,hu,hd⟩
    exact ⟨π,Or.inl hinc,fun f hf => hf.elim (hu f) (fun ha => (hd ⟨f,ha⟩).elim)⟩

theorem monotone_position_characterization (hn : 0 < n)
    (e : Fin (n+1) ↪o Fin Nₙ) : UniqueMonotoneAt e ↔ ∃ c : Fin n, Bounds c e :=
  (unique_monotone_iff_oriented hn e).trans (position_characterization e)

#print axioms monotone_position_characterization
end Orientation

end KiwiLean.Wave45_3
