import KiwiLean.P6b.TwoPartSegments

/-! Count all placements over the legal shuffles simultaneously. Distinct
segments of the same isolate are disambiguated by the forced slot color.
The base placement is counted once, not once per isolate. -/
namespace KiwiLean.P6b.TwoPart
open KiwiLean.P6a Finset
open scoped Classical
noncomputable section

abbrev Move (q : ℕ) := Option (Σ _ : Fin q × Bool, ℕ)

variable {V : Type} [PartialOrder V] {m j q D H K : ℕ}
    (e : Core m j ⊕ Fin q ≃ V)

def lengthAt (z : Fin q × Bool) : ℕ := (segment e z.1 z.2).card

def moves (H : ℕ) : Finset (Move q) :=
  insertNone (univ.sigma fun z ↦ range (min H (lengthAt e z)))

def coordinates : Move q → Option (Fin q × ℕ)
  | none => none
  | some ⟨z,s⟩ => some (z.1,location e z.1 (s+1))

def compatible (S : Finset ℕ) : Move q → Prop
  | none => True
  | some ⟨z,s⟩ => forced z.2 (block e z.1 (s+1)) S

def available (K D : ℕ) (u : Move q) :=
  ((range (m+j)).powersetCard j).filter (fun S ↦
    compatible e S u ∧ S ∉ failures (m+j) j K D)

theorem move_legal (hc : SparseChains e D) (hi : StrictMono (returned e)) (hs : Separated e)
    (hH : H < m+j) {u : Move q} (hu : u ∈ moves e H)
    {S : Finset ℕ} (hm : S ∈ (range (m+j)).powersetCard j)
    (ht : CoreOrder e (ranks m j S)) (hf : compatible e S u) :
    Interior (m+j) (coordinates e u) ∧
    CutOrder e (ranks m j S) (codeCut (defaultCut e) (coordinates e u)) := by
  have hd := default_order e hi hs ht
  rcases u with _|⟨⟨i,b⟩,s⟩
  · exact ⟨trivial,hd⟩
  · have hlt : s < min H (segment e i b).card :=
      mem_range.mp (mem_sigma.mp (some_mem_insertNone.mp hu)).2
    have hr : s+1 < m+j := lt_of_le_of_lt (lt_min_iff.mp hlt).1 hH
    have hw : s+1 ≤ (segment e i b).card := (lt_min_iff.mp hlt).2
    refine ⟨?_,shift_order e hi hd (segment_valid e hc hs hm ht hr.le hw hf)⟩
    change 0 < location e i (s+1) ∧ location e i (s+1) < m+j
    unfold location
    split <;> omega

theorem coordinates_unique (hH : H < m+j) {u v : Move q}
    (hu : u ∈ moves e H) (hv : v ∈ moves e H) {S : Finset ℕ}
    (hf : compatible e S u) (hg : compatible e S v)
    (he : coordinates e u = coordinates e v) : u = v := by
  rcases u with _|⟨⟨i,b⟩,s⟩ <;> rcases v with _|⟨⟨k,c⟩,t⟩
  · rfl
  · cases he
  · cases he
  · have hh : (i,location e i (s+1)) = (k,location e k (t+1)) := Option.some.inj he
    have hik : i = k := congrArg Prod.fst hh
    subst k
    have h₁ : s < min H (segment e i b).card :=
      mem_range.mp (mem_sigma.mp (some_mem_insertNone.mp hu)).2
    have h₂ : t < min H (segment e i c).card :=
      mem_range.mp (mem_sigma.mp (some_mem_insertNone.mp hv)).2
    have hs : s+1 < m+j := lt_of_le_of_lt (lt_min_iff.mp h₁).1 hH
    have ht : t+1 < m+j := lt_of_le_of_lt (lt_min_iff.mp h₂).1 hH
    have hst : s = t := by
      have hh' : location e i (s+1) = location e i (t+1) := congrArg Prod.snd hh
      unfold location at hh'
      split at hh' <;> omega
    subst t
    have hB : (block e i (s+1)).Nonempty :=
      card_pos.mp ((Nat.succ_pos s).trans_eq (block_bounds e i hs.le).2.symm)
    have hbc : b = c := forced_unique (S := S) hB hf hg
    subst c
    rfl

theorem placement_count [Fintype V] [DecidableEq V] (hc : SparseChains e D)
    (hi : StrictMono (returned e)) (hs : Separated e) (hH : H < m+j) (hK : K ≤ m+j) :
    (∑ u ∈ moves e H, (available e K D u).card) ≤ extensions V := by
  let A := (moves e H).sigma (available e K D)
  let t := fun z : (Σ _ : Move q, Finset ℕ) ↦ ranks m j z.2
  let p := fun z : (Σ _ : Move q, Finset ℕ) ↦ codeCut (defaultCut e) (coordinates e z.1)
  have hmask {z} (hz : z ∈ A) : z.2 ∈ (range (m+j)).powersetCard j :=
    (mem_filter.mp (mem_sigma.mp hz).2).1
  have hforce {z} (hz : z ∈ A) : compatible e z.2 z.1 :=
    (mem_filter.mp (mem_sigma.mp hz).2).2.1
  have hcore (z) (hz : z ∈ A) : CoreOrder e (t z) :=
    ranks_order e hc (hmask hz) hK (mem_filter.mp (mem_sigma.mp hz).2).2.2
  have hcut (z) (hz : z ∈ A) :=
    move_legal e hc hi hs hH (mem_sigma.mp hz).1 (hmask hz) (hcore z hz) (hforce hz)
  have hcard : A.card = ∑ u ∈ moves e H, (available e K D u).card := card_sigma _ _
  rw [← hcard]
  refine count_codes e hi A t p hcore (fun z hz ↦ (hcut z hz).2) ?_
  rintro ⟨u,S⟩ hz ⟨v,T⟩ hw h₁ h₂
  have he : S = T := ranks_unique (hmask hz) (hmask hw) h₁
  subst T
  have hd := default_order e hi hs (hcore _ hz)
  have hn : Fintype.card (Core m j) = m+j := by simp [Core]
  have hdef (i : Fin q) : defaultCut e i = 0 ∨ defaultCut e i = m+j := by
    rw [← hn]
    exact default_extreme e i
  have heq : coordinates e u = coordinates e v :=
    codeCut_unique hd.mono hdef (hcut _ hz).1 (hcut _ hw).1 h₂
  have huv : u = v := coordinates_unique e hH (mem_sigma.mp hz).1
    (mem_sigma.mp hw).1 (hforce hz) (hforce hw) heq
  subst v
  rfl

#print axioms placement_count
end
end KiwiLean.P6b.TwoPart
