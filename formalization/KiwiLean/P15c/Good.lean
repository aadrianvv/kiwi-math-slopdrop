import KiwiLean.P15c.Fourier

/-!
Counting admissible endpoints in §4. We remove the same bad offsets in
every coordinate. After choosing s−2 free offsets, vary the last two in
opposite directions. Each forbidden offset costs at most two choices.
-/

namespace KiwiLean.P15c
open Finset

namespace Good
variable {d R L m h : ℕ} {B : Finset ℕ}

/-- Choose increments x so that both c+x and q−x avoid the forbidden set,
whenever x ≤ q. Reflection and translation each exclude at most R increments. -/
private lemma choices (hB : B.card ≤ R) (c q : ℕ) :
    ∃ f : Fin R → ℕ, Function.Injective f ∧
      ∀ i, f i < 3*R ∧ c + f i ∉ B ∧ (f i ≤ q → q - f i ∉ B) := by
  let U := B.image (· - c) ∪ B.image (q - ·)
  let T := range (3 * R) \ U
  have hu : U.card ≤ R + R :=
    (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans hB) (card_image_le.trans hB))
  have ht : R ≤ T.card := by
    refine le_trans ?_ (le_card_sdiff _ _)
    rw [card_range]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin R) (β := T) (by simpa using ht)
  refine ⟨fun i => (e i).val, fun _ _ he => e.injective (Subtype.ext he), ?_⟩
  intro i
  obtain ⟨hi, hno⟩ := mem_sdiff.mp (e i).property
  refine ⟨mem_range.mp hi, fun hx => hno (mem_union_left _ ?_),
    fun hq hx => hno (mem_union_right _ ?_)⟩
  · exact mem_image.mpr ⟨_, hx, by simp⟩
  · exact mem_image.mpr ⟨_, hx, Nat.sub_sub_self hq⟩

private lemma count
    {start : Fin (d+2) → ℕ} {J : Fin (d+2) → Finset ℕ}
    (hB : B.card ≤ R) (hlen : (d+2) * (3*R) + h ≤ L / 2)
    (hh : 0 < h) (hc : (∑ j, (start j + L / 2)) = m+1)
    (hJ : ∀ j, ∀ b : ℕ, h ≤ b → b < L → b ∉ B → start j + b ∈ J j) :
    R ^ (d+1) ≤ #{a ∈ Fintype.piFinset J | (∑ j, a j) = m+1} := by
  choose f hf hgood using choices hB (L/2)
  let X := (Fin d → Fin R) × Fin R
  let tot (x : Fin d → Fin R) := ∑ i, f 0 (x i)
  let q (x : Fin d → Fin R) := L/2 - tot x
  let u (x : X) := f (q x.1) x.2
  let offset (x : X) : Fin (d+2) → ℕ :=
    Fin.lastCases (q x.1 - u x) (Fin.lastCases (L/2 + u x) fun i => L/2 + f 0 (x.1 i))
  let a (x : X) (j : Fin (d+2)) := start j + offset x j
  have hl : d * (3*R) + 2 * (3*R) + h ≤ L / 2 := by rwa [Nat.add_mul] at hlen
  have htot (x : Fin d → Fin R) : tot x ≤ d * (3*R) := by
    simpa [tot, smul_eq_mul] using sum_le_card_nsmul univ (fun i => f 0 (x i)) (3*R)
      (fun i _ => (hgood 0 (x i)).1.le)
  have hu (x : X) : u x < 3*R := (hgood (q x.1) x.2).1
  have hq (x : X) : h + u x ≤ q x.1 := by
    unfold q
    have := htot x.1
    have := hu x
    omega
  have hmem (x : X) (j : Fin (d+2)) : a x j ∈ J j := by
    refine hJ j (offset x j) ?_ ?_ ?_
    · refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [offset, Fin.lastCases_last]
        have := hq x
        omega
      refine Fin.lastCases ?_ (fun i => ?_) i <;>
        simp only [offset, Fin.lastCases_castSucc, Fin.lastCases_last] <;> omega
    · refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [offset, Fin.lastCases_last, q]
        omega
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [offset, Fin.lastCases_castSucc, Fin.lastCases_last]
        have := hu x
        omega
      simp only [offset, Fin.lastCases_castSucc]
      have := (hgood 0 (x.1 i)).1
      omega
    · refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [offset, Fin.lastCases_last]
        exact (hgood (q x.1) x.2).2.2 (show u x ≤ q x.1 by have := hq x; omega)
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [offset, Fin.lastCases_castSucc, Fin.lastCases_last]
        exact (hgood (q x.1) x.2).2.1
      simp only [offset, Fin.lastCases_castSucc]
      exact (hgood 0 (x.1 i)).2.1
  have hsum (x : X) : ∑ j, a x j = m+1 := by
    rw [← hc]
    simp only [a, sum_add_distrib]
    apply congrArg (_ + ·)
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [offset, Fin.lastCases_castSucc, Fin.lastCases_last, sum_add_distrib,
      sum_const, card_univ, Fintype.card_fin, smul_eq_mul, Nat.add_mul]
    have := hq x
    have := htot x.1
    unfold q at *
    unfold tot at *
    omega
  have hinj : Function.Injective a := by
    rintro ⟨x, i⟩ ⟨y, k⟩ he
    have hxy : x = y := by
      funext j
      have h := congrFun he j.castSucc.castSucc
      simp only [a, offset, Fin.lastCases_castSucc, Nat.add_left_cancel_iff] at h
      exact hf 0 h
    subst y
    have h := congrFun he (Fin.last d).castSucc
    simp only [a, offset, Fin.lastCases_castSucc, Fin.lastCases_last, u,
      Nat.add_left_cancel_iff] at h
    exact congrArg (Prod.mk x) (hf (q x) h)
  have hcard : (univ : Finset X).card = R ^ (d+1) := by
    simp [X, pow_succ]
  rw [← hcard]
  exact card_le_card_of_injOn a
    (fun x _ => mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (hmem x), hsum x⟩)
    hinj.injOn

end Good

/-- Endpoint sets for §4. The estimates allow any K ≥ 16s(s+1)h and
any block length L ≥ 16sh. The positions in each block start at `start j`. -/
theorem exists_good {s m K L h : ℕ} {start : Fin s → ℕ} {M : Finset (Fin s × Fin L)}
    (hs : 3 ≤ s) (hh : 0 < h) (hk : 16 * s * (s+1) * h ≤ K) (hl : 16 * s * h ≤ L)
    (hc : (∑ j, (start j + L / 2)) = m+1) (hm : K * M.card ≤ (s+1) * L) :
    let G := fun j => (Ico (start j) (start j+L)).filter
      (fun r => ∀ p ∈ M, (p.1, start p.1 + p.2.val) ≠ (j,r))
    ∃ J : Fin s → Finset ℕ,
      (∀ j, ∀ a ∈ J j, Icc (a + 1 - h) a ⊆ G j) ∧
      (∀ j, ∀ a ∈ J j, ∀ b ∈ J j, b < a + h → ∀ x, a ≤ x → x ≤ b → x ∈ J j) ∧
      (∀ j, ∀ a ∈ J j, h ≤ a) ∧
      L ^ (s-1) ≤ (32*s) ^ (s-1) * #{a ∈ Fintype.piFinset J | (∑ j, a j) = m+1} := by
  intro G
  let J := fun j => (Ico (start j+h) (start j+L)).filter
    (fun a => Icc (a + 1 - h) a ⊆ G j)
  refine ⟨J, fun _ _ ha => (mem_filter.mp ha).2, ?_, ?_, ?_⟩
  · intro j a ha b hb hab x hax hxb
    obtain ⟨ha', ha⟩ := mem_filter.mp ha
    obtain ⟨hb', hb⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨(mem_Ico.mp ha').1.trans hax,
      hxb.trans_lt (mem_Ico.mp hb').2⟩, unmarked_convex ha hb hab hax hxb⟩
  · intro j a ha
    exact (Nat.le_add_left _ _).trans (mem_Ico.mp (mem_filter.mp ha).1).1
  let R := L / (16*s)
  let B := (M ×ˢ range h).image (fun p => p.1.2.val + p.2)
  have hpos : 0 < 16 * s := by omega
  have hB : B.card ≤ R := by
    refine le_trans card_image_le ?_
    rw [card_product, card_range]
    refine (Nat.le_div_iff_mul_le hpos).mpr ?_
    apply (Nat.mul_le_mul_left_iff (show 0 < s+1 by omega)).mp
    calc
      _ = 16 * s * (s+1) * h * M.card := by ring
      _ ≤ K * M.card := Nat.mul_le_mul_right _ hk
      _ ≤ _ := hm
  have hJ (j : Fin s) (b : ℕ) (hb : h ≤ b) (hbL : b < L) (hbB : b ∉ B) :
      start j + b ∈ J j := by
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    intro r hr
    obtain ⟨hr₁, hr₂⟩ := mem_Icc.mp hr
    refine mem_filter.mpr ⟨mem_Ico.mpr (by omega), ?_⟩
    intro p hp he
    obtain ⟨hj, he⟩ := Prod.mk.inj he
    rw [hj] at he
    have hu : b - p.2.val < h := by omega
    exact hbB (mem_image.mpr ⟨(p,b - p.2.val), mem_product.mpr ⟨hp, mem_range.mpr hu⟩,
      Nat.add_sub_of_le (show p.2.val ≤ b by omega)⟩)
  have hr : h ≤ R := (Nat.le_div_iff_mul_le hpos).mpr (by rw [Nat.mul_comm]; exact hl)
  have hr' : 16*s*R ≤ L := Nat.mul_div_le _ _
  have hs' : R ≤ s*R := Nat.le_mul_of_pos_left _ (by omega)
  have hlen : s * (3*R) + h ≤ L / 2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    linarith only [hr, hr', hs', Nat.zero_le (s*R)]
  have hL : L ≤ 32 * s * R := by
    have hut : L < 16 * s * (R+1) := Nat.lt_mul_div_succ L hpos
    have := Nat.le_mul_of_pos_right (16*s) (hh.trans_le hr)
    linarith only [hut, this]
  refine (Nat.pow_le_pow_left hL (s-1)).trans ?_
  rw [mul_pow]
  apply Nat.mul_le_mul_left
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ s by omega)
  exact Good.count hB hlen hh hc hJ

end KiwiLean.P15c
