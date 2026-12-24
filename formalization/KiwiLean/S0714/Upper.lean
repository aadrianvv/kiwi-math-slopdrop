module

public import KiwiLean.S0714.Grid

@[expose] public section

namespace KiwiLean.S0714

open Elem

abbrev OrderTarget := Fin 3 ×ₗ (ℕ ×ₗ Fin 4)

def target (g : Fin 3) (k : ℕ) (t : Fin 4) : OrderTarget :=
  toLex (g, toLex (k, t))

theorem target_eq_iff {g g' : Fin 3} {k k' : ℕ} {t t' : Fin 4} :
    target g k t = target g' k' t' ↔ g = g' ∧ k = k' ∧ t = t' := by
  constructor
  · intro h
    have h₁ := congrArg ofLex h
    have h₂ := congrArg (fun q : ℕ ×ₗ Fin 4 => ofLex q) (congrArg Prod.snd h₁)
    exact ⟨congrArg Prod.fst h₁, congrArg Prod.fst h₂, congrArg Prod.snd h₂⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

theorem target_le_iff {g g' : Fin 3} {k k' : ℕ} {t t' : Fin 4} :
    target g k t ≤ target g' k' t' ↔
      g < g' ∨ g = g' ∧ (k < k' ∨ k = k' ∧ t ≤ t') := by
  simp only [target, Prod.Lex.toLex_le_toLex]

theorem target_lt_iff {g g' : Fin 3} {k k' : ℕ} {t t' : Fin 4} :
    target g k t < target g' k' t' ↔
      g < g' ∨ g = g' ∧ (k < k' ∨ k = k' ∧ t < t') := by
  simp only [target, Prod.Lex.toLex_lt_toLex]

def index {W : Type} : Elem W → W
  | base w => w
  | x w => w
  | y w => w
  | z w => w

def blockTag {W : Type} : Elem W → Fin 4
  | x _ => 0
  | y _ => 1
  | base _ => 2
  | z _ => 3

def blockFun {W : Type} (l : W → ℕ) (a : Elem W) : OrderTarget :=
  target 0 (l (index a)) (blockTag a)

def aGroup {W : Type} : Elem W → Fin 3
  | x _ => 0
  | y _ => 0
  | base _ => 1
  | z _ => 2

def aTag {W : Type} : Elem W → Fin 4
  | x _ => 0
  | y _ => 1
  | base _ => 0
  | z _ => 0

def aKey {W : Type} (K : ℕ) (l : W → ℕ) : Elem W → ℕ
  | x w => K - l w
  | y w => K - l w
  | base w => l w
  | z w => l w

def aFun {W : Type} (K : ℕ) (l : W → ℕ) (a : Elem W) : OrderTarget :=
  target (aGroup a) (aKey K l a) (aTag a)

def bGroup {W : Type} : Elem W → Fin 3
  | x _ => 0
  | base _ => 1
  | y _ => 2
  | z _ => 2

def bTag {W : Type} : Elem W → Fin 4
  | x _ => 0
  | base _ => 0
  | y _ => 0
  | z _ => 1

def bKey {W : Type} (K : ℕ) (l : W → ℕ) : Elem W → ℕ
  | x w => l w
  | base w => l w
  | y w => K - l w
  | z w => K - l w

def bFun {W : Type} (K : ℕ) (l : W → ℕ) (a : Elem W) : OrderTarget :=
  target (bGroup a) (bKey K l a) (bTag a)

theorem index_mono {W : Type} [PartialOrder W] {a b : Elem W} (hab : a ≤ b) :
    index a ≤ index b := by
  cases a <;> cases b <;> change Elem.le _ _ at hab <;> simp_all [Elem.le, index]

theorem blockFun_injective {W : Type} (l : W → ℕ) (hl : Function.Injective l) :
    Function.Injective (blockFun l) := by
  intro a b hab
  rcases target_eq_iff.mp hab with ⟨_, hk, ht⟩
  have hi := hl hk
  cases a <;> cases b <;> simp_all [index, blockTag]

theorem aFun_injective {W : Type} (K : ℕ) (l : W → ℕ) (hl : Function.Injective l)
    (hK : ∀ w, l w < K) : Function.Injective (aFun K l) := by
  intro a b hab
  rcases target_eq_iff.mp hab with ⟨hg, hk, ht⟩
  have ha := hK (index a)
  have hb := hK (index b)
  cases a <;> cases b <;>
    simp only [aGroup, aKey, aTag, index] at hg hk ht ha hb ⊢ <;>
    first | contradiction | (congr 1; apply hl; omega)

theorem bFun_injective {W : Type} (K : ℕ) (l : W → ℕ) (hl : Function.Injective l)
    (hK : ∀ w, l w < K) : Function.Injective (bFun K l) := by
  intro a b hab
  rcases target_eq_iff.mp hab with ⟨hg, hk, ht⟩
  have ha := hK (index a)
  have hb := hK (index b)
  cases a <;> cases b <;>
    simp only [bGroup, bKey, bTag, index] at hg hk ht ha hb ⊢ <;>
    first | contradiction | (congr 1; apply hl; omega)

theorem blockFun_mono {W : Type} [PartialOrder W] {l : W → ℕ} (hl : Monotone l)
    {a b : Elem W} (hab : a ≤ b) : blockFun l a ≤ blockFun l b := by
  have hi := hl (index_mono hab)
  rw [blockFun, blockFun, target_le_iff]
  cases a <;> cases b <;> change Elem.le _ _ at hab <;>
    simp_all [Elem.le, index, blockTag] <;> omega

theorem aFun_mono {W : Type} [PartialOrder W] {K : ℕ} {l : W → ℕ} (hl : Monotone l)
    {a b : Elem W} (hab : a ≤ b) : aFun K l a ≤ aFun K l b := by
  have hi := hl (index_mono hab)
  rw [aFun, aFun, target_le_iff]
  cases a <;> cases b <;> change Elem.le _ _ at hab <;>
    simp_all [Elem.le, aGroup, aKey, aTag, index] ; omega

theorem bFun_mono {W : Type} [PartialOrder W] {K : ℕ} {l : W → ℕ} (hl : Monotone l)
    {a b : Elem W} (hab : a ≤ b) : bFun K l a ≤ bFun K l b := by
  have hi := hl (index_mono hab)
  rw [bFun, bFun, target_le_iff]
  cases a <;> cases b <;> change Elem.le _ _ at hab <;>
    simp_all [Elem.le, bGroup, bKey, bTag, index] ; omega

def blockOrder {W : Type} (l : W → ℕ) (hl : Function.Injective l) :
    RankedOrder (Elem W) :=
  RankedOrder.ofInjective (blockFun l) (blockFun_injective l hl)

def aOrder {W : Type} (K : ℕ) (l : W → ℕ) (hl : Function.Injective l)
    (hK : ∀ w, l w < K) : RankedOrder (Elem W) :=
  RankedOrder.ofInjective (aFun K l) (aFun_injective K l hl hK)

def bOrder {W : Type} (K : ℕ) (l : W → ℕ) (hl : Function.Injective l)
    (hK : ∀ w, l w < K) : RankedOrder (Elem W) :=
  RankedOrder.ofInjective (bFun K l) (bFun_injective K l hl hK)

theorem a_x_base {W : Type} (K : ℕ) (l : W → ℕ) (v w : W) :
    aFun K l (x w) < aFun K l (base v) := by
  norm_num [aFun, target_lt_iff, aGroup, aKey, aTag]

theorem a_y_base {W : Type} (K : ℕ) (l : W → ℕ) (v w : W) :
    aFun K l (y w) < aFun K l (base v) := by
  norm_num [aFun, target_lt_iff, aGroup, aKey, aTag]

theorem a_base_z {W : Type} (K : ℕ) (l : W → ℕ) (v w : W) :
    aFun K l (base v) < aFun K l (z w) := by
  norm_num [aFun, target_lt_iff, aGroup, aKey, aTag]

theorem a_x_z {W : Type} (K : ℕ) (l : W → ℕ) (v w : W) :
    aFun K l (x v) < aFun K l (z w) := by
  norm_num [aFun, target_lt_iff, aGroup, aKey, aTag]

theorem a_y_z {W : Type} (K : ℕ) (l : W → ℕ) (v w : W) :
    aFun K l (y v) < aFun K l (z w) := by
  norm_num [aFun, target_lt_iff, aGroup, aKey, aTag]

theorem b_base_y {W : Type} (K : ℕ) (l : W → ℕ) (v w : W) :
    bFun K l (base v) < bFun K l (y w) := by
  norm_num [bFun, target_lt_iff, bGroup, bKey, bTag]

theorem b_x_y {W : Type} (K : ℕ) (l : W → ℕ) (v w : W) :
    bFun K l (x v) < bFun K l (y w) := by
  norm_num [bFun, target_lt_iff, bGroup, bKey, bTag]

theorem a_reverse_x_x {W : Type} [PartialOrder W] {K : ℕ} {l : W → ℕ}
    (hl : StrictMono l) (hK : ∀ w, l w < K) {a b : W} (hab : a < b) :
    aFun K l (x b) < aFun K l (x a) := by
  have h := hl hab
  have hb := hK b
  norm_num [aFun, target_lt_iff, aGroup, aKey, aTag]
  omega

theorem a_reverse_y_x {W : Type} [PartialOrder W] {K : ℕ} {l : W → ℕ}
    (hl : StrictMono l) (hK : ∀ w, l w < K) {a b : W} (hab : a < b) :
    aFun K l (y b) < aFun K l (x a) := by
  have h := hl hab
  have hb := hK b
  norm_num [aFun, target_lt_iff, aGroup, aKey, aTag]
  omega

theorem a_reverse_x_y {W : Type} [PartialOrder W] {K : ℕ} {l : W → ℕ}
    (hl : StrictMono l) (hK : ∀ w, l w < K) {a b : W} (hab : a < b) :
    aFun K l (x b) < aFun K l (y a) := by
  have h := hl hab
  have hb := hK b
  norm_num [aFun, target_lt_iff, aGroup, aKey, aTag]
  omega

theorem a_reverse_y_y {W : Type} [PartialOrder W] {K : ℕ} {l : W → ℕ}
    (hl : StrictMono l) (hK : ∀ w, l w < K) {a b : W} (hab : a < b) :
    aFun K l (y b) < aFun K l (y a) := by
  have h := hl hab
  have hb := hK b
  norm_num [aFun, target_lt_iff, aGroup, aKey, aTag]
  omega

theorem b_reverse_z_z {W : Type} [PartialOrder W] {K : ℕ} {l : W → ℕ}
    (hl : StrictMono l) (hK : ∀ w, l w < K) {a b : W} (hab : a < b) :
    bFun K l (z b) < bFun K l (z a) := by
  have h := hl hab
  have hb := hK b
  norm_num [bFun, target_lt_iff, bGroup, bKey, bTag]
  omega

theorem b_reverse_z_y {W : Type} [PartialOrder W] {K : ℕ} {l : W → ℕ}
    (hl : StrictMono l) (hK : ∀ w, l w < K) {a b : W} (hab : a < b) :
    bFun K l (z b) < bFun K l (y a) := by
  have h := hl hab
  have hb := hK b
  norm_num [bFun, target_lt_iff, bGroup, bKey, bTag]
  omega

noncomputable def upperOrder (d N : ℕ) (hd : 0 < d) :
    Fin (d + 2) → RankedOrder (Elem (Grid d N)) :=
  let l := gridRank d N ⟨0, hd⟩
  let K := Fintype.card (Grid d N)
  Fin.addCases
    (fun i => blockOrder (gridRank d N i) (gridRank_injective d N i))
    (fun j : Fin 2 => if j = 0 then
      aOrder K l (gridRank_injective d N ⟨0, hd⟩) (gridRank_lt d N ⟨0, hd⟩)
    else
      bOrder K l (gridRank_injective d N ⟨0, hd⟩) (gridRank_lt d N ⟨0, hd⟩))

@[simp] theorem upperOrder_left (d N : ℕ) (hd : 0 < d) (i : Fin d) :
    upperOrder d N hd (Fin.castAdd 2 i) =
      blockOrder (gridRank d N i) (gridRank_injective d N i) := by
  simp [upperOrder]

@[simp] theorem upperOrder_a (d N : ℕ) (hd : 0 < d) :
    upperOrder d N hd (Fin.natAdd d 0) =
      aOrder (Fintype.card (Grid d N)) (gridRank d N ⟨0, hd⟩)
        (gridRank_injective d N ⟨0, hd⟩) (gridRank_lt d N ⟨0, hd⟩) := by
  simp [upperOrder]

@[simp] theorem upperOrder_b (d N : ℕ) (hd : 0 < d) :
    upperOrder d N hd (Fin.natAdd d 1) =
      bOrder (Fintype.card (Grid d N)) (gridRank d N ⟨0, hd⟩)
        (gridRank_injective d N ⟨0, hd⟩) (gridRank_lt d N ⟨0, hd⟩) := by
  norm_num [upperOrder]

theorem upperRealizer (d N : ℕ) (hd : 0 < d) :
    IsRealizer (· ≤ ·) (upperOrder d N hd) := by
  let l := gridRank d N ⟨0, hd⟩
  let K := Fintype.card (Grid d N)
  have hl : StrictMono l := fun _ _ h => gridRank_strictMono h
  have hK : ∀ w, l w < K := gridRank_lt d N ⟨0, hd⟩
  refine ⟨?_, ?_⟩
  · intro i a b hab
    refine Fin.addCases ?_ ?_ i
    · intro j
      rw [upperOrder_left]
      exact blockFun_mono (l := gridRank d N j) (fun _ _ h => gridRank_mono h) hab
    · intro j
      fin_cases j
      · change (upperOrder d N hd (Fin.natAdd d 0)).le a b
        rw [upperOrder_a]
        exact aFun_mono (K := K) (l := l) (fun _ _ h => gridRank_mono h) hab
      · change (upperOrder d N hd (Fin.natAdd d 1)).le a b
        rw [upperOrder_b]
        exact bFun_mono (K := K) (l := l) (fun _ _ h => gridRank_mono h) hab
  · intro a b hall
    have hblock (j : Fin d) :
        blockFun (gridRank d N j) a ≤ blockFun (gridRank d N j) b := by
      have h := hall (Fin.castAdd 2 j)
      rw [upperOrder_left] at h
      exact h
    have hA : aFun K l a ≤ aFun K l b := by
      have h := hall (Fin.natAdd d 0)
      rw [upperOrder_a] at h
      exact h
    have hB : bFun K l a ≤ bFun K l b := by
      have h := hall (Fin.natAdd d 1)
      rw [upperOrder_b] at h
      exact h
    have hindex : index a ≤ index b := by
      apply (gridRealizer d N).2
      intro j
      change gridRank d N j (index a) ≤ gridRank d N j (index b)
      by_contra! h
      have hlt : blockFun (gridRank d N j) b < blockFun (gridRank d N j) a := by
        rw [blockFun, blockFun, target_lt_iff]
        exact Or.inr ⟨rfl, Or.inl h⟩
      exact (not_le_of_gt hlt) (hblock j)
    change Elem.le a b
    cases a <;> cases b <;> simp only [index, Elem.le] at hindex ⊢
    case base.base v w => exact hindex
    case base.x v w => exact (not_le_of_gt (a_x_base K l v w)) hA
    case base.y v w => exact (not_le_of_gt (a_y_base K l v w)) hA
    case base.z v w => exact hindex
    case x.base v w => exact hindex
    case x.x v w =>
      by_cases hi : v = w
      · exact hi
      · exfalso
        have hlt : v < w := lt_of_le_of_ne hindex hi
        exact (not_le_of_gt (a_reverse_x_x hl hK hlt)) hA
    case x.y v w =>
      by_cases hi : v = w
      · exact hi
      · exfalso
        have hlt : v < w := lt_of_le_of_ne hindex hi
        exact (not_le_of_gt (a_reverse_y_x hl hK hlt)) hA
    case x.z v w => exact hindex
    case y.base v w => exact (not_le_of_gt (b_base_y K l w v)) hB
    case y.x v w => exact (not_le_of_gt (b_x_y K l w v)) hB
    case y.y v w =>
      by_cases hi : v = w
      · exact hi
      · exfalso
        have hlt : v < w := lt_of_le_of_ne hindex hi
        exact (not_le_of_gt (a_reverse_y_y hl hK hlt)) hA
    case y.z v w =>
      by_cases hi : v = w
      · exact hi
      · exfalso
        have hlt : v < w := lt_of_le_of_ne hindex hi
        exact (not_le_of_gt (b_reverse_z_y hl hK hlt)) hB
    case z.base v w => exact (not_le_of_gt (a_base_z K l w v)) hA
    case z.x v w => exact (not_le_of_gt (a_x_z K l w v)) hA
    case z.y v w => exact (not_le_of_gt (a_y_z K l w v)) hA
    case z.z v w =>
      by_cases hi : v = w
      · exact hi
      · exfalso
        have hlt : v < w := lt_of_le_of_ne hindex hi
        exact (not_le_of_gt (b_reverse_z_z hl hK hlt)) hB

theorem hasRealizer_upper (d N : ℕ) (hd : 0 < d) :
    HasRealizer (fun a b : Elem (Grid d N) => a ≤ b) (d + 2) :=
  ⟨upperOrder d N hd, upperRealizer d N hd⟩

end KiwiLean.S0714
