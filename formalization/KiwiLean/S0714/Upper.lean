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

end KiwiLean.S0714
