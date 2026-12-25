module

public import KiwiLean.Wave32_3Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.Sort
public import Mathlib.Data.List.Sublists

/-! Exact finite witnesses for the upper bound. Encode each intersection
profile as a base-four integer, sort the codes, and check adjacent strict
inequalities. All concrete decisions reduce in the kernel. -/
@[expose] public section

namespace KiwiLean.Wave32_3
open Finset

/-- Resolving family that also separates all subsets of size less than three,
including pairs of different sizes. -/
def Robust {α : Type*} [DecidableEq α] (L : Finset (Finset α)) : Prop :=
  Resolves L ∧ ∀ A B : Finset α, A.card ≤ 2 → B.card ≤ 2 →
    (∀ l ∈ L, (A ∩ l).card = (B ∩ l).card) → A = B

def pointCode {n : ℕ} : List (Finset (Fin n)) → Fin n → ℕ
  | [], _ => 0
  | r :: L, x => (if x ∈ r then 1 else 0) + 4*pointCode L x

def words {n : ℕ} (sizes : List ℕ) : List (List (Fin n)) :=
  sizes.flatMap fun i => (List.finRange n).sublistsLen i

def wordsCode {n : ℕ} (L : List (Finset (Fin n))) (sizes : List ℕ) : List ℕ :=
  (words (n := n) sizes).map fun w => (w.map (pointCode L)).sum

def pointCodes {n : ℕ} (L : List (Finset (Fin n))) : List ℕ :=
  (List.finRange n).map (pointCode L)

theorem sublistsLen_map_eq {α β : Type*} (f : α → β) (n : ℕ) (l : List α) :
    (l.map f).sublistsLen n = (l.sublistsLen n).map (List.map f) := by
  induction l generalizing n with
  | nil => cases n <;> simp
  | cons a l ih =>
    cases n
    · simp
    · simp [List.sublistsLen_succ_cons,ih,List.map_map,Function.comp_def]

theorem wordsCode_eq {n : ℕ} (L : List (Finset (Fin n))) (sizes : List ℕ) :
    wordsCode L sizes = sizes.flatMap (fun i => ((pointCodes L).sublistsLen i).map List.sum) := by
  simp [wordsCode,words,pointCodes,List.map_flatMap,sublistsLen_map_eq,List.map_map,Function.comp_def]

-- These executable merges carry explicit fuel. An exhausted branch
-- preserves the elements, and the final adjacent check certifies strict order.
def mergeCodes : ℕ → List ℕ → List ℕ → List ℕ
  | 0, l, r => l ++ r
  | _+1, [], r => r
  | _+1, l, [] => l
  | d+1, x::l, y::r =>
    if Nat.ble x y then x :: mergeCodes d l (y::r)
    else y :: mergeCodes d (x::l) r

theorem mergeCodes_perm (d : ℕ) (l r : List ℕ) :
    (mergeCodes d l r).Perm (l ++ r) := by
  induction d generalizing l r with
  | zero => rfl
  | succ d ih =>
    cases l with
    | nil => simp [mergeCodes]
    | cons x l =>
      cases r with
      | nil => simp [mergeCodes]
      | cons y r =>
        simp only [mergeCodes]
        split
        · exact (ih l (y::r)).cons _
        · exact ((ih (x::l) r).cons _).trans List.perm_middle.symm

def sortCodes : ℕ → List ℕ → List ℕ
  | 0, l => l
  | _+1, [] => []
  | _+1, [x] => [x]
  | d+1, a::b::t =>
    let l := a::b::t
    let m := l.length / 2
    mergeCodes l.length (sortCodes d (l.take m)) (sortCodes d (l.drop m))

theorem sortCodes_perm (d : ℕ) (l : List ℕ) : (sortCodes d l).Perm l := by
  induction d generalizing l with
  | zero => rfl
  | succ d ih =>
    rcases l with _ | ⟨a,_|⟨b,t⟩⟩
    · rfl
    · rfl
    · apply (mergeCodes_perm _ _ _).trans
      have hp := (ih ((a::b::t).take ((a::b::t).length/2))).append
        (ih ((a::b::t).drop ((a::b::t).length/2)))
      rw [List.take_append_drop] at hp
      exact hp

def strictAscending : List ℕ → Bool
  | [] => true
  | [_] => true
  | x :: y :: xs => Nat.blt x y && strictAscending (y::xs)

theorem strictAscending_nodup (l : List ℕ) (h : strictAscending l = true) : l.Nodup := by
  have hc : l.IsChain (· < ·) := by
    induction l with
    | nil => simp
    | cons x xs ih =>
      cases xs with
      | nil => simp
      | cons y xs =>
        simp only [strictAscending,Bool.and_eq_true,Nat.blt_eq] at h
        exact List.isChain_cons_cons.mpr ⟨h.1,ih h.2⟩
  exact hc.sortedLT.nodup

def passes {n : ℕ} (L : List (Finset (Fin n))) (sizes : List ℕ) : Prop :=
  strictAscending (sortCodes 16 (wordsCode L sizes)) = true

theorem eq_sum_codes {n : ℕ} {L : List (Finset (Fin n))} {A B : Finset (Fin n)}
    (h : ∀ r ∈ L, (A ∩ r).card = (B ∩ r).card) :
    ∑ x ∈ A, pointCode L x = ∑ x ∈ B, pointCode L x := by
  induction L with
  | nil => simp [pointCode]
  | cons r L ih =>
    simp only [pointCode,sum_add_distrib,← mul_sum,
      ← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul,mul_one]
    rw [h r (by simp),ih (fun l hl => h l (List.mem_cons_of_mem _ hl))]

def word {n : ℕ} (A : Finset (Fin n)) : List (Fin n) :=
  (List.finRange n).filter fun x => decide (x ∈ A)

theorem word_nodup {n : ℕ} (A : Finset (Fin n)) : (word A).Nodup :=
  (List.nodup_finRange n).filter _

theorem word_toFinset {n : ℕ} (A : Finset (Fin n)) : (word A).toFinset = A := by
  ext x
  simp [word]

theorem word_mem {n : ℕ} {A : Finset (Fin n)} {sizes : List ℕ}
    (h : A.card ∈ sizes) : word A ∈ words sizes := by
  have he : (word A).length = A.card := by
    rw [← List.toFinset_card_of_nodup (word_nodup A),word_toFinset]
  apply List.mem_flatMap.mpr
  exact ⟨A.card,h,List.mem_sublistsLen.mpr ⟨List.filter_sublist ..,he⟩⟩

theorem resolves_of_passes {n : ℕ} (L : List (Finset (Fin n))) (sizes : List ℕ)
    (test : passes L sizes)
    {A B : Finset (Fin n)} (hA : A.card ∈ sizes) (hB : B.card ∈ sizes)
    (h : ∀ r ∈ L.toFinset, (A ∩ r).card = (B ∩ r).card) :
    A = B := by
  have hn : (wordsCode L sizes).Nodup :=
    (sortCodes_perm _ _).nodup_iff.mp (strictAscending_nodup _ test)
  have he := eq_sum_codes (L := L) (A := A) (B := B) (fun r hr => h r (List.mem_toFinset.mpr hr))
  rw [← word_toFinset A,← word_toFinset B,List.sum_toFinset _ (word_nodup A),
    List.sum_toFinset _ (word_nodup B)] at he
  have hw := List.inj_on_of_nodup_map hn (word_mem hA) (word_mem hB) he
  exact (word_toFinset A).symm.trans ((congrArg List.toFinset hw).trans (word_toFinset B))

def b6 : List (Finset (Fin 6)) :=
  [{0,1,2},{0,1,3},{0,1,4},{0,2,3}]
theorem b6_codes : pointCodes b6 =
    [85, 21, 65, 68, 16, 0] := by decide +kernel


-- Drera–Spiga's 13-point example, with labels shifted down by one.
def b13 : List (Finset (Fin 13)) :=
  [{1,10,12},{0,5,9},{0,4,7},{3,4,12},{6,9,11},{2,11,12},{1,8,11},{4,5,6}]
theorem b13_codes : pointCodes b13 =
    [20, 4097, 1024, 64, 16464, 16388, 16640,
     16, 4096, 260, 1, 5376, 1089] := by decide +kernel


def b26 : List (Finset (Fin 26)) :=
  [{0,12,24},{1,13,22},{2,14,25},{3,15,25},{4,18,25},{5,18,23},{6,21,22},{7,19,23},
   {8,19,22},{9,20,23},{10,20,24},{11,21,24},{12,16,18},{13,16,19},{14,17,20},{15,17,21}]
theorem b26_codes : pointCodes b26 =
    [1, 4, 16, 64, 256, 1024, 4096,
     16384, 65536, 262144, 1048576, 4194304, 16777217, 67108868,
     268435472, 1073741888, 83886080, 1342177280, 16778496, 67190784, 269746176,
     1077940224, 69636, 279552, 5242881, 336] := by decide +kernel


def b39 : List (Finset (Fin 39)) :=
  [{0,18,33},{1,19,37},{2,20,35},{3,21,37},{4,22,35},{5,23,38},{6,31,36},{7,31,34},
   {8,30,38},{9,30,33},{10,29,33},{11,29,34},{12,32,37},{13,28,36},{14,32,36},{15,27,35},
   {16,28,34},{17,27,38},{18,24,27},{19,24,28},{20,25,29},{21,25,30},{22,26,31},{23,26,32}]
theorem b39_codes : pointCodes b39 =
    [1, 4, 16, 64, 256, 1024, 4096,
     16384, 65536, 262144, 1048576, 4194304, 16777216, 67108864,
     268435456, 1073741824, 4294967296, 17179869184, 68719476737, 274877906948, 1099511627792,
     4398046511168, 17592186044672, 70368744178688, 343597383680, 5497558138880, 87960930222080, 86973087744,
     279239983104, 1099516870656, 4398046838784, 17592186064896, 70369029390336, 1310721, 4299177984,
     1073742096, 335548416, 16777284, 17179935744] := by decide +kernel



theorem sortCodes_step (d : ℕ) (l : List ℕ) (hl : 2 ≤ l.length) :
    sortCodes (d+1) l =
      mergeCodes l.length (sortCodes d (l.take (l.length/2)))
        (sortCodes d (l.drop (l.length/2))) := by
  rcases l with _ | ⟨a, _ | ⟨b,t⟩⟩
  · simp at hl
  · simp at hl
  · rfl

end KiwiLean.Wave32_3
