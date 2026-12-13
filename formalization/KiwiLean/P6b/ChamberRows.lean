import KiwiLean.P6b.ChamberWord
import KiwiLean.P6b.ChamberPositions

/-! The gap encoding specialized to antitone rows in one index chamber.
Rank zero is the leader; rank t supplies the endpoint z_i. -/
namespace KiwiLean.P6b.Chamber
open Finset
noncomputable section

variable {I : Type} {m : I → ℕ} {t K : ℕ}

abbrev Rows (m : I → ℕ) := ∀ i, Fin (m i) → ℕ

def depths (m : I → ℕ) (t : ℕ) (i : I) := m i - t

def z (ht : ∀ i, t < m i) (x : Rows m) (i : I) := x i ⟨t,ht i⟩

def first (ht : ∀ i, t < m i) (i : I) : Fin (m i) := ⟨0,Nat.zero_lt_of_lt (ht i)⟩

def peak (ht : ∀ i, t < m i) (i : I) : Fin (depths m t i) :=
  ⟨m i-t-1, by have := ht i; unfold depths; omega⟩

def lowIdx (m : I → ℕ) (t : ℕ) (i : I) (j : Fin (depths m t i)) : Fin (m i) :=
  ⟨m i-1-j.val, by have h := j.isLt; unfold depths at h; omega⟩

def topIdx (ht : ∀ i, t < m i) (i : I) (j : Fin t) : Fin (m i) :=
  ⟨t-1-j.val, by have := ht i; omega⟩

/-- Bottom and top rows are now increasing. -/
def low (m : I → ℕ) (t : ℕ) (x : Rows m) : Rows (depths m t) :=
  fun i j ↦ x i (lowIdx m t i j)

def high (ht : ∀ i, t < m i) (x : Rows m) (i : I) (j : Fin t) :=
  x i (topIdx ht i j) - z ht x i

theorem low_peak (ht : ∀ i, t < m i) (x : Rows m) (i : I) :
    low m t x i (peak ht i) = z ht x i := by
  apply congrArg (x i)
  apply Fin.ext
  have hh := ht i
  dsimp only [lowIdx,peak]
  omega

variable [Fintype I]

structure Fits (ht : ∀ i, t < m i) (K : ℕ) (x : Rows m) : Prop where
  descending : ∀ i, Antitone (x i)
  cap : ∀ i, x i (first ht i) + (∑ j, z ht x j) ≤ K + z ht x i

variable {ht : ∀ i, t < m i} {x y : Rows m}

theorem Fits.low_mono (hx : Fits ht K x) (i : I) : Monotone (low m t x i) := by
  intro j k hjk
  apply hx.descending i
  change (lowIdx m t i k).val ≤ (lowIdx m t i j).val
  exact Nat.sub_le_sub_left hjk _

theorem Fits.low_le (hx : Fits ht K x) (i : I) (j : Fin (depths m t i)) :
    low m t x i j ≤ z ht x i := by
  apply hx.descending i
  change t ≤ m i-1-j.val
  have h := j.isLt
  unfold depths at h
  omega

theorem Fits.high_mono (hx : Fits ht K x) (i : I) : Monotone (high ht x i) := by
  intro j k hjk
  apply Nat.sub_le_sub_right
  apply hx.descending i
  change t-1-k.val ≤ t-1-j.val
  exact Nat.sub_le_sub_left hjk _

theorem Fits.total [Nonempty I] (hx : Fits ht K x) : (∑ j, z ht x j) ≤ K := by
  obtain ⟨i⟩ := ‹Nonempty I›
  have h := hx.cap i
  have hz : z ht x i ≤ x i (first ht i) := hx.descending i (show first ht i ≤ ⟨t,ht i⟩ from
    Nat.zero_le _)
  omega

theorem Fits.high_le (hx : Fits ht K x) (i : I) (j : Fin t) :
    (∑ a, z ht x a) + high ht x i j ≤ K := by
  have h := hx.cap i
  have h₁ : x i (topIdx ht i j) ≤ x i (first ht i) :=
    hx.descending i (show first ht i ≤ topIdx ht i j from Nat.zero_le _)
  have h₂ : z ht x i ≤ x i (topIdx ht i j) :=
    hx.descending i (show topIdx ht i j ≤ ⟨t,ht i⟩ from
      show t-1-j.val ≤ t by omega)
  unfold high
  omega

private theorem rows_ext (hx : Fits ht K x) (hy : Fits ht K y)
    (hz : z ht x = z ht y) (hl : low m t x = low m t y)
    (hh : high ht x = high ht y) : x = y := by
  funext i j
  by_cases hj : j.val < t
  · let l : Fin t := ⟨t-1-j.val,by omega⟩
    have he : topIdx ht i l = j := by
      apply Fin.ext
      dsimp only [topIdx,l]
      omega
    have h₁ : z ht x i ≤ x i j := hx.descending i (show j ≤ ⟨t,ht i⟩ from hj.le)
    have h₂ : z ht y i ≤ y i j := hy.descending i (show j ≤ ⟨t,ht i⟩ from hj.le)
    have H := congrFun (congrFun hh i) l
    unfold high at H
    rw [he,hz] at H
    rw [hz] at h₁
    omega
  · let l : Fin (depths m t i) := ⟨m i-1-j.val,by unfold depths; omega⟩
    have he : lowIdx m t i l = j := by
      apply Fin.ext
      dsimp only [lowIdx,l]
      omega
    have H := congrFun (congrFun hl i) l
    simpa only [low,he] using H

def merged (ht : ∀ i, t < m i) (x : Rows m) (e : Merge I t) :=
  fun j ↦ high ht x (e j).1 (e j).2

variable [LinearOrder I]

def encode (ht : ∀ i, t < m i) (x : Rows m) (e : Merge I t) :
    Site (depths m t) (Fintype.card I*t) → ℕ :=
  pack (d := depths m t) (z ht x) (low m t x) (merged ht x e)

theorem encode_injective (hx : Fits ht K x) (hy : Fits ht K y)
    {e g : Merge I t} (he : Stable e) (hg : Stable g)
    (hc : colors e = colors g) (hs : encode ht x e = encode ht y g) : x = y := by
  have h := stable_ext he hg hc
  subst g
  obtain ⟨hz,hl,hr⟩ := pack_recover (d := depths m t) (peak ht)
    (low_peak ht x) (low_peak ht y) hs
  apply rows_ext hx hy hz hl
  funext i j
  simpa only [merged,Equiv.apply_symm_apply] using congrFun hr (e.symm (i,j))

theorem encode_valid [Nonempty I] (hx : Fits ht K x)
    {e : Merge I t} (he : Monotone (merged ht x e))
    {n : ℕ} (J : Fin n ≃ Site (depths m t) (Fintype.card I*t))
    (hJ : Monotone (address (depths m t) (Fintype.card I*t) ∘ J)) :
    Monotone (encode ht x e ∘ J) ∧ ∀ j, encode ht x e (J j) ≤ K := by
  constructor
  · intro j k hjk
    exact pack_mono (d := depths m t) (z ht x) (low m t x) (merged ht x e)
      hx.low_mono hx.low_le he (hJ hjk)
  · intro j
    exact pack_bounded (d := depths m t) (z ht x) (low m t x) (merged ht x e)
      hx.low_le hx.total (fun i ↦ hx.high_le (e i).1 (e i).2) (J j)

#print axioms encode_injective
#print axioms encode_valid
end
end KiwiLean.P6b.Chamber
