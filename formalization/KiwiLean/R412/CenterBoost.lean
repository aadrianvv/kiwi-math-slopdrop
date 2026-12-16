import KiwiLean.R412.ShiftedCenters

/-!
# R412: the four-bit boost and the top-set argument

A valid trial can promote any subset of the contenders by four score
units. The subset becomes the unique top set of its size, even if none
of the original scores were distinct. Thus the boosted draw recovers
the subset; only four discarded bits per promoted center are needed to
recover the original trial.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Shifts

variable {X : Type*} {M : ℕ}

def shift (i : Word M) : Word M := ⟨i.val / 16,(Nat.div_le_self _ _).trans_lt i.isLt⟩

def residue (i : Word M) : Fin 16 := ⟨i.val % 16,Nat.mod_lt _ (by decide)⟩

theorem shift_injective {i j : Word M} (h : shift i = shift j) (hr : residue i = residue j) :
    i = j := by
  have hh : i.val/16 = j.val/16 := congrArg Fin.val h
  have hh' : i.val%16 = j.val%16 := congrArg Fin.val hr
  exact Fin.ext (by omega)

theorem shift_level {i : Word M} (h : 16 ≤ i.val) : level (shift i) = level i + 4 := by
  have hlo : 4 ≤ Nat.log 2 i.val := Nat.le_log_of_pow_le (by decide) h
  have hhi : Nat.log 2 i.val < M+5 := Nat.log_lt_of_lt_pow (by omega) i.isLt
  have hh : Nat.log 2 (i.val / 16) = Nat.log 2 i.val - 4 := Nat.log_div_base_pow 2 i.val 4
  unfold level shift
  dsimp only
  omega

def boost (u : Trial X M) (A : Finset X) (x : X) := if x ∈ A then shift (u x) else u x

theorem recover {u v : Trial X M} {A : Finset X} (h : boost u A = boost v A)
    (hr : ∀ x ∈ A, residue (u x) = residue (v x)) : u = v := by
  funext x
  have hh := congrFun h x
  by_cases hx : x ∈ A
  · simp only [boost,hx,ite_true] at hh
    exact shift_injective hh (hr x hx)
  · simpa [boost,hx] using hh

variable (D : PseudoMetricSpace X) {p : ℝ} {x : X} {u : Trial X M} {A : Finset X}

theorem promoted (p : ℝ) (h : valid u) {b : X} (hb : b ∈ A) :
    score D p (boost u A) x b = score D p u x b + 4*p := by
  simp only [score,boost,hb,ite_true,shift_level (h b),Nat.cast_add,Nat.cast_ofNat]
  ring

theorem unchanged (p : ℝ) {b : X} (hb : b ∉ A) :
    score D p (boost u A) x b = score D p u x b := by simp [score,boost,hb]

def topSet (f : X → ℝ) (A : Finset X) : Prop := ∀ b ∈ A, ∀ c ∉ A, f c < f b

theorem top_unique {f : X → ℝ} {B : Finset X} (ha : topSet f A) (hb : topSet f B)
    (h : A.card = B.card) : A = B := by
  apply eq_of_subset_of_card_le _ h.ge
  intro x hx
  by_contra hn
  have hba : ¬B ⊆ A := fun hh => hn ((eq_of_subset_of_card_le hh h.le).symm ▸ hx)
  obtain ⟨y,hy,hy'⟩ := not_subset.mp hba
  exact (ha _ hx _ hy').not_ge (hb _ hy _ hn).le

variable [Fintype X]

theorem boost_top (hp : 0 < p) (h : valid u) (ha : A ⊆ near D p u x) :
    topSet (score D p (boost u A) x) A := by
  intro b hb c hc
  rw [promoted D p h hb,unchanged D p hc]
  linarith [(mem_filter.mp (ha hb)).2 c]

def boostWinner (D : PseudoMetricSpace X) (p : ℝ) (x : X) (u : Trial X M) :=
  boost u {winner D p u x}

theorem boost_padding (hp : 0 < p) (h : valid u) (x : X) :
    padded D p (boostWinner D p x u) x ∧ winner D p (boostWinner D p x u) x = winner D p u x := by
  apply margin_pads D p hp
  intro c hc
  unfold boostWinner
  rw [promoted D p h (mem_singleton_self _),unchanged D p (by simpa using hc)]
  linarith [winner_max D p u x c]

end KiwiLean.R412.Shifts
