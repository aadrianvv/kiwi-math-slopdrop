import KiwiLean.R412.ClockMemoryBits

/-!
# R412: arithmetic of the finite random comparisons

This covers the tested widths and all scores, even if a random word
is zero or an entire batch or tape is rejected. Each width is computed
from the actual rational parameters, and each next table has already
been obtained from the realized prefix.
-/

set_option autoImplicit false
namespace KiwiLean.R412.Bump.Exact.Kit
open Adaptive PrivateGrid Shifts Shifts.Exact

variable {X I : Type*} {M N m b a h T : ℕ} {Q : Kit X I M N m}

def scoreBits (M a b : ℕ) := 128*(a+b+M+1)

lemma score_short {U : ℚ} (hU : Short a U) {f : X → X → ℚ} (hf : ∀ i j, Short b (f i j))
    (q : Trial X M) (i j : X) :
    Short (scoreBits M a b) (U/(8*M)) ∧
    Short (scoreBits M a b) (scoreQ f (U/(8*M)) q i j) := by
  have ht : Short 3 8 := by norm_num [Short]
  have hm := Short.nat (b := M) (n := M) Nat.lt_two_pow_self.le
  have hu := hU.divide (ht.times hm)
  have he := Short.nat (b := M+4) ((Nat.sub_le (M+4) (Nat.log 2 (q j).val)).trans
    Nat.lt_two_pow_self.le)
  exact ⟨hu.mono (by unfold scoreBits; omega),
    ((hu.times he).minus (hf i j)).mono (by unfold scoreBits; omega)⟩

variable [Fintype X] [DecidableEq X] {hm : 0 < M} {S : Stage X M} {x : X}

def clockScoreBits (n M N m l b : ℕ) :=
  scoreBits M (radixBits M b) (metricBits n M N m l b)

theorem InputBits.layer_short (H : Q.InputBits b) (hh : h ≤ N) (S : Stage X M)
    (t : Option (Cell X M)) (i j : X) :
    Short (metricBits (Fintype.card X) M N m Q.labels.labels.card b)
      ((Q.atLevel S h).table t i j) := by
  rcases t with _|t
  · exact (H.profile h hh i j).mono (by
      simp only [metricBits,reachBits]
      have hh' : b ≤ radixBits M b := radix_ge
      omega)
  obtain ⟨d,hd,hb,hg⟩ := H.common_grid
  exact ((hg.path_grid S.tower h t i j).short hd hb).mono (by simp only [metricBits,reachBits]; omega)

theorem InputBits.layer_score (H : Q.InputBits b) (hh : h ≤ N)
    (S : Stage X M) (t : Option (Cell X M)) (q : Trial X M) (i j : X) :
    let U := Layer.scale (α M) (Q.v h) t
    let B := clockScoreBits (Fintype.card X) M N m Q.labels.labels.card b
    Short B (U/(8*M)) ∧ Short B (scoreQ ((Q.atLevel S h).table t) (U/(8*M)) q i j) := by
  have hu : Short (radixBits M b) (Layer.scale (α M) (Q.v h) t) := by
    rcases t with _|t
    · exact (H.all_scales hh).2.1
    exact (H.all_scales hh).1
  exact score_short hu (H.layer_short hh S t) q i j

theorem InputBits.carrier_score (H : Q.InputBits b) (hh : h ≤ N)
    {w : Fin h → Deal X M T} (he : evolve (Q.step hm) (Stage.start x hm) h w = some S)
    (c : Colors X (Cell X M) M) (q : Trial X M) (i j : X) :
    let U := Q.u h
    let B := clockScoreBits (Fintype.card X) M N m Q.labels.labels.card b
    Short B (U/(8*M)) ∧ Short B (scoreQ (Q.table S h c) (U/(8*M)) q i j) :=
  score_short (H.all_scales hh).2.2.1 (H.table_short hh he c) q i j

#print axioms InputBits.layer_score
#print axioms InputBits.carrier_score
end KiwiLean.R412.Bump.Exact.Kit
