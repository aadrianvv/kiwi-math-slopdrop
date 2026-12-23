import KiwiLean.R412.SearchDotTape
import KiwiLean.R412.SearchFractionView
import KiwiLean.R412.LPDecisionBudget

/-! The arithmetic machine on the actual executed homogeneous LP rows:
each partial sum is charged on its actual canonical binary encoding,
including rejected and infeasible rows. Bounds depend only on the
given coefficient width, input dimension and table size. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
open Finset
namespace KiwiLean.R412.Adaptive

open BitWork
theorem Short.within {q : ℚ} {w : ℕ} (h : Short w q) : Within (w+1) q := by
  have num : q.num.natAbs≤2^w := by
    rw [←Nat.cast_le (α:=ℤ),Int.natCast_natAbs,Nat.cast_pow,Nat.cast_ofNat]; exact h.2
  have lt : 2^w<2^(w+1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  exact ⟨num.trans_lt lt,h.1.trans_lt lt⟩

namespace Rescale
variable {ι : Type} {m B L t k : ℕ} {a : ι → Point m}

/-- The two multiplicands, not just their inner product, have bounded
binary representations at every entry of the real perceptron history. -/
theorem Ready.operands (H : Ready a B) (order : List ι) (hk : k≤t) (i : ι) (j : Fin m) :
    let v := fun q => normalized L (a q)
    let u := (run v order k).1
    Short (B+1) (v i j) ∧ Short (B+(t+1)) (u j) := by
  obtain ⟨d,hd,bd,hg⟩ := H.fixed
  exact ⟨((hg i).normal L).short hd bd (doubling_size_eq (H.bound i) (L+1)) j,
    (Fixed.run_grid (fun i => (hg i).normal L) order k).short hd bd
      (run_energy (fun i => normal_upper (H.bound i) L) order hk) j⟩

def rowPairs (x y : Point m) :=
  (List.finRange m).map fun j => (bitsOf (x j),bitsOf (y j))

theorem rowPairs_read (x y : Point m) : (evalPairs (rowPairs x y)).1.read=dot x y := by
  rw [(pairs_read _).2]
  unfold rowPairs
  rw [sumPairs_map _ _ (List.nodup_finRange _)]
  simp [dot,bitsOf_read]

theorem Ready.tape_dot (H : Ready a B) (order : List ι) (hk : k≤t) (i : ι) :
    let v := fun q => normalized L (a q)
    let u := (run v order k).1
    let bits := B+B+(m+(1+(t+1)))+1
    (evalPairs (rowPairs (v i) u)).2≤2+m*(2*qUnit bits+6) := by
  intro v u bits
  let g (j : Fin m) := (bitsOf (v i j),bitsOf (u j))
  have C : PrefixCaps bits ((List.finRange m).map g) := by
    apply subset_gives_caps _ _ (List.nodup_finRange _) bits
    · intro j _
      have A := H.operands (L:=L) order hk i j
      exact ⟨bitsOf_width ((A.1.mono (show B+1≤B+B+(m+(1+(t+1))) by omega)).within),
        bitsOf_width ((A.2.mono (show B+(t+1)≤B+B+(m+(1+(t+1))) by omega)).within)⟩
    · intro S _
      simpa only [g,bitsOf_read,bits] using (H.comparisons order L hk i S).within
  have W := (pairs_cost (by dsimp only [bits]; omega : 1≤bits) _ C).2
  simpa only [rowPairs,List.length_map,List.length_finRange,g] using W

end Rescale
namespace ExactLP
open Rescale
variable {ι : Type} [Fintype ι] [DecidableEq ι] {m s : ℕ} {P : System ι m}

/-- No feasibility witness is needed. This is a true rational bit-program
for every inner-product call along the *actual* LP decision trace. -/
theorem execution_tape {a : Row ι m → Point (m+1)} (hs : P.bits s) (o : List ι)
    (ha : a∈execution P o s) {k : ℕ} (hk : k≤ innerCount m (Fintype.card ι) s)
    (i : Row ι m) :
    let n := Fintype.card ι
    let v := fun j => normalized (budget m n s) (a j)
    let u := (run v (rows o m) k).1
    (evalPairs (rowPairs (v i) u)).1.read=dot (v i) u ∧
    (evalPairs (rowPairs (v i) u)).2≤2+(m+1)*(2*qUnit (dotBits m n s+1)+6) := by
  have H := trace_ready (rounds_pos ..) ⟨matrix_size hs,input_grid hs⟩ ha
  exact ⟨rowPairs_read ..,H.tape_dot (rows o m) hk i⟩

#print axioms execution_tape
end ExactLP
end KiwiLean.R412.Adaptive
