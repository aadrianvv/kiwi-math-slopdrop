import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Multiset
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Algebra.InfiniteSum.Group

/-! R418 §8: the multiset (infinite symmetric wreath-product) step preserves
convergence inside the disk. Encode a multiset by the graph of its multiplicity
function; only one pair (type, positive multiplicity) can occur per type. -/
namespace KiwiLean.R418

open Finset
variable {ι : Type*}

/-- If type weights bᵢ are summable and uniformly bounded below 1, all
finite multisets of types, weighted multiplicatively, also have finite mass.
This is the analytic Euler-product bound; the proof does not assume convergence
of a rearranged infinite product. -/
theorem multiset_weight_summable {b : ι → ℝ} {z : ℝ} (hz : 0 ≤ z) (hz1 : z < 1)
    (h0 : ∀ i, 0 ≤ b i) (hcap : ∀ i, b i ≤ z) (hs : Summable b) :
    Summable (fun f : ι →₀ ℕ => f.prod (fun i k => (b i)^k)) := by
  classical
  let w (p : ι × ℕ) : ℝ := if p.2 = 0 then 0 else b p.1 ^ p.2
  let q (k : ℕ) := z ^ (k-1)
  have hq : Summable q := (summable_nat_add_iff 1).mp (by
    simpa [q] using summable_geometric_of_lt_one hz hz1)
  have hw (p : ι × ℕ) : 0 ≤ w p := by
    unfold w; split <;> first | exact le_rfl | exact pow_nonneg (h0 _) _
  have small (p : ι × ℕ) : w p ≤ b p.1 * q p.2 := by
    rcases p with ⟨i,k⟩
    cases k with
    | zero => simpa [w,q] using h0 i
    | succ k =>
      simp only [w,Nat.succ_ne_zero,ite_false,q,Nat.add_sub_cancel,pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h0 i) (hcap i) k) (h0 i)
  have sw : Summable w := .of_nonneg_of_le hw small
    (hs.mul_of_nonneg hq h0 (fun k => pow_nonneg hz _))
  have sp := (summable_finsetProd_of_summable_nonneg hw sw).comp_injective
    (Finsupp.graph_injective ι ℕ)
  refine sp.congr (fun f => ?_)
  change (∏ x ∈ f.graph, w x) = ∏ i ∈ f.support, (b i)^(f i)
  rw [Finsupp.graph,Finset.prod_map]
  apply Finset.prod_congr rfl
  intro i hi
  change (if f i = 0 then 0 else b i ^ f i) = b i ^ f i
  rw [ite_eq_right (Finsupp.mem_support_iff.mp hi)]

/-- Types of previous nonempty decorated copy of positive weight n+1,
with d(n) possible colours for that weight. -/
abbrev WreathType (d : ℕ → ℕ) := Σ n : ℕ, Fin (d n)

/-- Total weight of a multiset of nonempty types. -/
def wreathWeight {d : ℕ → ℕ} (f : WreathType d →₀ ℕ) := f.sum (fun i k => (i.1+1)*k)

/-- Convergence of the series for nonempty types implies convergence of the
series over their *actual* finite multisets. Includes arbitrary, nonconstant
multiplicities and unbounded degrees. -/
theorem wreath_type_summable (d : ℕ → ℕ) {z : ℝ} (hz : 0 ≤ z) (hz1 : z < 1)
    (hd : Summable (fun n => (d n : ℝ) * z^(n+1))) :
    Summable (fun f : WreathType d →₀ ℕ => z ^ wreathWeight f) := by
  let b : WreathType d → ℝ := fun i => z^(i.1+1)
  have nonneg (i : WreathType d) : 0 ≤ b i := pow_nonneg hz _
  have row (n : ℕ) : (∑' j : Fin (d n), b ⟨n,j⟩) = (d n : ℝ) * z^(n+1) := by
    simp only [b,tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hb : Summable b := (summable_sigma_of_nonneg (α := ℕ) (β := fun n => Fin (d n))
    (f := b) nonneg).2 ⟨fun _ => Summable.of_finite,hd.congr (fun n => (row n).symm)⟩
  have cap (i : WreathType d) : b i ≤ z := by
    change z^(i.1+1) ≤ z
    calc z^(i.1+1) ≤ z^1 := pow_le_pow_of_le_one hz hz1.le (Nat.succ_le_succ (Nat.zero_le _))
         _ = z := pow_one _
  have hm := multiset_weight_summable (ι := WreathType d) (b := b) (z := z) hz hz1 nonneg cap hb
  refine hm.congr (fun f => ?_)
  change (∏ i ∈ f.support, (z^(i.1+1))^(f i)) = z ^ (∑ i ∈ f.support, (i.1+1) * f i)
  calc
    _ = ∏ i ∈ f.support, z^((i.1+1)*f i) :=
      Finset.prod_congr rfl fun i _ => (pow_mul z (i.1+1) (f i)).symm
    _ = _ := Finset.prod_pow_eq_pow_sum f.support (fun i => (i.1+1)*f i) z

/-- The concrete coefficientwise statement for §8: the number of wreath
decorations of total size n has a convergent ordinary generating series at
every positive interior radius where the base series converges. Natural
cardinality is not being used to conceal infinite fibres; finiteness of every
weight layer is included in the conclusion. -/
theorem wreath_coefficients_summable (d : ℕ → ℕ) {z : ℝ} (hz : 0 < z) (hz1 : z < 1)
    (hd : Summable (fun n => (d n : ℝ) * z^(n+1))) :
    (∀ n, Finite {f : WreathType d →₀ ℕ // wreathWeight f = n}) ∧
    Summable (fun n => (Nat.card {f : WreathType d →₀ ℕ // wreathWeight f = n} : ℝ) * z^n) := by
  classical
  let S (n : ℕ) := {f : WreathType d →₀ ℕ | wreathWeight f = n}
  have hw := wreath_type_summable d hz.le hz1 hd
  have hs : ∀ f : WreathType d →₀ ℕ, ∃! n, f ∈ S n :=
    fun f => ⟨_,rfl,fun _ e => e.symm⟩
  obtain ⟨hfib,htot⟩ := (summable_partition (s := S) (fun f => pow_nonneg hz.le (wreathWeight f)) hs).mp hw
  have finite (n : ℕ) : Finite (S n) := not_infinite_iff_finite.mp (by
    intro hi
    let : Infinite (S n) := hi
    have hc : Summable (fun _ : S n => z^n) := (hfib n).congr (fun x => congrArg (z^·) x.property)
    exact (pow_pos hz n).ne' ((summable_const_iff (z^n)).mp hc))
  refine ⟨finite,htot.congr (fun n => ?_)⟩
  have : Finite (S n) := finite n
  let : Fintype (S n) := Fintype.ofFinite _
  change (∑' x : S n, z^wreathWeight x.val) = (Nat.card (S n) : ℝ) * z^n
  calc
    _ = ∑' _ : S n, z^n := tsum_congr fun x => congrArg (z^·) x.property
    _ = _ := by simp [tsum_fintype,Nat.card_eq_fintype_card]

end KiwiLean.R418
