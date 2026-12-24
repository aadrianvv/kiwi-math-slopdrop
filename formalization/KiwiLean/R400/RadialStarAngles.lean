import KiwiLean.R400.RadialStarTiles
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Fin

/-!
# Cyclic angular gaps from the actual finite set of radial-star marks

Discard a possible zero mark and deduplicate equal arguments using the
Finset image. Append one full turn to the first sorted angle. The open
intervals between consecutive endpoints contain no lift of any marked
direction. The number of gaps is at most the original number of marks.
-/

set_option autoImplicit false

open Set
open scoped BigOperators

namespace KiwiLean.R400.RadialStarAngles

open RadialStarDomain RadialStarTiles

noncomputable section

def angles (marks : Finset ℂ) : Finset ℝ := by
  classical
  exact (marks.filter (fun z => z ≠ (0:ℂ))).image Complex.arg

theorem mem_angles {marks : Finset ℂ} {θ : ℝ} :
    θ ∈ angles marks ↔ ∃ z ∈ marks, z ≠ (0:ℂ) ∧ Complex.arg z = θ := by
  classical
  simp [angles, and_assoc]

theorem angles_card_le (marks : Finset ℂ) : (angles marks).card ≤ marks.card := by
  classical
  exact (Finset.card_image_le).trans (Finset.card_filter_le marks _)

private theorem direction_arg {z : ℂ} (hz : z ≠ 0) :
    direction (Complex.arg z) = z / (‖z‖ : ℂ) := by
  have nz : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hz)
  apply (eq_div_iff nz).mpr
  unfold direction
  rw [mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I z

theorem forbidden_iff_integer_turn {marks : Finset ℂ} {θ : ℝ} :
    θ ∈ forbidden marks ↔ ∃ a ∈ angles marks, ∃ k : ℤ, θ = a + (k:ℝ)*(2*Real.pi) := by
  constructor
  · rintro ⟨z,hz,h0,hd⟩
    refine ⟨Complex.arg z, mem_angles.mpr ⟨z,hz,h0,rfl⟩, ?_⟩
    rw [← direction_arg h0] at hd
    obtain ⟨k,kEq⟩ := Complex.exp_eq_exp_iff_exists_int.mp hd
    refine ⟨k, ?_⟩
    have eq := congrArg Complex.im kEq
    simpa [Complex.add_im, Complex.mul_im, mul_assoc] using eq
  · rintro ⟨a,ha,k,he⟩
    obtain ⟨z,hz,h0,rfl⟩ := mem_angles.mp ha
    refine ⟨z,hz,h0, ?_⟩
    rw [← direction_arg h0]
    apply Complex.exp_eq_exp_iff_exists_int.mpr
    refine ⟨k, ?_⟩
    rw [he]
    push_cast
    ring

private theorem arg_low {marks : Finset ℂ} {a : ℝ} (ha : a ∈ angles marks) : -Real.pi < a := by
  obtain ⟨z,_,_,rfl⟩ := mem_angles.mp ha
  exact Complex.neg_pi_lt_arg z

private theorem arg_high {marks : Finset ℂ} {a : ℝ} (ha : a ∈ angles marks) : a ≤ Real.pi := by
  obtain ⟨z,_,_,rfl⟩ := mem_angles.mp ha
  exact Complex.arg_le_pi z

structure Partition (marks : Finset ℂ) where
  q : ℕ
  positive : 0 < q
  card_bound : q ≤ marks.card
  θ : Fin (q+1) → ℝ
  ordered : StrictMono θ
  fullTurn : θ (Fin.last q) = θ 0 + 2*Real.pi
  gap_clear : ∀ i : Fin q, ∀ y ∈ Ioo (θ i.castSucc) (θ i.succ), y ∉ forbidden marks

def Partition.gap {marks : Finset ℂ} (P : Partition marks) (i : Fin P.q) : Gap :=
  ⟨P.θ i.castSucc, P.θ i.succ, P.ordered (show i.castSucc < i.succ from Nat.lt_succ_self i.val)⟩

theorem Partition.width_sum {marks : Finset ℂ} (P : Partition marks) :
    ∑ i : Fin P.q, (P.gap i).width = 2*Real.pi := by
  change (∑ i : Fin P.q, (P.θ i.succ-P.θ i.castSucc)) = 2*Real.pi
  rw [Finset.sum_sub_distrib]
  have s1 := Fin.sum_univ_succ P.θ
  have s2 := Fin.sum_univ_castSucc P.θ
  linarith [P.fullTurn]

theorem Partition.width_le {marks : Finset ℂ} (P : Partition marks) (i : Fin P.q) :
    (P.gap i).width ≤ 2*Real.pi := by
  rw [← P.width_sum]
  exact Finset.single_le_sum (f := fun k => (P.gap k).width)
    (fun k _ => (P.gap k).width_pos.le) (Finset.mem_univ i)

/-- Sorting distinct nonzero arguments gives the required actual cyclic
partition, without using the number of marked points with multiplicity. -/
def makePartition (marks : Finset ℂ) (nonzero : ∃ z ∈ marks, z ≠ (0:ℂ)) :
    Partition marks := by
  classical
  let S := angles marks
  let q := S.card
  have qpos : 0 < q := by
    obtain ⟨z,hz,h0⟩ := nonzero
    exact Finset.card_pos.mpr ⟨Complex.arg z,mem_angles.mpr ⟨z,hz,h0,rfl⟩⟩
  let f : Fin q ↪o ℝ := S.orderEmbOfFin (rfl : S.card = q)
  let i₀ : Fin q := ⟨0,qpos⟩
  have belongs (i : Fin q) : f i ∈ S := S.orderEmbOfFin_mem rfl i
  have within (i : Fin q) : f i < f i₀ + 2*Real.pi := by
    linarith [arg_high (belongs i), arg_low (belongs i₀)]
  have first_le (i : Fin q) : f i₀ ≤ f i := f.monotone (show i₀ ≤ i from i.val.zero_le)
  let θ : Fin (q+1) → ℝ := Fin.lastCases (f i₀ + 2*Real.pi) f
  have θ_cast (i : Fin q) : θ i.castSucc = f i := by simp [θ]
  have θ_last : θ (Fin.last q) = f i₀ + 2*Real.pi := by simp [θ]
  have θ_first : θ (0 : Fin (q+1)) = f i₀ := θ_cast i₀
  have mono : StrictMono θ := by
    intro i j hij
    by_cases last : j = Fin.last q
    · subst j
      let i' : Fin q := ⟨i.val, show i.val < q from hij⟩
      have eq : i = i'.castSucc := Fin.ext rfl
      rw [eq, θ_cast, θ_last]
      exact within i'
    · have vj : j.val < q :=
        lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) (fun h => last (Fin.ext h))
      let j' : Fin q := ⟨j.val,vj⟩
      let i' : Fin q := ⟨i.val,Nat.lt_trans (show i.val < j.val from hij) vj⟩
      have ei : i=i'.castSucc := Fin.ext rfl
      have ej : j=j'.castSucc := Fin.ext rfl
      rw [ei,ej,θ_cast,θ_cast]
      exact f.strictMono (show i' < j' from hij)
  refine ⟨q,qpos,angles_card_le _,θ,mono,θ_last.trans (congrArg (fun a=>a+2*Real.pi) θ_first.symm),?_⟩
  intro i y hy forbid
  obtain ⟨a,ha,k,yk⟩ := forbidden_iff_integer_turn.mp forbid
  have image : range f = (S : Set ℝ) := S.range_orderEmbOfFin rfl
  obtain ⟨j,rfl⟩ := (image.symm ▸ ha : a ∈ range f)
  have lower : f i₀ < y := by
    rw [← θ_first]
    exact (mono.monotone (Fin.zero_le _)).trans_lt hy.1
  have upper : y < f i₀+2*Real.pi := by
    rw [← θ_last]
    exact hy.2.trans_le (mono.monotone (Fin.le_last _))
  have k0 : k = 0 := by
    by_contra hk
    rcases lt_or_gt_of_ne hk with hn | hn
    · have kk : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      have prod := mul_le_mul_of_nonneg_right kk (by positivity : 0 ≤ 2*Real.pi)
      linarith [within j,yk]
    · have kk : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
      have prod := mul_le_mul_of_nonneg_right kk (by positivity : 0 ≤ 2*Real.pi)
      linarith [first_le j,yk]
  have eq : y = θ j.castSucc := by simpa [k0,θ_cast] using yk
  rw [eq] at hy
  have ha := (mono.lt_iff_lt).mp hy.1
  have hb := (mono.lt_iff_lt).mp hy.2
  have n1 : i.val < j.val := ha
  have n2 : j.val < i.val+1 := hb
  omega

end

end KiwiLean.R400.RadialStarAngles
