module

public import KiwiLean.Wave36_4Support.Wave36_4FirstCandidates
public import KiwiLean.Wave36_4Support.Wave36_4Stabilization
public import KiwiLean.Wave36_4Support.Wave36_4RankBracketing
public import Mathlib.Topology.Algebra.Order.Field

@[expose] public section

open scoped Topology
open Filter Set
namespace KiwiLean.Wave36_4

/-- Keeping only points to the right of a threshold preserves the
optimum precisely when a longest chain starts on that side. The
restriction is placed on all positions, not just on the chosen head. -/
theorem threshold_optimum_iff_head {n : ℕ} (σ : Equiv.Perm (Fin n))
    (x : Fin n → ℝ) (hx : Monotone x) (q : ℝ)
    (r : Fin n) (hr : FirstCandidate σ r) (hmax : ∀ i, FirstCandidate σ i → i ≤ r) :
    (∃ p : List (Fin n), IsLIS σ p ∧ (∀ i ∈ p, q ≤ x i)) ↔ q ≤ x r := by
  constructor
  · rintro ⟨p,hp,hQ⟩
    cases p with
    | nil =>
      have H := hp.2 [r] (by simp [Increasing])
      simp at H
    | cons i t =>
      exact (hQ i (by simp)).trans (hx (hmax i ⟨t,hp⟩))
  · intro H
    obtain ⟨p,hp⟩ := hr
    refine ⟨r::p,hp,?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact H
    · exact H.trans (hx ((List.pairwise_cons.mp hp.1.1).1 _ hi).le)

/-- Order-based location of the first point and conversion to its two
rank coordinates on any realization satisfying the pathwise inputs. -/
theorem coupled_coordinates_to_ranks
    (p : ℕ → ℝ × ℝ) (B : Finset (ℝ × ℝ)) (r : ℝ)
    (hB : ∀ᶠ n in atTop, p n ∈ B)
    (hUnique : Set.InjOn Prod.fst (B : Set (ℝ × ℝ)))
    (hr : 0 < r)
    (hxTest : ∀ q : ℚ, 0 < q → ∀ᶠ n in atTop, (p n).1 < q ↔ r < q)
    (hx hy : ℕ → ℝ → ℝ) (hmx : ∀ n, Monotone (hx n)) (hmy : ∀ n, Monotone (hy n))
    (hBpos : ∀ b ∈ B, 0 < b.2)
    (hRx : ∀ q : ℚ, 0 < q → Tendsto (fun n => hx n q) atTop (𝓝 (q:ℝ)))
    (hRy : ∀ q : ℚ, 0 < q → Tendsto (fun n => hy n q) atTop (𝓝 (q:ℝ))) :
    ∃ b ∈ B, b.1 = r ∧ (∀ᶠ n in atTop, p n=b) ∧
      Tendsto (fun n => (hx n (p n).1,hy n (p n).2)) atTop (𝓝 b) := by
  have H := tendsto_of_rational_thresholds hr hxTest
  obtain ⟨b,hb,hbr,hbec⟩ := finite_box_first_point_stabilizes p B r hB hUnique H
  refine ⟨b,hb,hbr,hbec,?_⟩
  have Hx : Tendsto (fun n => hx n (p n).1) atTop (𝓝 r) :=
    rank_bracketing hmx hRx hr H
  have Hby : Tendsto (fun n => (p n).2) atTop (𝓝 b.2) :=
    tendsto_const_nhds.congr' (hbec.mono (fun n hn => (congrArg Prod.snd hn).symm))
  have Hy : Tendsto (fun n => hy n (p n).2) atTop (𝓝 b.2) :=
    rank_bracketing hmy hRy (hBpos b hb) Hby
  rw [← hbr] at Hx
  exact Hx.prodMk_nhds Hy


def posBox (S : Set (ℝ × ℝ)) (x y : ℝ) : Set (ℝ × ℝ) :=
  {z | z ∈ S ∧ 0 < z.1 ∧ z.1 ≤ x ∧ 0 < z.2 ∧ z.2 ≤ y}

/-- Two axes, local finiteness and distinct first coordinates suffice;
one need not separately assume there is a bounded random box
containing the first point eventually. -/
theorem coordinate_stabilization_from_two_axes
    (S : Set (ℝ × ℝ)) (p : ℕ → ℝ × ℝ) (vertical : ℕ → ℝ) (r w : ℝ)
    (hLocal : ∀ x y, (posBox S x y).Finite)
    (hUnique : Set.InjOn Prod.fst S)
    (hP : ∀ n, p n ∈ S ∧ 0 < (p n).1 ∧ 0 < (p n).2 ∧ (p n).2 ≤ vertical n)
    (hr : 0 < r) (hw : 0 < w)
    (hX : ∀ q : ℚ, 0 < q → ∀ᶠ n in atTop, (p n).1 < q ↔ r < q)
    (hY : ∀ q : ℚ, 0 < q → ∀ᶠ n in atTop, vertical n < q ↔ w < q)
    (hx hy : ℕ → ℝ → ℝ) (hmx : ∀ n, Monotone (hx n)) (hmy : ∀ n, Monotone (hy n))
    (hRx : ∀ q : ℚ, 0 < q → Tendsto (fun n => hx n q) atTop (𝓝 (q:ℝ)))
    (hRy : ∀ q : ℚ, 0 < q → Tendsto (fun n => hy n q) atTop (𝓝 (q:ℝ))) :
    ∃ b ∈ S, b.1 = r ∧ 0 < b.2 ∧ (∀ᶠ n in atTop, p n=b) ∧
      Tendsto (fun n => (hx n (p n).1,hy n (p n).2)) atTop (𝓝 b) := by
  classical
  let B := (hLocal (r+1) (w+1)).toFinset
  have HX := tendsto_of_rational_thresholds hr hX
  have HY := tendsto_of_rational_thresholds hw hY
  have hb : ∀ᶠ n in atTop, p n ∈ B := by
    filter_upwards [HX.eventually_lt_const (show r < r+1 by linarith),
      HY.eventually_lt_const (show w < w+1 by linarith)] with n hxn hyn
    have H := hP n
    exact ((hLocal (r+1) (w+1)).mem_toFinset).mpr ⟨H.1,H.2.1,hxn.le,H.2.2.1,H.2.2.2.trans hyn.le⟩
  have Hsub (b : ℝ × ℝ) (hb : b ∈ B) : b ∈ posBox S (r+1) (w+1) :=
    ((hLocal (r+1) (w+1)).mem_toFinset).mp hb
  obtain ⟨z,hz,hzr,hZ,hR⟩ := coupled_coordinates_to_ranks p B r hb
    (hUnique.mono (fun b hb => (Hsub b hb).1)) hr hX hx hy hmx hmy
    (fun b hb => (Hsub b hb).2.2.2.1) hRx hRy
  exact ⟨z,(Hsub z hz).1,hzr,(Hsub z hz).2.2.2.1,hZ,hR⟩

theorem same_mark_same_height {S : Set (ℝ × ℝ)} (h : Set.InjOn Prod.fst S)
    {r y τ : ℝ} (hy : (r,y) ∈ S) (ht : (r,τ) ∈ S) : y = τ :=
  congrArg Prod.snd (h hy ht rfl)

#print axioms coordinate_stabilization_from_two_axes
#print axioms same_mark_same_height
end KiwiLean.Wave36_4
