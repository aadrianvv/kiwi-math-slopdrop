module

public import KiwiLean.P6a.Grid

/-! Integral points dominated by marginals of weighted independent sets. -/
@[expose] public section
namespace KiwiLean.P6a
open Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {x y : V → ℝ} {k l : ℝ}

/-- The downward closure of the independent-set polytope dilated by `k`. -/
def StableHull (G : SimpleGraph V) (k : ℝ) (x : V → ℝ) : Prop :=
  ∃ w : Finset V → ℝ, (∀ S, 0 ≤ w S) ∧ (∑ S, w S) = k ∧
    (∀ S, 0 < w S → Gᶜ.IsClique (S : Set V)) ∧
    ∀ i, x i ≤ ∑ S, if i ∈ S then w S else 0

lemma TightLaw.stableHull {w : Finset V → ℝ} (h : TightLaw G x w) :
    StableHull Gᶜ 1 (fun i => ∑ S, if i ∈ S then w S else 0) :=
  ⟨w, h.nonneg, h.total, fun S hS => by simpa using (h.tight S hS).1, fun _ => le_rfl⟩

namespace StableHull

/-- Combine weights when the same independent set occurs several times. -/
lemma of_family {ι : Type} (T : Finset ι) (A : ι → Finset V) (w : ι → ℝ)
    (hw : ∀ t ∈ T, 0 ≤ w t) (ht : ∑ t ∈ T, w t = k)
    (ha : ∀ t ∈ T, 0 < w t → Gᶜ.IsClique (A t : Set V))
    (hm : ∀ i, x i ≤ ∑ t ∈ T, if i ∈ A t then w t else 0) :
    StableHull G k x := by
  refine ⟨fun S => ∑ t ∈ T with A t = S, w t, fun S => ?_, (sum_fiberwise T A w).trans ht,
    fun S hS => ?_, fun i => (hm i).trans_eq ?_⟩
  · exact sum_nonneg fun t ht => hw t (mem_filter.mp ht).1
  · by_contra hn
    refine hS.not_ge (sum_nonpos fun t ht => le_of_not_gt fun hp => hn ?_)
    obtain ⟨ht',rfl⟩ := mem_filter.mp ht
    exact ha t ht' hp
  · rw [← sum_fiberwise T A (fun t => if i ∈ A t then w t else 0)]
    refine sum_congr rfl fun S _ => ?_
    have he := sum_ite_irrel (i ∈ S) (T.filter fun t => A t = S) w (fun _ => 0)
    rw [sum_const_zero] at he
    rw [← he]
    exact sum_congr rfl fun t ht => by rw [(mem_filter.mp ht).2]

lemma zero (G : SimpleGraph V) {k : ℝ} (hk : 0 ≤ k) :
    StableHull G k (fun _ => 0) := by
  refine of_family {(0 : ℕ)} (fun _ => ∅) (fun _ => k) (fun _ _ => hk) (by simp)
    (by simp) (by simp)

lemma indicator (G : SimpleGraph V) (S : Finset V) :
    StableHull G S.card (fun i => if i ∈ S then 1 else 0) := by
  exact of_family S (fun j => {j}) (fun _ => 1) (by simp) (by simp) (by simp) (by simp)

lemma ones (G : SimpleGraph V) : StableHull G (Fintype.card V : ℝ) (fun _ => 1) := by
  simpa using indicator G univ

lemma add (hx : StableHull G k x) (hy : StableHull G l y) :
    StableHull G (k + l) (fun i => x i + y i) := by
  obtain ⟨w,hw,ht,hc,hm⟩ := hx
  obtain ⟨v,hv,hu,hd,hn⟩ := hy
  refine ⟨fun S => w S + v S, fun S => add_nonneg (hw S) (hv S),
    by rw [sum_add_distrib,ht,hu], fun S hS => ?_, fun i => ?_⟩
  · by_cases hp : 0 < w S
    · exact hc S hp
    · exact hd S (by linarith)
  · simpa only [← sum_filter, sum_add_distrib] using add_le_add (hm i) (hn i)

lemma smul (hx : StableHull G k x) {r : ℝ} (hr : 0 ≤ r) :
    StableHull G (r*k) (fun i => r*x i) := by
  obtain ⟨w,hw,ht,hc,hm⟩ := hx
  refine ⟨fun S => r * w S, fun S => mul_nonneg hr (hw S), by rw [← mul_sum, ht],
    fun S hS => hc S (pos_of_mul_pos_right hS hr), fun i => ?_⟩
  simpa only [← sum_filter, mul_sum] using mul_le_mul_of_nonneg_left (hm i) hr

lemma mono (h : StableHull G k x) (hkl : k ≤ l) (hy : ∀ i, y i ≤ x i) :
    StableHull G l y := by
  have ha := h.add (zero G (sub_nonneg.mpr hkl))
  rw [add_sub_cancel] at ha
  obtain ⟨w,hw,ht,hc,hm⟩ := ha
  exact ⟨w,hw,ht,hc,fun i => (hy i).trans (by simpa using hm i)⟩

/-- A clique meets each independent set in at most one vertex. -/
lemma clique_le (hx : StableHull G k x) (S : Finset V) (hs : G.IsClique (S : Set V)) :
    ∑ i ∈ S, x i ≤ k := by
  obtain ⟨w,hw,ht,hc,hm⟩ := hx
  refine (sum_le_sum (fun i (_ : i ∈ S) => hm i)).trans ?_
  rw [sum_comm]
  refine le_trans (sum_le_sum (g := w) ?_) ht.le
  intro T _
  rw [← sum_filter, filter_mem_eq_inter, sum_const, nsmul_eq_mul]
  rcases (hw T).eq_or_lt with he | hp
  · rw [← he, mul_zero]
  have hi : (S ∩ T).card ≤ 1 := by
    refine card_le_one.mpr fun i hi j hj => ?_
    obtain ⟨his, hit⟩ := mem_inter.mp hi
    obtain ⟨hjs, hjt⟩ := mem_inter.mp hj
    by_contra hne
    exact ((G.compl_adj i j).mp (hc T hp hit hjt hne)).2 (hs his hjs hne)
  exact mul_le_of_le_one_left hp.le (by exact_mod_cast hi)

end StableHull

/-- Stable-set grid at dilation `k`. -/
def stableGrid (G : SimpleGraph V) (k : ℕ) : Finset (V → ℕ) := by
  classical
  exact (grid G k).filter (fun z => StableHull G k (fun i => (z i : ℝ)))

theorem stableGrid_subset_grid (G : SimpleGraph V) (k : ℕ) : stableGrid G k ⊆ grid G k := by
  classical
  exact filter_subset _ _

@[simp] theorem mem_stableGrid {k : ℕ} {z : V → ℕ} :
    z ∈ stableGrid G k ↔ StableHull G k (fun i => (z i : ℝ)) := by
  classical
  rw [stableGrid, mem_filter, and_iff_right_iff_imp]
  intro hz
  apply mem_grid.mpr
  intro S hs
  exact_mod_cast hz.clique_le S hs

theorem stableGrid_mono (G : SimpleGraph V) {k l : ℕ} (h : k ≤ l) :
    stableGrid G k ⊆ stableGrid G l :=
  fun _ hz => mem_stableGrid.mpr ((mem_stableGrid.mp hz).mono (by exact_mod_cast h) (fun _ => le_rfl))

def StableLower (G : SimpleGraph V) (a : ℝ) : Prop :=
  ∃ L : ℕ, ∀ k : ℕ, a * (k:ℝ)^(Fintype.card V) ≤ ((stableGrid G (k+L)).card:ℝ)

end
end KiwiLean.P6a
