import KiwiLean.P5d.Concatenate

/-! A deterministic thinning argument. The only occupation statistic
needed is the maximum number of samples in a set of bounded diameter;
the center of the set need not belong to a predetermined spatial grid. -/
namespace KiwiLean.P5d
open Finset
noncomputable section

variable {N d L : ℕ} {x : ℕ → VectorD d} {D a s g : ℝ} {f : WalkPath d}

def SmallDiameter (x : ℕ → VectorD d) (D : ℝ) (u : Finset ℕ) :=
  ∀ i ∈ u, ∀ j ∈ u, dist (x i) (x j) ≤ D

def Occupation (N : ℕ) (x : ℕ → VectorD d) (D : ℝ) (L : ℕ) :=
  ∀ u ⊆ range N, SmallDiameter x D u → u.card ≤ L

theorem thin (hd : 0 ≤ D) (h : Occupation N x (2*D) L)
    {u : Finset ℕ} (hu : u ⊆ range N) :
    ∃ v ⊆ u, Chain (fun y z ↦ D < dist y z) x v ∧ u.card ≤ L*v.card := by
  induction u using Finset.strongInductionOn with
  | _ u ih =>
    by_cases hn : u.Nonempty
    · let i := u.min' hn
      let S := u.filter (fun j ↦ dist (x i) (x j) ≤ D)
      have hi : i ∈ u := min'_mem u hn
      have his : i ∈ S := mem_filter.mpr ⟨hi,by simpa using hd⟩
      have hsu : S ⊆ u := filter_subset _ _
      have hsmall : S.card ≤ L := by
        apply h _ (hsu.trans hu)
        intro b hb c hc
        have h₁ := (mem_filter.mp hb).2
        have h₂ := (mem_filter.mp hc).2
        refine (dist_triangle (x b) (x i) (x c)).trans ?_
        rw [dist_comm (x b) (x i),two_mul]
        exact add_le_add h₁ h₂
      have hlt : u \ S ⊂ u :=
        ⟨sdiff_subset,fun hh ↦ (mem_sdiff.mp (hh hi)).2 his⟩
      obtain ⟨v,hv,hc,hcard⟩ := ih (u \ S) hlt (hlt.1.trans hu)
      have hvu := hv.trans hlt.1
      have hn' : i ∉ v := fun hh ↦ (mem_sdiff.mp (hv hh)).2 his
      refine ⟨insert i v,insert_subset hi hvu,?_,?_⟩
      · intro b hb c hc' hbc
        rcases mem_insert.mp hb with rfl|hb
        · rcases mem_insert.mp hc' with rfl|hc'
          · exact (lt_irrefl _ hbc).elim
          · exact lt_of_not_ge (fun hh ↦
              (mem_sdiff.mp (hv hc')).2 (mem_filter.mpr ⟨hvu hc',hh⟩))
        · rcases mem_insert.mp hc' with rfl|hc'
          · exact (not_lt_of_ge (min'_le _ _ (hvu hb)) hbc).elim
          · exact hc _ hb _ hc' hbc
      · rw [card_insert_of_notMem hn',Nat.mul_succ]
        rw [card_sdiff_of_subset hsu] at hcard
        omega
    · rw [not_nonempty_iff_eq_empty.mp hn]
      exact ⟨∅,Subset.rfl,by simp [Chain],by simp⟩

def shear (s : ℝ) (z : VectorD d) : VectorD d := fun r ↦ z r + s * ∑ i, z i

theorem shear_gap {u v : VectorD d} (ha : 0 ≤ a) (hs : 0 < s)
    (hg : g ≤ s*(D-2*a*((d:ℝ)+1))-2*a) (hd : D < dist u v)
    (huv : ∀ i, u i ≤ v i + 2*a) : GapStep g (shear s u) (shear s v) := by
  let w (i : Fin d) := v i - u i + 2*a
  have hw (i) : 0 ≤ w i := by unfold w; linarith only [huv i]
  have hb : dist u v ≤ (∑ i, w i) + 2*a := by
    rw [dist_eq_norm]
    have hw' : 0 ≤ ∑ i, w i := sum_nonneg (fun i _ ↦ hw i)
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [Pi.sub_apply,Real.norm_eq_abs]
    have hl := single_le_sum (f := w) (fun i _ ↦ hw i) (mem_univ i)
    apply abs_le.mpr
    unfold w at hl
    constructor <;> linarith only [hl,huv i,ha,hw']
  have he : ∑ i, w i = (∑ i, v i) - (∑ i, u i) + d*(2*a) := by
    unfold w
    rw [sum_add_distrib,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hlt : D-2*a*((d:ℝ)+1) < (∑ i, v i) - (∑ i, u i) := by
    rw [he] at hb
    linarith only [hd,hb]
  intro i
  unfold shear
  linarith only [hg,huv i,mul_lt_mul_of_pos_left hlt hs]

theorem thin_cell_chain (ha : 0 ≤ a) (hs : 0 < s) (hd : 0 ≤ D)
    (hg : g ≤ s*(D-2*a*((d:ℝ)+1))-2*a) (ho : Occupation N x (2*D) L)
    (hf : ∀ i < N, ∀ t ∈ cell N i, dist (x i) (f t) ≤ a) :
    count N f ≤ L * chainLength (GapStep g) N (shear s ∘ x) := by
  obtain ⟨u,hu,⟨t,ht,hm⟩,he⟩ := count_attained N f
  obtain ⟨v,hv,hc,hcard⟩ := thin hd ho hu
  have hc' : Chain (GapStep g) (shear s ∘ x) v := by
    intro i hi j hj hij
    apply shear_gap ha hs hg (hc i hi j hj hij)
    intro r
    have hu' (k : ℕ) (hk : k ∈ v) : |x k r - f (t k) r| ≤ a := by
      rw [← Real.dist_eq]
      exact (dist_le_pi_dist _ _ r).trans (hf k (mem_range.mp (hu (hv hk))) _ (ht k (hv hk)))
    have h₁ := (abs_le.mp (hu' i hi)).2
    have h₂ := (abs_le.mp (hu' j hj)).1
    linarith only [h₁,h₂,hm _ (hv hi) _ (hv hj) hij r]
  rw [← he]
  exact hcard.trans (Nat.mul_le_mul_left _ (le_optimum (hv.trans hu) hc'))

#print axioms thin_cell_chain
end
end KiwiLean.P5d
