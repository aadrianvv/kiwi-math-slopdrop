import KiwiLean.R411.JetCompactness

/-! # Attainment of the top endpoint maximum on the frozen class -/
noncomputable section
namespace KiwiLean.R411.Collar
open Set Filter Spline
open scoped Topology

def Objective (n : ℕ) (F : ℝ → ℝ) := iteratedDeriv (n-1) F 0

def Maximizer (n : ℕ) (L b : ℝ) (F : ℝ → ℝ) :=
  Frozen n L b F ∧ ∀ G, Frozen n L b G → Objective n G ≤ Objective n F

variable {n : ℕ} {L b : ℝ} {F : ℝ → ℝ}

theorem frozen_zero (n : ℕ) (L b : ℝ) : Frozen n L b (fun _ => 0) := by
  refine ⟨⟨contDiff_const,fun _ _ => by norm_num,?_⟩,fun _ _ => by simp⟩
  intro x _ y _
  simp only [iteratedDeriv_const,ite_self,sub_zero,abs_zero]
  unfold sigma
  positivity

theorem frozen_subseq (hn : 0 < n) (hL : 2 ≤ L) (hb : b ∈ Icc 0 L)
    {G : ℕ → ℝ → ℝ} (hg : ∀ i, Frozen n L b (G i)) :
    ∃ (F : ℝ → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ Frozen n L b F ∧
      Tendsto (fun i => Objective n (G (φ i))) atTop (𝓝 (Objective n F)) := by
  have hp : 0 ≤ L := by linarith
  have hB (j : ℕ) (hj : j ≤ n-1) : ∃ a : ℝ, ∀ i, |iteratedDeriv j (G i) 0| ≤ a :=
    ⟨D n j,fun i => left_bound (by omega) hL (hg i).1⟩
  obtain ⟨H,φ,hφ,hh,he,ht⟩ := jet_compact hp (by unfold sigma; positivity : 0 < sigma n)
    (fun i => (hg i).1.1) hB (fun i => (hg i).1.2.2)
  refine ⟨H,φ,hφ,⟨⟨hh,?_,?_⟩,?_⟩,ht.point (left_mem_Icc.mpr hp)⟩
  · intro x hx
    exact le_of_tendsto (he.point hx).abs (Eventually.of_forall fun i => (hg (φ i)).1.2.1 x hx)
  · intro x hx y hy
    exact le_of_tendsto ((ht.point hx).sub (ht.point hy)).abs (Eventually.of_forall fun i =>
      (hg (φ i)).1.2.2 x hx y hy)
  · intro x hx
    exact tendsto_nhds_unique_of_eventuallyEq (ht.point (show x ∈ Icc 0 L from
      ⟨hx.1,hx.2.trans hb.2⟩)) (ht.point hb) (Eventually.of_forall fun i => (hg (φ i)).2 x hx)

theorem maximizer_exists (hn : 0 < n) (hL : 2 ≤ L) (hb : b ∈ Icc 0 L) :
    ∃ F, Maximizer n L b F := by
  let S := {v : ℝ | ∃ F, Frozen n L b F ∧ Objective n F = v}
  have hs : IsSeqCompact S := by
    intro x hx
    choose G hg he using hx
    obtain ⟨F,φ,hφ,hf,ht⟩ := frozen_subseq hn hL hb hg
    refine ⟨_,⟨F,hf,rfl⟩,φ,hφ,?_⟩
    simp_rw [he] at ht
    exact ht
  have hne : S.Nonempty := ⟨_,_,frozen_zero n L b,rfl⟩
  obtain ⟨_,⟨F,hf,rfl⟩,hm⟩ := hs.isCompact.exists_isMaxOn hne continuousOn_id
  exact ⟨F,hf,fun G hg => hm (show Objective n G ∈ S from ⟨G,hg,rfl⟩)⟩

theorem objective_le (hn : 0 < n) (hL : 2 ≤ L) (hf : Frozen n L b F) :
    Objective n F ≤ sigma n := by
  have hh := left_bound (show n-1 < n by omega) hL hf.1
  have he := D_step (show n-1 < n by omega)
  rw [Nat.sub_add_cancel hn,D_self_sigma hn,Nat.cast_sub hn,Nat.cast_one] at he
  have hd : D n (n-1) = sigma n := by
    apply mul_left_cancel₀ (show 2*((n:ℝ)-1)+1 ≠ 0 by
      have : (1:ℝ) ≤ n := by exact_mod_cast hn
      linarith)
    linarith only [he]
  rw [hd] at hh
  exact (le_abs_self _).trans hh

#print axioms maximizer_exists
#print axioms objective_le
end KiwiLean.R411.Collar
