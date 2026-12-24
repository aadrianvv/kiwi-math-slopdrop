module

public import KiwiLean.Wave4_3Bridge

@[expose] public section

namespace KiwiLean.Wave4_3.Bridge

def Host.Topological : Host → Prop
  | .leaf => True
  | .node n _ child => n ≠ 1 ∧ ∀ i, (child i).Topological

theorem hostStar_topological (n : ℕ) (hn : 1 < n) (h0 : 0 < n) :
    (hostStar n h0).Topological := by
  change n ≠ 1 ∧ ∀ _ : Fin n, Host.Topological .leaf
  exact ⟨hn.ne', fun _ => trivial⟩

theorem hostTwoStars_topological (n : ℕ) (hn : 1 < n) (h0 : 0 < n) :
    (hostTwoStars n h0).Topological := by
  change 2 ≠ 1 ∧ ∀ _ : Fin 2, (hostStar n h0).Topological
  exact ⟨by decide, fun _ => hostStar_topological n hn h0⟩

theorem topological_tail_upper (ε : ℝ) (hε : 0 < ε) :
    ∃ N ≥ 4, ∀ H : Host, H.Topological → N ≤ H.leaves → H.density ≤ 1/2+ε := by
  obtain ⟨N, hN, h⟩ := tail_upper ε hε
  exact ⟨N, hN, fun H _ hle => h H hle⟩

theorem topological_tail_lower (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ H : Host, H.Topological ∧ max 4 N ≤ H.leaves ∧ 1/2-ε < H.density := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max (max 4 N : ℝ) (3/(2*ε)))
  have hnN : max 4 N < n := by
    have hh := (le_max_left (max 4 N : ℝ) (3/(2*ε))).trans_lt hn
    exact_mod_cast hh
  have hn0 : 0 < n := by omega
  have hn1 : 1 < n := by
    have h4 : 4 ≤ max 4 N := le_max_left _ _
    omega
  let H := hostTwoStars n hn0
  have htop : H.Topological := hostTwoStars_topological n hn1 hn0
  have hN : max 4 N ≤ H.leaves := by
    simp only [H, hostTwoStars_leaves]
    omega
  have h4 : 4 ≤ H.leaves := (le_max_left _ _).trans hN
  refine ⟨H, htop, hN, (?_ : 1/2-ε < qProb H.withMass).trans_le (H.qProb_le_density h4)⟩
  rw [q_semantics]
  simp only [H, hostTwoStars_mass, twoStars_q]
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn0
  have hf : 3/(n:ℝ) < 2*ε := by
    apply (div_lt_iff₀ hn').mpr
    have he := (div_lt_iff₀ (show 0 < 2*ε by positivity)).mp
      ((le_max_right (max 4 N : ℝ) _).trans_lt hn)
    linarith
  have hpos : (0:ℝ) ≤ 2/(n:ℝ)^2 := by positivity
  linarith

theorem wave4_3_ranked_closure :
    (∀ ε : ℝ, 0 < ε → ∃ N ≥ 4, ∀ H : Host, H.Topological →
      N ≤ H.leaves → H.density ≤ 1/2+ε) ∧
    (∀ (N : ℕ) (ε : ℝ), 0 < ε → ∃ H : Host, H.Topological ∧
      max 4 N ≤ H.leaves ∧ 1/2-ε < H.density) :=
  ⟨topological_tail_upper, topological_tail_lower⟩

#print axioms hostTwoStars_topological
#print axioms topological_tail_upper
#print axioms topological_tail_lower
#print axioms wave4_3_ranked_closure

end KiwiLean.Wave4_3.Bridge
