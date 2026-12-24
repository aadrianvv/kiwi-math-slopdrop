import KiwiLean.R411.ContactTransfer

/-! # Sign counts and exact contacts for the dual kernel -/
noncomputable section
namespace KiwiLean.R411.Collar
open Set Filter

variable {L b l u : ℝ} {μ : StrongDual ℝ (Values L)} {F : ℝ → ℝ} {n m : ℕ}

def Limited (f : ℝ → ℝ) (L : ℝ) :=
  ∃ M : ℕ, ∀ a s : ℝ, |s| = 1 → ∀ m : ℕ,
    Signal (fun t => f t-a) s L m → m ≤ M

theorem kernel_limited (hL : 0 ≤ L) (h : Support n L b (Objective n F) μ u)
    (hf : Frozen n L b F) (hn : 2 ≤ n) : Limited (kernel n μ) L := by
  obtain ⟨M,hM⟩ := contact_bound hf.1.1.continuous L
  refine ⟨M+n,?_⟩
  intro a s hs m hm
  by_cases hi : m < n
  · omega
  have ht : Contacts F L s (m-n) := by
    apply transfer h hf hn hL hs
    intro ε hε
    have hh : Signal (fun t => kernel n μ t-a) s L (m-n+n) := by
      rwa [Nat.sub_add_cancel (by omega : n ≤ m)]
    obtain ⟨d,hp,hlen,hu,hd⟩ := hh.iterate ((kernel_continuous μ n).sub continuous_const) hε
    rw [fd_shift d (by intro h; simp [h] at hlen; omega)] at hd
    exact ⟨d,hp,hlen,hu,hd⟩
  have := hM s hs _ ht
  omega

theorem kernel_contacts (h : Support n L b (Objective n F) μ u) (hf : Frozen n L b F)
    (hn : 2 ≤ n) (hl : 0 ≤ l) (hr : ∃ ε > 0, ∀ t ∈ Icc l (l+ε), kernel n μ t = 0)
    (hs : Signal (kernel n μ) 1 l (m+1)) :
    Contacts F l ((-1:ℝ)^(n-1)) (n+m) := by
  obtain ⟨δ,hδ,hr⟩ := hr
  have hu : ∀ᶠ t in atBot, kernel n μ t = μ (entire L (n-1) 0) :=
    (eventually_le_atBot 0).mono fun _ ht => kernel_left h hf ht
  apply transfer h hf hn hl (by simp)
  intro ε hε
  obtain ⟨d,hp,hlen,hw,hd⟩ := hs.expand (kernel_continuous μ n) (lt_min hδ hε) hu
    (fun t ht => hr t ⟨ht.1,by linarith [ht.2,min_le_left δ ε]⟩) (n-1)
  rw [one_mul,show m+(n-1)+1 = n+m by omega] at hd
  exact ⟨d,hp,by omega,(lt_min_iff.mp hw).2,hd⟩

#print axioms kernel_contacts
#print axioms kernel_limited
end KiwiLean.R411.Collar
