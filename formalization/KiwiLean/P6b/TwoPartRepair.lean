import KiwiLean.P6b.TwoPartBranch
import KiwiLean.P6b.ProbeRepair

/-! At saturating pressure only vertices with two missed colors may
remain outside the core. They were assigned to the large class, so the
small class keeps the very same integer size after their removal. -/
namespace KiwiLean.P6b.TwoPart
open KiwiLean.P6a Deletion Extremes Spread Fibers Finset Filter
open scoped Topology Classical
noncomputable section

variable {U : Type} [Fintype U] {J : U → Finset Bool} {z : U → ℝ} {g : U → Bool}
  {p t : ℝ}

abbrev Ordinary (J : U → Finset Bool) := {u : U // u ∉ holes J}

def strip {X Y : Type} (e : Y ⊕ U ≃ X) (J : U → Finset Bool) :
    (Y ⊕ Ordinary J) ⊕ ↥(holes J) ≃ X :=
  (Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr (Equiv.refl Y)
    ((Equiv.sumComm _ _).trans (Equiv.sumCompl (· ∈ holes J)))).trans e)

theorem holes_card (J : U → Finset Bool) : Fintype.card ↥(holes J) = (holes J).card :=
  Fintype.card_coe _

theorem Pressure.ordinary (h : Pressure p J z g t) (u : Ordinary J) :
    J u.val = {g u.val} ∧ missed p J u.val = branchMass 1 p true (g u.val) := by
  rcases h.split u.val with hh|⟨he,_⟩
  · exact hh
  · exact False.elim (u.property (mem_filter.mpr ⟨mem_univ _,he⟩))

theorem Pressure.isolate (h : Pressure p J z g t) (u : ↥(holes J)) :
    J u.val = univ ∧ g u.val = false ∧ missed p J u.val = 1 := by
  rcases h.split u.val with ⟨hh,_⟩|he
  · have hc := congrArg Finset.card (hh.symm.trans (mem_filter.mp u.property).2)
    simp at hc
  · exact he

theorem Pressure.strip_label (h : Pressure p J z g t) {X Y : Type}
    (e : Y ⊕ U ≃ X) (c : X → Bool) (a : ↥(holes J)) :
    placed e c g (returned (strip e J) a) = false := by
  change placed e c g (returned e a.val) = false
  rw [placed_right]
  exact (h.isolate a).2.1

theorem Pressure.strip_size (h : Pressure p J z g t) {X Y : Type}
    [Fintype X] [Fintype Y] (e : Y ⊕ U ≃ X) (c : X → Bool) :
    baseSize (strip e J) (placed e c g) true = restore g (baseSize e c) true := by
  rw [← placed_size e c g, split_size (strip e J) _ (fun _ ↦ false) (h.strip_label e c)]
  simp [restore,assigned]

variable {ρ σ δ : ℝ} {H : ℝ → ℝ}
  {V W : ℕ → Type} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
  {G : ∀ j, SimpleGraph (V j)} [∀ j, DecidableRel (G j).Adj] {c : ∀ j, V j → Bool}

theorem Pressure.repair (a : Pressure p J z g t)
    (h : Near 1 H p true ρ σ G c) (e : ∀ j, W j ⊕ U ≃ V j)
    (he : (holes J).card * smallMass 1 p = (largeMass 1 p-smallMass 1 p)*t)
    (hδ : 0 < δ)
    (hc : ∀ᶠ j in atTop, ∀ w, ((crossMiss (G j) (c j) (baseMap (e j) w)).card:ℝ) ≤
      (δ/2)*Fintype.card (V j))
    (hz : ∀ u, Tendsto (fun j ↦ nonadjFrac (G j) (returned (e j) u))
      atTop (𝓝 (z u)))
    (hm : ∀ u, ∀ i ∈ J u, Tendsto (fun j ↦ neighborMass (G j) (c j)
      (returned (e j) u) i) atTop (𝓝 0)) :
    (∀ᶠ j in atTop, ∀ w, ((crossMiss (G j) (placed (e j) (c j) g)
      (baseMap (strip (e j) J) w)).card:ℝ) ≤ δ*Fintype.card (V j)) ∧
    ∀ u : ↥(holes J), Tendsto (fun j ↦ nonadjFrac (G j)
      (returned (strip (e j) J) u)) atTop (𝓝 1) := by
  have hx : ∀ᶠ j in atTop, ∀ u : Ordinary J,
      ((outsideMiss (G j) (c j) (returned (e j) u.val) (g u.val)).card:ℝ) /
        Fintype.card (V j) < δ/2 := by
    refine eventually_all.mpr fun u ↦ ?_
    obtain ⟨hj,hs⟩ := a.ordinary u
    have hg : g u.val ∈ J u.val := by rw [hj]; exact mem_singleton_self _
    have ht := ((hz u.val).add (hm u.val _ hg)).sub (h.hm (g u.val))
    rw [add_zero,a.strict he u.val,hs,sub_self] at ht
    simpa only [outsideMiss_eq] using ht.eventually_lt_const (half_pos hδ)
  constructor
  · filter_upwards [hc,hx,h.hn.eventually (eventually_gt_atTop 0),
      (h.hn.const_div_atTop (Fintype.card U:ℝ)).eventually_lt_const (half_pos hδ)]
      with j h₁ h₂ hn h₃
    intro w
    let x := baseMap (strip (e j) J) w
    let d := placed (e j) (c j) g
    have ho : ((outsideMiss (G j) (c j) x (d x)).card:ℝ) ≤ (δ/2)*Fintype.card (V j) := by
      rcases w with v|u
      · change ((outsideMiss _ _ (baseMap (e j) v)
          (placed _ _ _ (baseMap (e j) v))).card:ℝ) ≤ _
        rw [placed_left]
        exact h₁ v
      · change ((outsideMiss _ _ (returned (e j) u.val)
          (placed _ _ _ (returned (e j) u.val))).card:ℝ) ≤ _
        rw [placed_right]
        exact ((div_lt_iff₀ hn).mp (h₂ u)).le
    have hh : ((crossMiss (G j) d x).card:ℝ) ≤
        ((outsideMiss (G j) (c j) x (d x)).card:ℝ) + Fintype.card U := by
      exact_mod_cast (relabel_crossMiss (G j) (c j) d x).trans
        (Nat.add_le_add_left (placed_moves (e j) (c j) g) _)
    change ((crossMiss (G j) d x).card:ℝ) ≤ _
    linarith only [hh,ho,(div_lt_iff₀ hn).mp h₃]
  · intro u
    have hu := hz u.val
    rw [a.strict he u.val,(a.isolate u).2.2] at hu
    exact hu

#print axioms Pressure.strip_size
#print axioms Pressure.repair
end
end KiwiLean.P6b.TwoPart
