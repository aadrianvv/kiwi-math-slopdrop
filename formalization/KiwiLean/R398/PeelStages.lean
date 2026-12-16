import KiwiLean.R398.PeelPlan

/-!
# Finite running time and history freshness

The position at a fixed level is determined by the configuration
on those sites no longer in its domain. In particular these positions
can themselves label history cells. The absorbing cutoff is reached
by the initial number of sites, even for arbitrarily adaptive rounds.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Plan

open KiwiLean.R404.Triangular Set Filter MeasureTheory Metric Real Cardy
open scoped Topology
noncomputable section

variable {U : Set Site} {ε K A M b : ℝ} (P : Plan U ε K A M b)

def stage : ℕ → Config → P.pos
  | 0,_ => P.first
  | j+1,ω => (P.rule (stage j ω)).dest ω

theorem step (j : ℕ) (ω : Config) : P.stage (j+1) ω = (P.rule (P.stage j ω)).dest ω := rfl

theorem valid (dom : Domain U) (j : ℕ) (ω : Config) :
    Valid U ω (P.view (P.stage j ω)).sites (P.view (P.stage j ω)).white := by
  induction j with
  | zero =>
    rw [stage,P.sites,P.exterior]
    exact valid_initial dom ω
  | succ j ih => exact (P.rule _).valid ih

theorem inside (j : ℕ) (ω : Config) : (P.view (P.stage j ω)).sites ⊆ U := by
  induction j with
  | zero => rw [stage,P.sites]
  | succ j ih => exact ((P.rule _).subset ω).trans ih

theorem untouched (j : ℕ) (ω ν : Config)
    (same : ∀ x ∈ U, x ∉ (P.view (P.stage j ω)).sites → ω x = ν x) :
    P.stage j ω = P.stage j ν := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have prev := ih (fun x hx out => same x hx (fun h => out ((P.rule _).subset ω h)))
    rw [step,step,← prev]
    exact (P.rule _).untouched ω ν fun x hx out => same x (P.inside j ω hx) out

theorem locality (j : ℕ) (ω ν : Config) (same : ∀ x ∈ U, ω x = ν x) :
    P.stage j ω = P.stage j ν := P.untouched j ω ν fun x hx _ => same x hx

theorem fresh (j : ℕ) (i : P.pos) :
    Fresh {ω | P.stage j ω = i} (P.view i).sites := by
  intro ω ν he
  constructor
  · intro eq
    change P.stage j ω = i at eq
    exact (P.untouched j ω ν fun x _ out => he x (by rwa [← eq])).symm.trans eq
  · intro eq
    change P.stage j ν = i at eq
    exact (P.untouched j ν ω fun x _ out => (he x (by rwa [← eq])).symm).symm.trans eq

theorem progress (fin : U.Finite) (j : ℕ) (ω : Config) :
    Cut U (P.view (P.stage j ω)) ε M b ∧ P.stage (j+1) ω = P.stage j ω ∨
    (P.view (P.stage j ω)).sites.ncard + j ≤ U.ncard := by
  induction j with
  | zero => exact Or.inr (by rw [stage,P.sites,Nat.add_zero])
  | succ j ih =>
    rcases ih with ⟨cut,eq⟩|le
    · exact Or.inl ⟨by rwa [eq],by rw [step,eq];exact eq⟩
    · rcases (P.rule (P.stage j ω)).progress ω with ⟨cut,eq⟩|red
      · change P.stage (j+1) ω = P.stage j ω at eq
        exact Or.inl ⟨cut,by rw [step,eq];exact eq⟩
      · have lt := ncard_lt_ncard red (fin.subset (P.inside j ω))
        rw [step]
        exact Or.inr (by omega)

theorem cut (fin : U.Finite) (ω : Config) :
    Cut U (P.view (P.stage U.ncard ω)) ε M b := by
  rcases P.progress fin U.ncard ω with ⟨c,_⟩|le
  · exact c
  · have pos := ncard_pos (fin.subset (P.inside U.ncard ω)) |>.mpr
      (show (P.view (P.stage U.ncard ω)).sites.Nonempty from ⟨0,(P.sound _).zero⟩)
    omega

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.Plan
