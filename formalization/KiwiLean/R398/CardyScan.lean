import KiwiLean.R398.CardyReveal

/-!
# Adaptive finite crossing exploration

Each node reads one tile; the two branches can have different lengths.
The remaining domain is never queried. In particular the outcome is
stable under replacing all unqueried bits in that final domain.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Cardy

open KiwiLean.R404.Triangular Set Filter MeasureTheory Real Metric
open scoped Topology
noncomputable section

inductive Scan : Quad → Type where
  | done (Q : Quad) : Scan Q
  | ask {Q : Quad} (p : Site) (R : Bool → Quad) (step : ∀ c, Reveal Q (R c) p c)
      (rest : ∀ c, Scan (R c)) : Scan Q

namespace Scan

def final {Q : Quad} : Scan Q → Config → Quad
  | .done Q, _ => Q
  | .ask p _ _ rest, ω => (rest (ω p)).final ω

variable {Q : Quad} (S : Scan Q)

theorem subset (ω : Config) : (S.final ω).sites ⊆ Q.sites := by
  induction S with
  | done => exact Subset.rfl
  | ask p R step rest ih => exact (ih (ω p)).trans (step _).subset

theorem crossing (ω : Config) : ω ∈ Q.event ↔ ω ∈ (S.final ω).event := by
  induction S with
  | done => rfl
  | ask p R step rest ih => exact ((step _).preserve rfl).trans (ih (ω p))

theorem untouched (ω ν : Config)
    (same : ∀ x ∈ Q.sites, x ∉ (S.final ω).sites → ω x = ν x) :
    S.final ω = S.final ν := by
  induction S with
  | done => rfl
  | ask p R step rest ih =>
    have gone : p ∉ (rest (ω p) |>.final ω).sites :=
      fun h => (step _).remove ((rest (ω p)).subset ω h)
    have read := same p (step (ω p)).tile gone
    rw [final,final,← read]
    exact ih _ (fun x hx out => same x ((step _).subset hx) out)

theorem finite : (range S.final).Finite := by
  induction S with
  | done Q => exact (finite_singleton Q).subset (by rintro _ ⟨ω,rfl⟩;rfl)
  | ask p R step rest ih =>
    apply (finite_iUnion ih).subset
    rintro _ ⟨ω,rfl⟩
    exact mem_iUnion.mpr ⟨ω p,ω,rfl⟩

theorem fresh {E : Set Config} (outside : Fresh E Q.sites) (R : Quad)
    (inside : R.sites ⊆ Q.sites) :
    Fresh (E ∩ {ω | S.final ω = R}) R.sites := by
  intro ω ν he
  apply and_congr (outside ω ν fun x out => he x (mt (@inside x) out))
  constructor
  · intro eq
    change S.final ω = R at eq
    exact (S.untouched ω ν fun x _ out => he x (by rwa [← eq])).symm.trans eq
  · intro eq
    change S.final ν = R at eq
    exact (S.untouched ν ω fun x _ out => (he x (by rwa [← eq])).symm).symm.trans eq

end Scan

end
end KiwiLean.R398.Arm.Transform.Stop.Cardy
