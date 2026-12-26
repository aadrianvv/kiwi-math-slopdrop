import KiwiLean.R404.DriveArcContinuation

/-! Recursive readings of the same coloring. The next test takes
place in the actual retained component. Its limiting cost multiplies
the first one whenever the latter only uses exterior information. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open Metric
namespace Shadow
local notation "crit" => siteLaw critical

variable {V W B : Set Site} {ω ν : Config}

variable {g : ℕ → Set Site → Config → ℝ} {a L e : ℝ} {f : Config → ℝ}

variable {h : ℕ → Set Site → Config → ℝ} {Y : ℕ → Set Site → Set Site}

def descend (Y : ℕ → Set Site → Set Site) (h g : ℕ → Set Site → Config → ℝ)
    (n : ℕ) (V : Set Site) (ω : Config) :=
  h n V ω * g n (region V (Y n V) ω) ω

theorem Continuation.descend (first : Continuation h a) (next : Continuation g L)
    (sep : ∀ n V, Domain V → Disjoint V (Y n V))
    (ext : ∀ n V, Domain V → Exterior V (Y n V) (h n V)) :
    Continuation (Shadow.descend Y h g) (a*L) := by
  refine ⟨?_,fun n B ω => unit_mul (first.unit n B ω) (next.unit n _ ω),
    unit_mul first.bound next.bound,?_⟩
  · intro n V ω ν he
    unfold Shadow.descend
    rw [first.read n V ω ν he,region_local (W:=Y n V) ω ν he,
      next.read n _ ω ν fun x m => he x (inside _ _ _ m)]
  intro ε ep
  obtain ⟨A,u⟩ := first.uniform _ (half_pos ep)
  obtain ⟨B,v⟩ := next.cost (half_pos ep)
  refine ⟨max A B,?_⟩
  intro n late V d big
  obtain ⟨l,m⟩ := max_le_iff.mp late
  obtain ⟨r,s⟩ := max_le_iff.mp big
  have cmp := v n m V _ d s (sep n V d) _ (ext n V d) (first.unit n V)
  apply (dist_triangle _ ((∫ ω, h n V ω ∂crit) * L) _).trans_lt
  refine (add_lt_add_of_le_of_lt cmp ?_).trans_eq (add_halves ε)
  rw [Real.dist_eq,← sub_mul,abs_mul,abs_of_nonneg next.bound.1]
  apply (mul_le_of_le_one_right (abs_nonneg _) next.bound.2).trans_lt
  rw [← Real.dist_eq]
  exact u n l V d r

theorem Continuation.limit (law : Continuation g L) {U : ℕ → Set Site}
    (dom : ∀ n, Domain (U n)) (large : Tendsto (fun n => radius (U n)) atTop atTop) :
    Tendsto (fun n => ∫ ω, g n (U n) ω ∂crit) atTop (𝓝 L) := by
  apply Metric.tendsto_nhds.mpr
  intro e ep
  obtain ⟨A,h⟩ := law.uniform _ ep
  filter_upwards [large.eventually (eventually_ge_atTop A),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop A)] with n r late
  exact h n late _ (dom n) r

#print axioms Continuation.descend
#print axioms Continuation.limit

end Shadow

end
end KiwiLean.R404.Triangular.Drive
