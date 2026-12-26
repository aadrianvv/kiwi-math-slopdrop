import KiwiLean.R404.DriveExchangeStep

/-! Reduction of the same-field mixed law to one-cell replacements.
The chain may depend on the pair of meshes. Its length is bounded
at each fixed tolerance, and local errors are summed along the chain. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Seam
open GPSPlane.Cutoff.Moment.Banks GPSPlane.Cutoff.Moment.Banks.Exact RimRead

namespace Mosaic

local notation "crit" => siteLaw critical

variable {ι : Type} {n : ℕ} {D P Q : Rect} {c x y z : Site} {ω ν : Config} {b : Bool}

namespace Exchange
open ProbabilityTheory KiwiLean.R404.GPSRoom
variable {A B : Set Sheets} {a : Sheets}

open KiwiLean.R404.GPSRoom.Signals
variable {m : ℕ} {δ : ℝ} {M : Finset Signal}


variable {F : ι → Query} {d k : ℕ}

def input (F : ι → Query) (dp : 0 < d) (k n : ℕ) :=
  tables (odd (k*n)) ⁻¹' panel (odd (k*n)) (Mosaic.dilate dp ∘ F)

theorem input_price [Fintype ι] (F : ι → Query) (dp : 0 < d) (k n : ℕ) :
    independent.real (input F dp k n) = Exact.mass (Query.panel F (d*odd (k*n))) := by
  unfold input
  rw [(tables_preserving _).measureReal_preimage (panel_measurable _ _).nullMeasurableSet,
    price (by unfold odd;omega),dilate_panel]

def Interpolates (F : ι → Query) :=
  ∀ ε : ℝ, 0 < ε → ∃ d k N L : ℕ, ∃ dp : 0 < d, 0 < k ∧
    ∃ M : Finset Signal, Priced M ∧ ∀ n ≥ N, ∀ m ≥ N, ∃ l ≤ L, ∃ e ≤ ε,
      Chain M n m (input F dp k n) (input F dp k m) l e

theorem Interpolates.sparse [Fintype ι] (pay : Interpolates F) :
    Mosaic.Contact.Sparse (fun i => Exact.mass (Query.panel F i)) := by
  intro ε ep
  obtain ⟨d,k,N,L,dp,kp,M,h,ok⟩ := pay _ (half_pos ep)
  let δ := (ε/2)/((L:ℝ)+1)
  have p : 0 < δ := by unfold δ;positivity
  have sm : (L:ℝ)*δ ≤ ε/2 := by
    refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) p.le).trans_eq ?_
    exact mul_div_cancel₀ _ (by positivity)
  obtain ⟨T,s⟩ := h.stable p
  let v := independent.real (input F dp k (N+T))
  refine ⟨d,k,fun _ => v,v,dp,kp,tendsto_const_nhds,?_⟩
  filter_upwards [eventually_ge_atTop (N+T)] with n high
  obtain ⟨l,u,e,r,c⟩ := ok n (by omega) (N+T) (by omega)
  rw [← input_price F dp]
  exact (c.cost (s _ (by omega) _ (by omega)) p.le).trans ((add_le_add r
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr u) p.le).trans sm)).trans_eq (add_halves ε))

def Replacements :=
  ∀ {ι : Type} [Fintype ι] (F : ι → Query), Query.Free F → Interpolates F

theorem Replacements.average (pay : Replacements) : AveragePrices := by
  apply Query.generic_iff.mp
  intro ι _ F free
  have good (i) : Steady (F i).vote := by
    let f : Unit → ι := fun _ => i
    have inj : Function.Injective f := fun _ _ _ => Subsingleton.elim _ _
    apply Mosaic.Contact.single
    have eq : Query.panel (F ∘ f) = (F i).vote := by ext;simp [Query.panel,f]
    simpa only [eq] using (pay _ (free.restrict inj)).sparse
  obtain ⟨v,lim⟩ := (pay F free).sparse.limit (Query.panel_steady F good).slow
  exact ⟨v,lim.cesaro.congr fun n => by rw [div_eq_inv_mul];rfl⟩

#print axioms Replacements.average

end Exchange

end Mosaic

end
end KiwiLean.R404.Triangular.Drive
