import KiwiLean.R404.DriveBlockTouch
import KiwiLean.R404.RingRoughFreeMean

/-! For separately priced panels with disjoint open boards, convergence
in mean of the correlation defect yields an ordinary factorization
on the common critical field, without a gap between the boards. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Seam
open GPSPlane.Cutoff.Moment.Banks GPSPlane.Cutoff.Moment.Banks.Exact RimRead

namespace Disclosure

local notation "crit" => siteLaw critical

variable {ι : Type} {n : ℕ} {D P Q : Rect} {c x y z : Site} {ω ν : Config} {b : Bool}

variable {A : Set Config} {W : Site → Set Config}

open KiwiLean.R404.GPSRoom

variable {B : Set Config} {U : Set Site} {F : Finset Site}

namespace Circuit
open KiwiLean.R398 (flipColors measurable_flipColors criticalLaw_map_flip)
variable {r t : ℕ} {S V : Set Site}


open KiwiLean.R404.GPSRoom.Signals

theorem transfer_mean {f g : ℕ → ℝ} {L : ℝ} (close : Mean (fun n => |f n-g n|) 0)
    (lim : Tendsto g atTop (𝓝 L)) : Mean f L := by
  have avg : Mean g L := lim.cesaro.congr fun n => by rw [div_eq_inv_mul]; rfl
  have bound (n : ℕ) : |Exact.total f n / n - Exact.total g n / n| ≤
      Exact.total (fun i => |f i-g i|) n / n := by
    rw [← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    unfold Exact.total
    rw [← Finset.sum_sub_distrib]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs ..) (by positivity)
  rw [Mean,Metric.tendsto_nhds]
  intro ε p
  filter_upwards [Metric.tendsto_nhds.mp avg _ (half_pos p),
    Metric.tendsto_nhds.mp close _ (half_pos p)] with n a b
  rw [Real.dist_eq] at a ⊢
  rw [Real.dist_eq,sub_zero] at b
  have h := (bound n).trans_lt ((le_abs_self _).trans_lt b)
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add h a).trans_eq (add_halves ε))

variable {H G : Set Query} {F₁ F₂ : Finset Signal}

theorem paid (pay : PositivePrices (Query.vote '' H)) {T : Query} (h : T ∈ H) :
    Steady T.vote := by
  obtain ⟨L,conv⟩ := pay {T.vote} (by simp;exact ⟨_,h,rfl⟩)
  have eq : common {T.vote} = T.vote := by ext;simp [common]
  rw [eq] at conv
  exact T.voting ⟨L,conv.cesaro.congr (fun n => by rw [div_eq_inv_mul];rfl)⟩

theorem factor (off : ∀ T ∈ H, ∀ U ∈ G, Apart T.D U.D)
    (l : PositivePrices (Query.vote '' H)) (r : PositivePrices (Query.vote '' G))
    (sub₁ : ∀ E ∈ F₁, E ∈ Query.vote '' H) (sub₂ : ∀ E ∈ F₂, E ∈ Query.vote '' G) :
    ∃ a b, Tendsto (fun n => Exact.mass (common F₁ n)) atTop (𝓝 a) ∧
      Tendsto (fun n => Exact.mass (common F₂ n)) atTop (𝓝 b) ∧
      Tendsto (fun n => Exact.mass (common F₁ n ∩ common F₂ n)) atTop (𝓝 (a*b)) := by
  obtain ⟨a,p⟩ := l F₁ sub₁
  obtain ⟨b,q⟩ := r F₂ sub₂
  refine ⟨a,b,p,q,?_⟩
  choose T h u using fun i : F₁ => sub₁ i.val i.property
  choose U g v using fun i : F₂ => sub₂ i.val i.property
  have e : common F₁ = Query.panel T := by
    ext n ω
    simp only [common,Query.panel,mem_ofPred_eq,u,Subtype.forall]
  have f : common F₂ = Query.panel U := by
    ext n ω
    simp only [common,Query.panel,mem_ofPred_eq,v,Subtype.forall]
  rw [e] at p ⊢
  rw [f] at q ⊢
  apply ((Query.panel_steady T (fun i => paid l (h i))).both
    (Query.panel_steady U (fun j => paid r (g j)))).slow.limit
  exact transfer_mean (groups (J:=T) (G:=U) (fun i j => off _ (h i) _ (g j))) (p.mul q)

#print axioms factor

end Circuit

end Disclosure

end
end KiwiLean.R404.Triangular.Drive
