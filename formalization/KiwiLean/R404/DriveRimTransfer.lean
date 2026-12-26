import KiwiLean.R404.DriveRimShift

/-! Uniform approximation by moving the first terminal inward on a
refined mesh. The panel still uses the entire common configuration,
and the second terminals stay on their original walls. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open Metric QuadLimit Boundary
namespace Rhombus
open Square

namespace ArcRead

open GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Seam
open GPSPlane.Cutoff.Moment.Banks GPSPlane.Cutoff.Moment.Banks.Exact RimRead

variable {k n : ℕ} {a b : ℤ} {P : Rect}

open KiwiLean.R404.GPSRoom KiwiLean.R404.GPSRoom.Signals
namespace Margin
variable {K : ℕ} {D Q : Rect} {c : Bool} {x : Site}

theorem shifted_geometry (h : Geometry D P Q) (sm : 2 < K) :
    Geometry (stretch D K) (Exact.move D P K 1) (stretch Q K) := by
  have eq : Exact.move D Q K 0 = stretch Q K := by simp [Exact.move,change,stretch]
  refine ⟨h.size.stretch (by omega),(move_inside h.src h.first h.size (j:=1) sm one_pos).inside,
    scale_inside h.last _,move_segment h.src _ sm,?_,disjoint_left.mpr ?_⟩
  · rw [← eq];exact move_segment h.dst _ (by omega)
  intro x a b
  have id (R : Rect) : stretch R 1 = R := by simp [stretch]
  have low := moved_gap h (j:=1) (k:=0) sm (n:=1) one_pos (x:=x) (y:=x)
    (by rwa [id]) (by rwa [id,eq])
  rw [latticeDist_self] at low
  omega

def inset (T : Query) (sm : 2 < K) : Query :=
  ⟨_,_,_,T.color,shifted_geometry T.geometry sm⟩

def Supported (S : Set Query) := ∀ K : ℕ, ∀ sm : 2 < K,
  PositivePrices ((fun T => (inset T sm).vote) '' S)

namespace Supported
variable {S : Set Query} (pay : Supported S)
include pay

theorem approx {ι : Type} [Fintype ι] (F : ι → Query) (mem : ∀ i, F i ∈ S)
    {ε : ℝ} (ep : 0 < ε) :
    ∃ (K : ℕ) (g : ℕ → ℝ) (v : ℝ), 0 < K ∧ Tendsto g atTop (𝓝 v) ∧
      ∀ᶠ n in atTop, |Exact.mass (Query.panel F (K*n))-g n| ≤ ε := by
  let δ := ε / (Fintype.card ι+1:ℝ)
  have dp : 0 < δ := by unfold δ;positivity
  have sm : Fintype.card ι * δ ≤ ε := by
    refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dp.le).trans_eq ?_
    exact mul_div_cancel₀ _ (by positivity)
  obtain ⟨K,big,ok⟩ := ((eventually_gt_atTop (2:ℕ)).and (eventually_all.mpr
    fun i => shift_price (F i).geometry (F i).color dp)).exists
  let G := fun i => inset (F i) big
  let J := Finset.univ.image fun i => (G i).vote
  have sub : ∀ A ∈ J, A ∈ (fun T => (inset T big).vote) '' S := by
    intro A m
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
    exact ⟨_,mem i,rfl⟩
  obtain ⟨L,hL⟩ := pay K big J sub
  have eq : common J = Query.panel G := by
    ext n ω
    simp only [common,J,Query.panel,mem_ofPred_eq,Finset.forall_mem_image,Finset.mem_univ,true_implies]
  rw [eq] at hL
  refine ⟨K,_,L,by omega,hL,?_⟩
  filter_upwards [eventually_all.mpr ok] with n cheap
  exact (Query.sum_cost F G _ _ cheap).trans sm

theorem steady (T : Query) (mem : T ∈ S) : Steady T.vote := by
  obtain ⟨D,P,Q,b,h⟩ := T
  have lim : ∃ v, Tendsto (fun n => Exact.mass (Exact.link D P Q b n)) atTop (𝓝 v) := by
    apply (h.slow b).sparse
    intro ε ep
    let F := fun _ : Unit => (⟨D,P,Q,b,h⟩ : Query)
    obtain ⟨K,g,v,kp,t,ok⟩ := pay.approx F (fun _ => mem) ep
    have eq : Query.panel F = event D P Q b := by ext;simp [Query.panel,F,Query.vote]
    rw [eq] at ok
    cases b
    · refine ⟨K,_,_,kp,t.const_sub 1,?_⟩
      filter_upwards [ok] with n hn
      change |Exact.mass (Exact.link D P Q false (K*n))ᶜ - g n| ≤ ε at hn
      rw [Exact.link,mass_compl (path_ms ..)] at hn
      unfold Exact.link
      rw [abs_le] at hn ⊢
      constructor <;> linarith
    exact ⟨K,g,v,kp,t,ok⟩
  obtain ⟨v,lv⟩ := lim
  have ok := h.steady lv
  cases b
  · exact ok.neg
  exact ok

theorem prices : PositivePrices (Query.vote '' S) := by
  intro F sub
  choose T mem eq using fun i : F => sub i.val i.property
  have same : common F = Query.panel T := by
    ext n ω
    simp only [common,Query.panel,mem_ofPred_eq,eq,Subtype.forall]
  rw [same]
  exact (Query.panel_steady T (fun i => pay.steady _ (mem i))).slow.sparse
    (fun _ ep => pay.approx T mem ep)

#print axioms prices
end Supported

end Margin

end ArcRead

end Rhombus

end
end KiwiLean.R404.Triangular.Drive
