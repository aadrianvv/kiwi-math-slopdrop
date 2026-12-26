import KiwiLean.R404.DriveArcRequest
import KiwiLean.R404.DriveArcNested
import KiwiLean.R404.DriveRootJoint

/-! A single critical field with many different arc endpoints and many
different interior networks. Joint signs are allowed and a full-rim
observation can be interleaved at any stage. -/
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

open KiwiLean.R404.GPSRoom.Signals
variable {x : Site}

def readings (k : ℕ) (b : ℤ) (x : Site) : Set Signal :=
  Set.range (Request.check (k:=k) (b:=b) (x:=x))

theorem reading_measurable {E : Signal} (mem : E ∈ readings k b x) (n) :
    MeasurableSet (E n) := by
  obtain ⟨J,rfl⟩ := mem
  exact J.measured n

theorem simultaneous (k : ℕ) (b : ℤ) (x : Site) : PositivePrices (readings k b x) := by
  intro F sub
  by_cases ne : F.Nonempty
  · have : Nonempty F := by obtain ⟨i,m⟩ := ne;exact ⟨⟨i,m⟩⟩
    have data (i : F) : ∃ J : Request k b x, J.check = i.val := sub i.val i.property
    choose J test using data
    obtain ⟨D,u,eq,dir,init⟩ := common_west (l:=fun i => lo k (J i).lower) (h:=hi k b)
      (fun i => (J i).span.height) (fun i => (J i).span.near.mono fun _ h => h.1)
    have paint (i : F) : ∃ (s : ℕ → ℝ) (t : ℝ), Tendsto s atTop (𝓝 t) ∧
        ∀ᶠ n in atTop, Painting (D n) ((J i).wire n) (s n) := by
      obtain ⟨s,t,lim,good⟩ := init i
      unfold Request.wire
      split
      · exact ⟨fun _ => 2*π,2*π,tendsto_const_nhds,
          good.mono fun _ p => Painting.initial _ p.tip⟩
      exact ⟨s,t,lim,good⟩
    obtain ⟨L,hL⟩ := Observer.joint_price (K:=fun i => (J i).area) (W:=fun i => (J i).wire)
      (fun i => (J i).target) eq dir paint (fun i => (J i).regular)
    refine ⟨L,hL.congr' ?_⟩
    filter_upwards [eventually_all.mpr fun i => (J i).same] with n ok
    apply congrArg (siteLaw critical).real
    ext ω
    simp only [mem_iInter,ok,test,common,mem_ofPred_eq,Subtype.forall]
  have empty (n) : common F n = univ := by ext;simp [common,Finset.not_nonempty_iff_eq_empty.mp ne]
  simp only [empty]
  exact ⟨_,tendsto_const_nhds⟩

theorem joint_patterns (E : ℕ → Signal) (mem : ∀ i, E i ∈ readings k b x)
    (n : ℕ) (u : Tape) :
    ∃ L, Tendsto (fun j => (siteLaw critical).real (answers E j ⁻¹' word n u)) atTop (𝓝 L) := by
  have eq (m) : common ∅ m = univ := by ext;simp [common]
  simpa only [eq,univ_inter] using signed_prices (simultaneous k b x) mem
    (fun i => reading_measurable (mem i)) n u ∅ (by simp)

#print axioms simultaneous
#print axioms joint_patterns

end ArcRead

end Rhombus

end
end KiwiLean.R404.Triangular.Drive
