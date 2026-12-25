import KiwiLean.R404.Dec25CorridorDiscreteStar
import KiwiLean.R404.Dec25CorridorFullDualBoundary
import Mathlib.Topology.MetricSpace.Thickening

/-! Any finite canonical digital room enclosing all sites of a fixed
leaf and having dual sides near its boundary is squeezed inside every
outward homothetic copy. Inner occupancy is the *enclosing* condition;
no convergence of the filled domains is assumed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open Corridor Set Metric Filter
open scoped Topology

private theorem between_open_axis {R l h:ℝ}(p:0<R){a z b:ℤ}
    (la:l<(a:ℝ)/R)(ah:(a:ℝ)/R<h)(lb:l<(b:ℝ)/R)(bh:(b:ℝ)/R<h)
    (lo:min a b≤z)(hi:z≤max a b) : l<(z:ℝ)/R ∧ (z:ℝ)/R<h := by
  have monotone {x y:ℤ}(xy:x≤y):(x:ℝ)/R≤(y:ℝ)/R:=
    div_le_div_of_nonneg_right (by exact_mod_cast xy) p.le
  exact ⟨(min_le_iff.mp lo).elim (fun h=>la.trans_le (monotone h)) (fun h=>lb.trans_le (monotone h)),
    (le_max_iff.mp hi).elim (fun h=>(monotone h).trans_lt ah) (fun h=>(monotone h).trans_lt bh)⟩

private theorem physical_buffer {I:Type*}[Finite I] (a b:I→ℝ×ℝ) (c:ℝ×ℝ)
    (core:∀i,aboutKernel c (a i) (b i)){τ:ℝ}(tp:0<τ) :
    ∃σ:ℝ,0<σ ∧ thickening σ (frontier (nativeAxes ⁻¹' rectUnion a b)) ⊆
      nativeAxes ⁻¹' aboutUnion c a b (1+τ) := by
  let box:I→Set (ℝ×ℝ):=fun i=>Icc (a i).1 (b i).1 ×ˢ Icc (a i).2 (b i).2
  let K:=nativeAxes ⁻¹' (⋃ i,box i)
  have comp:IsCompact K:=nativeAxes.isCompact_preimage.mpr (isCompact_iUnion (fun _=>isCompact_Icc.prod isCompact_Icc))
  have sub:rectUnion a b⊆⋃i,box i:=by
    rintro z hz
    obtain ⟨i,⟨l,r⟩,s,t⟩:=mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨i,⟨l.le,r.le⟩,s.le,t.le⟩
  have incl:frontier (nativeAxes ⁻¹' rectUnion a b) ⊆ K:=
    frontier_subset_closure.trans (closure_minimal (preimage_mono sub) comp.isClosed)
  have wide:K⊆ nativeAxes ⁻¹' aboutUnion c a b (1+τ):=by
    intro z hz
    obtain ⟨i,x,y⟩:=mem_iUnion.mp hz
    obtain ⟨l,h,s,t⟩:=core i
    apply mem_iUnion.mpr
    refine ⟨i,⟨?_,?_⟩,?_,?_⟩
    · change c.1+(1+τ)*((a i).1-c.1)<(nativeAxes z).1
      nlinarith only [x.1,mul_neg_of_pos_of_neg tp (sub_neg.mpr l)]
    · change (nativeAxes z).1<c.1+(1+τ)*((b i).1-c.1)
      nlinarith only [x.2,mul_pos tp (sub_pos.mpr h)]
    · change c.2+(1+τ)*((a i).2-c.2)<(nativeAxes z).2
      nlinarith only [y.1,mul_neg_of_pos_of_neg tp (sub_neg.mpr s)]
    · change (nativeAxes z).2<c.2+(1+τ)*((b i).2-c.2)
      nlinarith only [y.2,mul_pos tp (sub_pos.mpr t)]
  have op:IsOpen (nativeAxes ⁻¹' aboutUnion c a b (1+τ)):=
    nativeAxes.continuous.isOpen_preimage _ (isOpen_iUnion (fun _=>isOpen_Ioo.prod isOpen_Ioo))
  obtain ⟨σ,pos,buff⟩:=comp.exists_thickening_subset_open op wide
  exact ⟨σ,pos,(thickening_subset_of_subset σ incl).trans buff⟩

private theorem outer_kernel {I:Type*}[Finite I](a b:I→ℝ×ℝ)(c:ℝ×ℝ)
    (core:∀i,aboutKernel c (a i) (b i))(R:ℕ→ℝ)(rp:∀n,0<R n)(large:Tendsto R atTop atTop)
    {τ:ℝ}(tp:0<τ): ∀ᶠ n in atTop,
    downTo (axialFloor (R n) c) (axialAt (R n) ⁻¹' aboutUnion c a b (1+τ)):=by
  have inR(i:I):c∈aboutRect c (a i) (b i) (1+τ):=by
    obtain ⟨l,h,s,t⟩:=core i
    have pos:0<1+τ:=by linarith
    change (_<c.1 ∧ c.1<_) ∧ (_<c.2 ∧ c.2<_)
    exact ⟨⟨by linarith only [mul_neg_of_pos_of_neg pos (sub_neg.mpr l)],
      by linarith only [mul_pos pos (sub_pos.mpr h)]⟩,
      by linarith only [mul_neg_of_pos_of_neg pos (sub_neg.mpr s)],
      by linarith only [mul_pos pos (sub_pos.mpr t)]⟩
  have each(i:I):∀ᶠ n in atTop,axialAt (R n) (axialFloor (R n) c)∈aboutRect c (a i) (b i) (1+τ):=
    (axialFloor_tendsto R rp large c).eventually ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds (inR i))
  filter_upwards [Filter.eventually_all.mpr each] with n ca
  intro v hv z bz
  obtain ⟨i,x,y⟩:=mem_iUnion.mp hv
  obtain ⟨x0,y0⟩:=ca i
  exact mem_iUnion.mpr ⟨i,between_open_axis (rp n) x0.1 x0.2 x.1 x.2 bz.1 bz.2.1,
    between_open_axis (rp n) y0.1 y0.2 y.1 y.2 bz.2.2.1 bz.2.2.2⟩

def domainDual (D:Set Site)(R:ℝ):Set Plane :=
  {z|∃x y:Site,x∈D ∧ y∉D ∧ adjacent x y ∧ z∈tile R x ∧ z∈tile R y}

theorem canonical_domain_sandwich {I:Type*}[Finite I](a b:I→ℝ×ℝ)(c:ℝ×ℝ)
    (core:∀i,aboutKernel c (a i) (b i))(R:ℕ→ℝ)(rp:∀n,0<R n)(large:Tendsto R atTop atTop)
    (D:ℕ→Set Site)(fd:∀n,(D n).Finite)
    (encl:∀ᶠ n in atTop,axialAt (R n) ⁻¹' rectUnion a b⊆D n)
    (bd:∀ε:ℝ,0<ε→∀ᶠ n in atTop,∀w∈domainDual (D n) (R n),
      ∃z∈frontier (nativeAxes ⁻¹' rectUnion a b),dist w z<ε) {τ:ℝ}(tp:0<τ) :
    ∀ᶠ n in atTop,axialAt (R n) ⁻¹' rectUnion a b⊆D n ∧
        D n⊆axialAt (R n) ⁻¹' aboutUnion c a b (1+τ) := by
  obtain ⟨σ,pos,safe⟩:=physical_buffer a b c core tp
  have inv:Tendsto (fun n=>(R n)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp large
  have small:∀ᶠ n in atTop,(2/3:ℝ)*(R n)⁻¹<σ/2:=by
    exact (inv.const_mul (2/3:ℝ)).eventually_lt_const (show (2/3:ℝ)*0<σ/2 by rw [mul_zero];positivity)
  filter_upwards [encl,bd (σ/2) (by positivity),small,outer_kernel a b c core R rp large tp] with n inc near mesh down
  refine ⟨inc,boundary_suffices_for_outer (fd n) down ?_⟩
  rintro x xin ⟨y,yout,step⟩
  obtain ⟨w,wx,wy⟩:=meeting_of_adjacent (rp n) step
  obtain ⟨z,zf,distw⟩:=near w ⟨x,y,xin,yout,step,wx,wy⟩
  have zoom:dist w (scaled (R n) x)<σ/2:=(dist_to_equilateralVoronoi_center_le (rp n) wx).trans_lt mesh
  have d:dist (scaled (R n) x) z<σ:=by linarith only [dist_triangle_left (scaled (R n) x) z w,zoom,distw,dist_comm w z]
  have ok:=safe (mem_thickening_iff.mpr ⟨z,zf,d⟩)
  change nativeAxes (scaled (R n) x)∈aboutUnion c a b (1+τ) at ok
  rw [axes_scaled] at ok
  exact ok

#print axioms canonical_domain_sandwich
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end

