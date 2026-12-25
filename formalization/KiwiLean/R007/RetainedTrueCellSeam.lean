import KiwiLean.R007.PhysicalCellExcursion
import KiwiLean.R007.PhysicalPacketLocalLaw
import KiwiLean.P4a.WindowGrid
/-! Genuine one-cell interpolation supremum under any nonnegative wall
on the full *physical* process. Tail cost is relative to that very wall,
without conditional independence or a loss depending on its length. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal KiwiLean.R007.BlockApprox
open scoped ENNReal NNReal Topology

theorem retained_true_cell_seam {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    {J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P}(law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P):
    ∃C:ℝ,0≤C ∧ ∀k:ℕ,∀pk:0<k,
    let f:=fun y:ℝ=>(k/2:ℝ) • defectLoad k pk ((k:ℝ)+y)
    ∃B:ℝ→Ω→ℝ,(∀t,Measurable (B t)) ∧ (∀w,Continuous (fun y=>B y w)) ∧
       (∀t,⇑(J (f t))=ᵐ[P] B t) ∧
    ∀{ι:Type}[Countable ι]{T:ℝ}(t h:ι→ℝ)(_T₁:1≤T)(_Tend:log ((k:ℝ)+1)≤T)
      (_time:∀i,t i∈Icc 0 T)(_levels:∀i,0≤h i)
      (b:ℝ)(q:ℕ),0<b→b<1→b^2=(2:ℝ)^(-(1:ℝ))→2*b^q<1→∀c:ℝ,0<c→
    let A:={z|∀i,J (physicalLoad T (t i)) z≤h i}
    (P.restrict A).real {z|∃y∈Icc (0:ℝ) 1,c/(1-b)<abs (B y z)}≤
        P.real A*C*sqrt ((3*KiwiLean.P4b.Dyadic.moment q/(1-2*b^q))/c^q):=by
  obtain ⟨C,c0,S⟩:=physical_local_mark_price law
  refine ⟨C,c0,?_⟩;intro k pk f
  obtain ⟨B,meas,cont,modi,tail⟩:=physical_cell_excursion J law k pk
  refine ⟨B,meas,cont,modi,?_⟩
  intro ι _ T t h T₁ fin times levels b q bp b1 bs bq c cp A
  let u:=fun j:ℚ=>(k/2:ℝ) • rawDefect k ((k:ℝ)+grid 1 j)
  let hu:=fun j:ℚ=>(rawDefect_mem k pk ((k:ℝ)+grid 1 j)).const_smul (k/2:ℝ)
  have um(j:ℚ):Measurable (u j):=measurable_const.smul (rawDefect_meas _ _)
  have sup(j:ℚ)(x:ℝ)(out:x∉Ioc (k:ℝ) ((k:ℝ)+(1:ℕ))):u j x=0:=by
    change (k/2:ℝ)*((KiwiLean.R007.BlockFourier.physicalCell k).indicator _ x)=0
    rw [indicator_of_notMem (show x∉KiwiLean.R007.BlockFourier.physicalCell k by simpa only [KiwiLean.R007.BlockFourier.physicalCell,Nat.cast_one] using out),mul_zero]
  let E:={w:Ω|∃y∈Icc (0:ℝ) 1,c/(1-b)<abs (B y w)}
  let F:=fun v:ℚ→ℝ=>∃j:ℚ,c/(1-b)<abs (v j)
  have fm:MeasurableSet {v|F v}:=by
    simp only [F,ofPred_exists];apply MeasurableSet.iUnion;intro j
    exact measurableSet_lt measurable_const (show Measurable (fun v:ℚ→ℝ=>abs (v j)) by fun_prop)
  let X:={w:Ω|F (fun j=>J ((hu j).toLp (u j)) w)}
  have same:X=ᵐ[P] E:=by
    filter_upwards [ae_all_iff.mpr (fun j:ℚ=>modi (grid 1 j))] with z eq
    apply propext
    change (∃j:ℚ,c/(1-b)<abs (J (f (grid 1 j)) z))↔∃y∈Icc (0:ℝ) 1,c/(1-b)<abs (B y z)
    constructor
    · rintro ⟨j,hj⟩;exact ⟨_,grid_mem zero_le_one j,(eq j) ▸ hj⟩
    · rintro ⟨y,hy,bad⟩;by_contra! h
      have hh:∀j:ℚ,abs (B (grid 1 j) z)-c/(1-b)≤0:=fun j=>sub_nonpos.mpr ((eq j) ▸ h j)
      exact bad.not_ge (sub_nonpos.mp (((grid_test zero_le_one
        (Y:=fun y=>abs (B y z)-c/(1-b)) ((cont z).abs.sub continuous_const)).mp hh) y hy))
  have raw:=S t h pk (show 1≤k by omega) T₁ (by simpa only [Nat.cast_one] using fin)
    times levels u um hu sup {v|F v} fm
  change (P.restrict A).real X≤P.real A*C*sqrt (P.real X) at raw
  rw [measureReal_congr (ae_restrict_of_ae same),measureReal_congr same] at raw
  exact raw.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (tail b q bp b1 bs bq c cp)) (mul_nonneg measureReal_nonneg c0))
#print axioms retained_true_cell_seam
end KiwiLean.R007.Gaussian
