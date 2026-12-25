import KiwiLean.R404.Dec25CorridorCanonicalRectangle

/-! A predetermined shrinking bracket. The two fixed domains in slot i
are the original axial parallelogram homothetically contracted or dilated
about c. Their factors are in (0,2), so the scaled diameter cutoff g/8
always fits the Cartesian gap budget g/4. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Filter Set
open scoped Topology

def roomMargin (i:ℕ):ℝ:=1/8*(1/2:ℝ)^i
def roomFactor (j:Bool)(i:ℕ):ℝ:=if j then 1+2*roomMargin i else 1-2*roomMargin i

theorem roomMargin_spec (i:ℕ):0<roomMargin i ∧ roomMargin i<1/2:=by
  constructor
  · dsimp [roomMargin];positivity
  have bound:(1/2:ℝ)^i≤1:=pow_le_one₀ (by norm_num) (by norm_num)
  dsimp only [roomMargin];linarith
theorem roomFactor_spec (j:Bool)(i:ℕ):0<roomFactor j i ∧ roomFactor j i<2:=by
  obtain ⟨p,h⟩:=roomMargin_spec i
  cases j
  · change 0<1-2*roomMargin i ∧ 1-2*roomMargin i<2
    constructor <;> linarith
  · change 0<1+2*roomMargin i ∧ 1+2*roomMargin i<2
    constructor <;> linarith

theorem roomFactor_tends (j:Bool):Tendsto (roomFactor j) atTop (𝓝 1):=by
  have power:Tendsto (fun n:ℕ=>(1/2:ℝ)^n) atTop (𝓝 0):=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have mar:Tendsto (fun n:ℕ=>roomMargin n) atTop (𝓝 0):=by
    change Tendsto (fun n:ℕ=>(1/8:ℝ)*(1/2:ℝ)^n) atTop (𝓝 0)
    simpa only [mul_zero] using power.const_mul (1/8:ℝ)
  have twice:=mar.const_mul 2
  cases j
  · change Tendsto (fun n:ℕ=>(1:ℝ)-2*roomMargin n) atTop (𝓝 1)
    simpa only [mul_zero,sub_zero] using (tendsto_const_nhds (x:=(1:ℝ))).sub twice
  · change Tendsto (fun n:ℕ=>(1:ℝ)+2*roomMargin n) atTop (𝓝 1)
    simpa only [mul_zero,add_zero] using (tendsto_const_nhds (x:=(1:ℝ))).add twice

theorem fixed_room_fit (R:ℕ→ℝ)(rp:∀n,0 < R n)(inf:Tendsto R atTop atTop)
    (D:ℕ→Rect)(c a b:ℝ×ℝ)(kernel:aboutKernel c a b)(axis:PortLimit R D a b)
    (V:Bool→ℕ→ℕ→Set Site)(f:∀i n,(V false i n).Finite)
    (enc:∀j i,∀ᶠ n in atTop,axialAt (R n) ⁻¹' aboutRect c a b (roomFactor j i) ⊆ V j i n)
    (wall:∀i (ε:ℝ),0<ε→∀ᶠ n in atTop,∀w∈domainDual (V false i n) (R n),
      ∃z∈frontier (nativeAxes ⁻¹' aboutRect c a b (roomFactor false i)),dist w z<ε):
    ∀i,∀ᶠ n in atTop,V false i n⊆(D n).sites ∧ (D n).sites ⊆ V true i n:=
  fun i=>finite_rectangle_brackets R rp inf D c a b kernel axis (roomMargin_spec i).1
     (roomMargin_spec i).2 (V false i) (V true i) (f i) (enc false i) (enc true i) (wall i)

#print axioms roomFactor_tends
#print axioms fixed_room_fit
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end

