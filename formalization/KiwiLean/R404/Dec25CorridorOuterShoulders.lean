import KiwiLean.R404.Dec25CorridorWholePaint
import KiwiLean.R404.Dec25CorridorRoundedCenters
import KiwiLean.R404.Dec25CorridorSeamTree

/-! A genuinely moving annulus cannot clip a paint patch in a thin strip
after a nonresonant outer scale is fixed.  There is uniform *positive*
clearance, simultaneously for all marked pairs, including the lattice
layers used for exterior shoulders.  The side (inside versus outside)
is decided by the limiting distance, not chosen anew at every mesh. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open Set Filter
open scoped Topology

theorem finite_gap {I:Type*}[Finite I] (v:I→ℝ) (good:∀i,0<v i):
    ∃ b:ℝ,0<b ∧ ∀i,3*b<v i :=by
  let f(n:ℕ):ℝ:=1/((n:ℝ)+1)
  have lim:Tendsto f atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have E:∀ᶠ n in atTop,∀i,f n<v i/3:=Filter.eventually_all.mpr
    (fun i=>lim.eventually_lt_const (div_pos (good i) (by norm_num)))
  obtain ⟨n,h⟩:=E.exists
  exact ⟨f n,by dsimp only [f];positivity,fun i=>by linarith only [h i]⟩

theorem physical_floor_ratio (R:ℕ→ℝ)(rp:∀n,0<R n)(inf:Tendsto R atTop atTop)
    {t:ℝ}(tp:0≤t):Tendsto (fun n=>(⌊t*R n⌋₊:ℝ)/R n) atTop (𝓝 t):=by
  have inv:=tendsto_inv_atTop_zero.comp inf
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (show Tendsto (fun n=>t-(R n)⁻¹) atTop (𝓝 t) by
      simpa only [sub_zero,Function.comp_apply] using tendsto_const_nhds.sub inv) tendsto_const_nhds
  · intro n
    apply (le_div_iff₀ (rp n)).mpr
    rw [sub_mul,inv_mul_cancel₀ (rp n).ne']
    linarith only [Nat.lt_floor_add_one (t*R n)]
  intro n
  exact (div_le_iff₀ (rp n)).mpr (Nat.floor_le (mul_nonneg tp (rp n).le))

theorem moving_center_distance (R K:ℕ→ℝ)(rp:∀n,0<R n)(kp:∀n,0<K n)(kl:Tendsto K atTop atTop)
    {γ:ℝ}(rat:Tendsto (fun n=>K n/R n) atTop (𝓝 γ))(z w:ℝ×ℝ):
    Tendsto (fun n=>(latticeDist (latticeFloorSite (K n) z) (latticeFloorSite (K n) w):ℝ)/R n)
      atTop (𝓝 (γ*dist z w)):=by
  have p:=((tendsto_roundedCoordinates z).dist (tendsto_roundedCoordinates w)).comp kl
  refine (rat.mul p).congr fun n=>?_
  dsimp only [Function.comp_apply,roundedCoordinates]
  rw [dist_scaledCoordinates (kp n)]
  field_simp [(rp n).ne',(kp n).ne']

theorem all_outer_shoulders {I:Type*}[Finite I](R:ℕ→ℝ)(rp:∀n,0<R n)(inf:Tendsto R atTop atTop)
    (D:I→ℕ→ℕ)(d:I→ℝ)(t:ℕ→ℕ){e:ℝ}
    (ld:∀i,Tendsto (fun n=>(D i n:ℝ)/R n) atTop (𝓝 (d i)))
    (lt:Tendsto (fun n=>(t n:ℝ)/R n) atTop (𝓝 e))
    (near:∀i,d i≠e)(A:ℕ):
    ∃ b:ℝ,0<b ∧ ∀ δ∈Ioo (0:ℝ) b,∀ᶠ n in atTop,∀ i,
      (d i<e → D i n+⌊δ*R n⌋₊+⌊b*R n⌋₊+A<t n) ∧
      (e<d i → t n+⌊δ*R n⌋₊+⌊b*R n⌋₊+A<D i n):=by
  obtain ⟨b,bp,margin⟩:=finite_gap (fun i=>|d i-e|) (fun i=>abs_pos.mpr (sub_ne_zero.mpr (near i)))
  refine ⟨b,bp,fun δ hδ=>?_⟩
  have ldlt:=physical_floor_ratio R rp inf hδ.1.le
  have lb:=physical_floor_ratio R rp inf bp.le
  have zero:Tendsto (fun n=>(A:ℝ)/R n) atTop (𝓝 0):=by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_apply] using (tendsto_inv_atTop_zero.comp inf).const_mul (A:ℝ)
  apply Filter.eventually_all.mpr
  intro i
  rcases (near i).lt_or_gt with lo|hi
  · have m:=margin i
    rw [abs_of_neg (sub_neg.mpr lo)] at m
    have egt:=(((ld i).add ldlt).add lb).add zero
    have g:d i+δ+b+0<e:=by linarith only [m,hδ.2,bp]
    filter_upwards [egt.eventually_lt lt g] with n ok
    refine ⟨fun _=>?_,fun h=>(h.not_gt lo).elim⟩
    have q:((D i n:ℝ)+⌊δ*R n⌋₊+⌊b*R n⌋₊+A)/R n<t n/R n:=by
      simpa only [add_div] using ok
    exact_mod_cast (div_lt_div_iff_of_pos_right (rp n)).mp q
  · have m:=margin i
    rw [abs_of_pos (sub_pos.mpr hi)] at m
    have egt:=((lt.add ldlt).add lb).add zero
    have g:e+δ+b+0<d i:=by linarith only [m,hδ.2,bp]
    filter_upwards [egt.eventually_lt (ld i) g] with n ok
    refine ⟨fun h=>(h.not_gt hi).elim,fun _=>?_⟩
    have q:((t n:ℝ)+⌊δ*R n⌋₊+⌊b*R n⌋₊+A)/R n<D i n/R n:=by
      simpa only [add_div] using ok
    exact_mod_cast (div_lt_div_iff_of_pos_right (rp n)).mp q

#print axioms moving_center_distance
#print axioms all_outer_shoulders
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end

