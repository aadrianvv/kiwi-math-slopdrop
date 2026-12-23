import KiwiLean.R404.TriangularSpatialRounding
import Mathlib.Analysis.SpecificLimits.Basic
/-! All finite systems of genuinely distinct continuum tags admit one common
fixed crop and separated *actual lattice* boxes at every sufficiently fine mesh.
Nothing is assumed about collinearity of marks or a generic position. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PeriodicPlateau
open Set Filter Real Metric
open scoped Topology Classical BigOperators

theorem macroscopic_floor_pair (z w:ℝ×ℝ) :
   Tendsto (fun R:ℝ=>(latticeDist (latticeFloorSite R z) (latticeFloorSite R w):ℝ)/R) atTop (𝓝 (dist z w)):=by
  refine ((tendsto_roundedCoordinates z).dist (tendsto_roundedCoordinates w)).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R rp
  exact dist_scaledCoordinates rp _ _

theorem floor_tag_crops {ι:Type*} [Fintype ι] [Nonempty ι](v:ι→ℝ×ℝ)(distinct:Function.Injective v)(z:ι)
    {e:ℝ}(ep:0<e):
    ∃a:ℝ,0<a ∧ a≤e ∧ ∃b:ℕ,64≤b ∧
      ∀ᶠ R:ℝ in atTop,2≤⌊a*R⌋₊ ∧ (∀j,latticeDist (latticeFloorSite R (v z)) (latticeFloorSite R (v j))≤(b*⌊a*R⌋₊)/8) ∧
        ∀{i j:ι},i≠j→32*⌊a*R⌋₊<latticeDist (latticeFloorSite R (v i)) (latticeFloorSite R (v j)):=by
  let f (p:ι×ι):ℝ:=if p.1=p.2 then 1 else dist (v p.1) (v p.2)
  have fpos (p:ι×ι):0<f p:=by
    dsimp only [f]
    split
    · exact zero_lt_one
    · rename_i h;exact dist_pos.mpr (fun x=>h (distinct x))
  obtain ⟨ij,_,small⟩:=Set.exists_min_image (Set.univ:Set (ι×ι)) f Set.finite_univ Set.univ_nonempty
  let a:=min e (f ij/64)
  have ap:0<a:=lt_min ep (div_pos (fpos ij) (by norm_num))
  have gap (i j:ι)(ne:i≠j):32*a<dist (v i) (v j):=by
    have low:=small (i,j) (Set.mem_univ _)
    change f ij ≤ (if i=j then 1 else dist (v i) (v j)) at low
    rw [ite_eq_right ne] at low
    have le:=min_le_right e (f ij/64)
    change a≤f ij/64 at le
    linarith only [low,le,ap]
  let g (j:ι):ℝ:=dist (v z) (v j)
  obtain ⟨j0,_,big⟩:=Set.exists_max_image (Set.univ:Set ι) g Set.finite_univ Set.univ_nonempty
  obtain ⟨B,hB⟩:=exists_nat_gt (8*g j0/a)
  let b:=max 64 B
  have within (j:ι):dist (v z) (v j)*8<(b:ℝ)*a:=by
    have L:8*g j0<(B:ℝ)*a:=(div_lt_iff₀ ap).mp hB
    have leB:(B:ℝ)≤(b:ℝ):=by exact_mod_cast (le_max_right 64 B)
    have H:=mul_le_mul_of_nonneg_right leB ap.le
    have J:=big j (Set.mem_univ _)
    change g j*8<_
    linarith only [L,H,J]
  let s (R:ℝ):ℕ:=⌊a*R⌋₊
  let d (i j:ι)(R:ℝ):ℕ:=latticeDist (latticeFloorSite R (v i)) (latticeFloorSite R (v j))
  have sr:Tendsto (fun R:ℝ=>(s R:ℝ)/R) atTop (𝓝 a):=tendsto_nat_floor_mul_div_atTop ap.le
  have st:Tendsto s atTop atTop:=tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop ap)
  have ar (i j:ι):Tendsto (fun R:ℝ=>(d i j R:ℝ)/R) atTop (𝓝 (dist (v i) (v j))):=macroscopic_floor_pair _ _
  have ins:∀ᶠ R:ℝ in atTop,∀j:ι, d z j R≤(b*s R)/8:=by
    apply eventually_all.mpr
    intro j
    filter_upwards [eventually_gt_atTop (0:ℝ),((ar z j).mul_const 8).eventually_lt (sr.const_mul (b:ℝ)) (within j)] with R rp small
    change ((d z j R:ℝ)/R)*8<(b:ℝ)*((s R:ℝ)/R) at small
    have E:(d z j R:ℝ)*8<(b:ℝ)*(s R:ℝ):=by field_simp [rp.ne'] at small;linarith
    have nat:d z j R*8≤b*s R:=by exact_mod_cast E.le
    omega
  have sep:∀ᶠ R:ℝ in atTop,∀i j:ι,i≠j→32*s R<d i j R:=by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases ne:i=j
    · exact Eventually.of_forall (fun _ contra=>False.elim (contra ne))
    filter_upwards [eventually_gt_atTop (0:ℝ),(sr.const_mul 32).eventually_lt (ar i j) (gap i j ne)] with R rp h _
    change 32*((s R:ℝ)/R)<(d i j R:ℝ)/R at h
    have E:(32:ℝ)*(s R:ℝ)<(d i j R:ℝ):=by field_simp [rp.ne'] at h;linarith
    exact_mod_cast E
  refine ⟨a,ap,min_le_left _ _,b,le_max_left _ _,?_⟩
  filter_upwards [st.eventually (eventually_ge_atTop 2),ins,sep] with R S I L
  exact ⟨S,I,fun h=>L _ _ h⟩

#print axioms floor_tag_crops
end KiwiLean.R404.Triangular.PeriodicPlateau
