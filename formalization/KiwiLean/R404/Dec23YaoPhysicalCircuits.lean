import Mathlib.MeasureTheory.Measure.Real
import KiwiLean.R404.Dec23EuclideanMaxRadius
import KiwiLean.R404.Dec23ClockSquareCore
import KiwiLean.R404.Dec23NolinIndependentSlabs
import KiwiLean.R404.TriangularContourBoxes
/-! The Cartesian annulus of Yao (2104.01211, §2.2(v), Eq. 8) and the
native easy left-right rhombus are different events. A deterministic
fixed finite family of translated annuli resolves their discrepancy.
The physical circuit is a genuine simple lattice cycle, not an assumed
bound for the target rectangle crossing or for paths with fixed sources. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Yao
open Set MeasureTheory Real KiwiLean.R398.Arm
open scoped ENNReal Classical BigOperators

def yellowCircuit (R:ℝ):Set Config:={ω|∃C:LatticeCycle,C.Surrounds 0 ∧
  ∀v∈C.vertices,ω v=false ∧ R≤Clock.square (center v) ∧ Clock.square (center v)≤2*R}

theorem yellow_blocks_box {r:ℕ}(hr:0<r){ω:Config}(yellow:ω∈yellowCircuit (4*(r:ℝ)))
    {a b:Site}(inside:a∈boxAround 0 r)(outside:b∉boxAround 0 (32*r)):¬Walk (openSites ω) a b:=by
  obtain ⟨C,encl,colors⟩:=yellow
  have rad (x:Site):latticeDist 0 x=siteRadius x:=by simp [latticeDist]
  have low (x:Site)(hx:x∈C.vertices):r<latticeDist 0 x:=by
    obtain ⟨_,H,_⟩:=colors x hx
    have u:Clock.square (center x)≤2*(siteRadius x:ℝ):=(Clock.square_le_norm _).trans
      ((center_norm x).le.trans (euclideanRadius_le_two_siteRadius _))
    rw [rad]
    exact_mod_cast (show (r:ℝ)<(siteRadius x:ℝ) by linarith only [H,u,(Nat.cast_pos.mpr hr:0<(r:ℝ))])
  have hi (x:Site)(hx:x∈C.vertices):latticeDist 0 x≤32*r:=by
    obtain ⟨_,_,H⟩:=colors x hx
    have u:euclideanRadius x≤2*Clock.square (center x):=(center_norm x).symm.le.trans (Clock.norm_le_square _)
    have v:=latticeRadius_le_twice_euclidean x
    rw [rad]
    exact_mod_cast (show (siteRadius x:ℝ)≤32*(r:ℝ) by linarith only [H,u,v])
  obtain ⟨pin,pout⟩:=C.annular_inside_sandwich encl low hi
  intro walk
  apply outside (pout (C.inside_of_walk_disjoint_vertices (pin inside) walk (Set.disjoint_left.mpr ?_)))
  intro x xo xc
  have h:ω x=true:=xo
  rw [(colors x xc).1] at h
  contradiction

theorem measurable_yellowCircuit (R:ℝ):
    MeasurableSet (yellowCircuit R):=by
  let L:=⌈8*R⌉₊
  apply ReadsColors.measurableSet (S:=boxAround 0 L) ?_ (finite_boxAround 0 L)
  intro w v eq
  have go (q u:Config)(same:Set.EqOn q u (boxAround 0 L)):q∈yellowCircuit R→u∈yellowCircuit R:=by
    rintro ⟨C,encl,mark⟩
    refine ⟨C,encl,?_⟩
    intro x hx
    obtain ⟨color,lo,hi⟩:=mark x hx
    have small:euclideanRadius x≤2*Clock.square (center x):=(center_norm x).symm.le.trans (Clock.norm_le_square _)
    have H:(siteRadius x:ℝ)≤(L:ℝ):=(show (siteRadius x:ℝ)≤8*R by linarith only [latticeRadius_le_twice_euclidean x,small,hi]).trans (Nat.le_ceil _)
    have mem:x∈boxAround 0 L:=by change siteRadius (x-0)≤L;rw [sub_zero];exact_mod_cast H
    exact ⟨(same mem).symm.trans color,lo,hi⟩
  exact ⟨go w v eq,go v w eq.symm⟩

def rowCenter (r:ℕ)(i:Fin 129):Site:=(0,(i.val*r:ℕ))

private theorem near_center {r:ℕ}(hr:0<r){a:Site}(br:a.1=0)(lo:0≤a.2)(hi:a.2≤128*(r:ℤ)):
    ∃i:Fin 129, -rowCenter r i+a∈boxAround 0 r:=by
  let t:=a.2.toNat
  have ta:(t:ℤ)=a.2:=Int.toNat_of_nonneg lo
  have h:t≤128*r:=by exact_mod_cast (show (t:ℤ)≤128*(r:ℤ) from ta ▸ hi)
  have ih:t/r≤128:=(show t/r≤(128*r)/r from Nat.div_le_div_right h).trans_eq (Nat.mul_div_left 128 hr)
  let i:Fin 129:=⟨t/r,by omega⟩
  have dist:t=t/r*r+t%r:=(Nat.div_add_mod' t r).symm
  have rem:=Nat.mod_lt t hr
  have d:(t:ℤ)=((t/r*r:ℕ):ℤ)+((t%r:ℕ):ℤ):=by exact_mod_cast dist
  refine ⟨i,?_⟩
  rw [boxAround_eq_prod]
  change ((0:ℤ)-r≤-0+a.1 ∧ -0+a.1≤0+r) ∧
    ((0:ℤ)-r≤-((t/r*r:ℕ):ℤ)+a.2 ∧ -((t/r*r:ℕ):ℤ)+a.2≤0+r)
  have rem':((t%r:ℕ):ℤ)<(r:ℤ):=by exact_mod_cast rem
  omega

theorem native_easy_cross_is_blocked {r:ℕ}(hr:0<r):
    horizontalRect 0 0 (64*r) (2*(64*r))⊆⋃i:Fin 129,shiftConfig (rowCenter r i) ⁻¹' (yellowCircuit (4*(r:ℝ)))ᶜ:=by
  rintro ω ⟨a,b,ha,hb,P⟩
  have low:0≤a.2:=P.1.2.2.1
  have high:a.2≤128*(r:ℤ):=by
    have hh:=P.1.2.2.2
    change a.2≤(0:ℤ)+(2*(64*r):ℕ) at hh
    push_cast at hh
    linarith only [hh]
  obtain ⟨i,inside⟩:=near_center hr ha low high
  refine Set.mem_iUnion.mpr ⟨i,?_⟩
  let o:=rowCenter r i
  have out:-o+b∉boxAround 0 (32*r):=by
    rw [boxAround_eq_prod]
    intro h
    have H:(-o+b).1≤(0:ℤ)+(32*r:ℕ):=h.1.2
    change -(0:ℤ)+b.1≤0+(32*r:ℕ) at H
    change b.1=0+(64*r:ℕ) at hb
    push_cast at H hb
    have rp:0<(r:ℤ):=by exact_mod_cast hr
    linarith only [H,hb,rp]
  intro yes
  apply yellow_blocks_box hr yes inside out
  apply P.add_left (-o)
  intro z hz
  change ω (o+(-o+z))=true
  simpa only [←add_assoc,add_neg_cancel,zero_add] using (show ω z=true from hz.1)

theorem native_easy_price (p:Set.Icc (0:ℝ) 1){r:ℕ}(hr:0<r):
    Nolin.easyCross p (64*r)≤129*(siteLaw p).real (yellowCircuit (4*(r:ℝ)))ᶜ:=by
  let A:=(yellowCircuit (4*(r:ℝ)))ᶜ
  let J:=fun i:Fin 129=>shiftConfig (rowCenter r i) ⁻¹' A
  have m:MeasurableSet A:=(measurable_yellowCircuit _).compl
  have tr (i:Fin 129):(siteLaw p).real (J i)=(siteLaw p).real A:=
    (measurePreserving_shiftConfig p (rowCenter r i)).measureReal_preimage m.nullMeasurableSet
  calc _ ≤ (siteLaw p).real (⋃i,J i):=measureReal_mono (native_easy_cross_is_blocked hr)
       _ ≤ ∑i,(siteLaw p).real (J i):=measureReal_iUnion_fintype_le _
       _ = _:=by simp only [tr,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat];rfl

#print axioms yellow_blocks_box
#print axioms native_easy_price
end KiwiLean.R404.Triangular.Yao
end
