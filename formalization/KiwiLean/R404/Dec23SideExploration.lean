import KiwiLean.R404.Dec23BoardHellinger
import KiwiLean.R398.Dec23CriticalStripWindows
import KiwiLean.R404.Dec23CriticalMaxArm
import KiwiLean.R404.TriangularArmTranslation
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
/-! In a physical strip, a site found by exploration from the left side has
an ordinary translated arm to that side. The critical expected explored
area is O((h+1)(w+1)^(1-5/48)), without any near-critical input. -/
noncomputable section
namespace KiwiLean.R404.Triangular.BoardExposure
open Set Filter Real MeasureTheory ProbabilityTheory KiwiLean.R398.Arm
open scoped ENNReal Classical Topology BigOperators

theorem expectation_by_sites (B A:Finset Site):
    ∑a:Leaf B A,fair a*(a.val.card:ℝ) =
      ∑x∈B,(siteLaw critical).real {ω|x∈reached B A ω}:=by
  let F(x:Site):Finset (Leaf B A):=Finset.univ.filter (fun a=>x∈a.val)
  have incl(a:Leaf B A):a.val⊆B:=by
    obtain ⟨ω,h⟩:=a.property;rw [←h];exact reached_sub_board _ _ _
  have one(a:Leaf B A):fair a*(a.val.card:ℝ)=∑x∈B,if x∈a.val then fair a else 0:=by
    rw [←Finset.sum_filter]
    have eq:B.filter (·∈a.val)=a.val:=by
      ext z;exact ⟨fun hz=>(Finset.mem_filter.mp hz).2,fun hz=>Finset.mem_filter.mpr ⟨incl a hz,hz⟩⟩
    rw [eq];simp [mul_comm]
  have site(x:Site):(∑a:Leaf B A,if x∈a.val then fair a else 0)=(siteLaw critical).real {ω|x∈reached B A ω}:=by
    rw [←Finset.sum_filter]
    change (∑a∈F x,(siteLaw critical).real (atom a))=_
    rw [mass_sum]
    congr 1;ext ω
    change reading B A ω∈F x ↔ x∈reached B A ω
    constructor
    · intro h;exact (Finset.mem_filter.mp h).2
    · intro h;exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
  calc _=∑a:Leaf B A,∑x∈B,if x∈a.val then fair a else 0:=Finset.sum_congr rfl (fun a _=>one a)
       _=∑x∈B,∑a:Leaf B A,if x∈a.val then fair a else 0:=Finset.sum_comm
       _=_:=Finset.sum_congr rfl (fun x _=>site x)

def coord (p:ℕ×ℕ):Site:=((p.1:ℤ),(p.2:ℤ))
def rectBoard (w h:ℕ):Finset Site:=((Finset.range (w+1))×ˢ(Finset.range (h+1))).image coord
def leftBoard (w h:ℕ):Finset Site:=(rectBoard w h).filter (fun z=>z.1=0)

theorem rectBoard_eq (w h:ℕ):(rectBoard w h:Set Site)=axisRectangle 0 0 w h:=by
  ext z
  change z∈rectBoard w h ↔ (0≤z.1 ∧ z.1≤0+(w:ℤ)) ∧ (0≤z.2 ∧ z.2≤0+(h:ℤ))
  constructor
  · intro hz;obtain ⟨⟨a,b⟩,mem,rfl⟩:=Finset.mem_image.mp hz
    obtain ⟨aa,bb⟩:=Finset.mem_product.mp mem
    have ax:=Finset.mem_range.mp aa;have byy:=Finset.mem_range.mp bb
    change (0≤(a:ℤ) ∧ (a:ℤ)≤0+(w:ℤ)) ∧ (0≤(b:ℤ) ∧ (b:ℤ)≤0+(h:ℤ));omega
  · rintro ⟨⟨x0,xw⟩,⟨y0,yh⟩⟩
    refine Finset.mem_image.mpr ⟨(z.1.toNat,z.2.toNat),Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩,?_⟩
    exact Prod.ext (Int.toNat_of_nonneg x0) (Int.toNat_of_nonneg y0)

def across (w h:ℕ):Finset (Leaf (rectBoard w h) (leftBoard w h)):=Finset.univ.filter (fun a=>∃x∈a.val,x.1=w)

theorem across_eq (w h:ℕ):
    (reading (rectBoard w h) (leftBoard w h)) ⁻¹' (across w h:Set (Leaf (rectBoard w h) (leftBoard w h)))=
    horizontalRect 0 0 w h:=by
  ext ω
  change reading (rectBoard w h) (leftBoard w h) ω∈across w h ↔ _
  simp only [across,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨z,hz,zw⟩
    obtain ⟨x,xt,walk⟩:=mem_reached.mp hz
    rw [rectBoard_eq] at walk
    exact ⟨x,z,(Finset.mem_filter.mp xt).2,by simpa only [zero_add] using zw,walk⟩
  · rintro ⟨x,z,x0,zw,walk⟩
    refine ⟨z,mem_reached.mpr ⟨x,Finset.mem_filter.mpr ⟨?_,x0⟩,?_⟩,by simpa only [zero_add] using zw⟩
    · change x∈(rectBoard w h:Set Site);rw [rectBoard_eq];exact walk.1.2
    · rwa [rectBoard_eq]

theorem reached_column_arm {w h a b:ℕ}:
    {ω|coord (a,b)∈reached (rectBoard w h) (leftBoard w h) ω}⊆fullPlaneArm (coord (a,b)) a:=by
  rintro ω hw
  obtain ⟨z,zz,path⟩:=mem_reached.mp hw
  have zero:z.1=0:=(Finset.mem_filter.mp zz).2
  refine ⟨z,?_,path.symm.mono inter_subset_left⟩
  change a≤max (z.1-(a:ℤ)).natAbs (z.2-(b:ℤ)).natAbs
  rw [zero,zero_sub,Int.natAbs_neg,Int.natAbs_natCast]
  exact le_max_left _ _

theorem side_power_sum (N:ℕ):
    ∑j∈Finset.range N,((j+1:ℕ):ℝ)^(-armExponent) ≤ (N:ℝ)^(1-armExponent)/(1-armExponent):=by
  let e:=1-armExponent
  have ep:0<e:=by norm_num [e,armExponent]
  have e1:e≤1:=by norm_num [e,armExponent]
  have inc(j:ℕ):e*((j+1:ℕ):ℝ)^(-armExponent)≤((j+1:ℕ):ℝ)^e-(j:ℝ)^e:=by
    let x:ℝ:=(j+1:ℕ)
    have xp:0<x:=by dsimp only [x];positivity
    have x1:1≤x:=by dsimp only [x];exact_mod_cast (show 1≤j+1 by omega)
    have lo:-1≤ -(1/x):=by
      have h:(1:ℝ)/x≤1:=(div_le_iff₀ xp).mpr (by simpa using x1)
      linarith
    have b:=rpow_one_add_le_one_add_mul_self lo ep.le e1
    have eq:1+ -(1/x)=(j:ℝ)/x:=by dsimp only [x];push_cast;field_simp;ring
    rw [eq,Real.div_rpow (Nat.cast_nonneg _) xp.le] at b
    have C: (j:ℝ)^e ≤ (1+e * -(1/x))*x^e:=(div_le_iff₀ (Real.rpow_pos_of_pos xp _)).mp b
    have factor:x^(-armExponent)=x^e/x:=by
      rw [show -armExponent=e-1 by dsimp only [e];ring,Real.rpow_sub xp,Real.rpow_one]
    change e*x^(-armExponent)≤x^e-(j:ℝ)^e
    rw [factor]
    rw [show (1+e * -(1/x))*x^e=x^e-e*(x^e/x) by ring] at C
    linarith only [C]
  apply (le_div_iff₀ ep).mpr
  rw [mul_comm,Finset.mul_sum]
  apply (Finset.sum_le_sum (s:=Finset.range N) (fun j _=>inc j)).trans
  have telescoping:(∑j∈Finset.range N,(((j+1:ℕ):ℝ)^e-(j:ℝ)^e))=(N:ℝ)^e-(0:ℝ)^e:=by
    induction N with
    | zero=>simp
    | succ n ih=>rw [Finset.sum_range_succ,ih];ring
  rw [telescoping,Real.zero_rpow ep.ne',sub_zero]

#print axioms expectation_by_sites
#print axioms across_eq
#print axioms reached_column_arm
end KiwiLean.R404.Triangular.BoardExposure