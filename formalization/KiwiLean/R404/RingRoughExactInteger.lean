import KiwiLean.R404.RingRoughExactDenom

/-! A finite list of fixed rational observations reduces to one
finite list of integer patterns, all dilated by the very same integer. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
namespace Exact
def event (D P Q : Rect) (b : Bool) :=
  signed (openPath (stretch D) (stretch P) (stretch Q) b) b

def Proper (D : Rect) := D.xlo < D.xhi ∧ D.ylo < D.yhi

def patterns : Set Signal :=
  {E | ∃ D P Q b, Proper D ∧ Disjoint P.sites Q.sites ∧ event D P Q b = E}

theorem stretch_mem {x : Site} {D : Rect} (h : x ∈ D.sites) (n : ℕ) :
    (x.1*(n:ℤ),x.2*(n:ℤ)) ∈ (stretch D n).sites :=
  ⟨mul_le_mul_of_nonneg_right h.1 (Int.natCast_nonneg n),
    mul_le_mul_of_nonneg_right h.2.1 (Int.natCast_nonneg n),
    mul_le_mul_of_nonneg_right h.2.2.1 (Int.natCast_nonneg n),
    mul_le_mul_of_nonneg_right h.2.2.2 (Int.natCast_nonneg n)⟩

theorem resolve_test {E : Signal} (mem : E ∈ tests) :
    ∀ᶠ j : ℕ in atTop, ∃ U ∈ patterns, E =ᶠ[atTop] U ∘ zoom j.factorial := by
  obtain ⟨T,good,rfl⟩ := mem
  filter_upwards [resolve T.domain,resolve T.src,resolve T.dst] with j d p q
  obtain ⟨D,a⟩ := d
  obtain ⟨P,b⟩ := p
  obtain ⟨Q,c⟩ := q
  have prop : Proper D ∧ Disjoint P.sites Q.sites := by
    obtain ⟨n,h,u,v,w⟩ := (good.and (a.and (b.and c))).exists
    dsimp only at h
    rw [u,v,w] at h
    refine ⟨⟨?_,?_⟩,disjoint_left.mpr ?_⟩
    · exact lt_of_mul_lt_mul_right h.1 (Int.natCast_nonneg _)
    · exact lt_of_mul_lt_mul_right h.2.1 (Int.natCast_nonneg _)
    exact fun _ hp hq => disjoint_left.mp h.2.2 (stretch_mem hp _) (stretch_mem hq _)
  refine ⟨event D P Q T.color,⟨D,P,Q,T.color,prop.1,prop.2,rfl⟩,?_⟩
  filter_upwards [a,b,c] with n u v w
  simp only [tile,Function.comp_apply] at u v w
  cases h : T.color <;> simp only [event,Function.comp_apply,RationalTest.vote,RationalTest.path,signed,openPath,h,Bool.false_eq_true,ite_true,ite_false,u,v,w]

theorem prices (pay : PositivePrices patterns) : PositivePrices tests := by
  intro F sub
  obtain ⟨j,h⟩ := (eventually_all.mpr fun i : F => resolve_test (sub i.val i.property)).exists
  choose U mem eq using h
  obtain ⟨p,lim⟩ := pay (Finset.univ.image U) (by
    intro E hE
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hE
    exact mem i)
  refine ⟨p,(lim.comp (zoom_high (Nat.factorial_pos j))).congr' ?_⟩
  filter_upwards [eventually_all.mpr eq] with n ok
  simp only [Function.comp_apply] at *
  congr 1
  ext ω
  simp only [common,Set.mem_ofPred_eq,Finset.forall_mem_image,Finset.mem_univ,true_implies]
  constructor
  · intro h E hE
    have step := @h ⟨E,hE⟩
    rw [← ok ⟨E,hE⟩] at step
    exact step
  intro h i
  rw [← ok i]
  exact h _ i.property

#print axioms prices
end Exact
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
