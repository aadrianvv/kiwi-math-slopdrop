import KiwiLean.R404.Dec23BoundaryThreeArms
import KiwiLean.R404.Dec23DefectDyadicPrice
import KiwiLean.R404.Dec23ArmPriceReads
/-! An annulus around an edge pivot may contain the one Menger exception.
Cut it once at the dyadic scale occupied by that site. All surviving
pieces are true three-arm events on disjoint site sets of the original
field, without even a local half-plane crossing assumption. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set Function Pivotal RectPivotal GPSLocal MeasureTheory
open scoped Classical ENNReal BigOperators

def edgeThree (x:Site)(s t:ℕ):Set Config:={w|ThreeAnnulus w x s t}
def loEdge (x:Site)(a j:ℕ):Set Config:=if j=0 then Set.univ else edgeThree x a (a*2^j-1)
def hiEdge (x:Site)(a j J:ℕ):Set Config:=if j=J then Set.univ else edgeThree x (a*2^(j+1)) (a*2^J)
def edgeCap (x:Site)(a J:ℕ):Set Config:=
  edgeThree x a (a*2^J)∪⋃j∈Finset.range (J+1),loEdge x a j∩hiEdge x a j J

theorem dyadic_bracket {a d:ℕ}(a0:0<a)(ad:a≤d)(J:ℕ)(dJ:d≤a*2^J):
    ∃j≤J,a*2^j≤d ∧ d<a*2^(j+1):=by
  induction J with
  | zero=>refine ⟨0,le_rfl,by simpa only [pow_zero,mul_one] using ad,?_⟩
          simp only [pow_zero,mul_one] at dJ
          norm_num;omega
  | succ J ih=>
    by_cases inPrev:d≤a*2^J
    · obtain ⟨j,h,lo,hi⟩:=ih inPrev
      exact ⟨j,h.trans (Nat.le_succ J),lo,hi⟩
    · by_cases eq:d=a*2^(J+1)
      · refine ⟨J+1,le_rfl,eq.ge,?_⟩
        rw [eq,pow_succ (2:ℕ) (J+1),←mul_assoc]
        have h:0<a*2^(J+1):=Nat.mul_pos a0 (Nat.two_pow_pos _);omega
      · exact ⟨J,Nat.le_succ J,(lt_of_not_ge inPrev).le,lt_of_le_of_ne dJ eq⟩

theorem flag_subset_edgeCap {c:Site}{T:ℕ}(x:Board c T)(T1:1≤T){a J:ℕ}
    (a3:3≤a)(far:a*2^J+2<latticeDist c x.val):
    positiveFlag c T x⊆edgeCap x.val a J:=by
  intro w h
  obtain ⟨Z,card,_,_,hit,miss⟩:=real_pivot_in_one_defect_field x h.1 h.2
  let D:=Subtype.val '' (Z:Set (Board c T))
  have triple(s t:ℕ)(s3:3≤s)(st:s≤t)(scale:t≤a*2^J)
      (no:Disjoint (boxAround x.val t∩(boxAround x.val (s-1))ᶜ) D):ThreeAnnulus w x.val s t:=
    boundary_three_away_defect x Z hit miss T1 s3 st (by omega) no
  have large:a≤a*2^J:=Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  by_cases inZone:∃z∈Z, a≤latticeDist x.val z.val ∧ latticeDist x.val z.val≤a*2^J
  · obtain ⟨z,mem,az,zJ⟩:=inZone
    let d:=latticeDist x.val z.val
    obtain ⟨j,jJ,lo,hi⟩:=dyadic_bracket (by omega:0<a) az J zJ
    have same(y:Board c T)(hy:y∈Z):y=z:=Finset.card_le_one.mp card y hy z mem
    have L:w∈loEdge x.val a j:=by
      by_cases zero:j=0
      · simp [loEdge,zero]
      rw [loEdge,ite_eq_right zero]
      refine triple a (a*2^j-1) a3 ?_ ?_ ?_ 
      · have lb:a*2^1≤a*2^j:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide:(0:ℕ)<2) (by omega))
        norm_num at lb;omega
      · exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide:(0:ℕ)<2) jJ))
      · apply disjoint_left.mpr
        rintro _ hy ⟨y,memY,rfl⟩
        have Y:latticeDist x.val y.val≤a*2^j-1:=hy.1
        rw [same y memY] at Y
        have p:0<a*2^j:=Nat.mul_pos (by omega) (Nat.two_pow_pos _);omega
    have H:w∈hiEdge x.val a j J:=by
      by_cases eq:j=J
      · simp [hiEdge,eq]
      rw [hiEdge,ite_eq_right eq]
      refine triple (a*2^(j+1)) (a*2^J) ?_ ?_ le_rfl ?_
      · exact a3.trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
      · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide:(0:ℕ)<2) (by omega))
      · apply disjoint_left.mpr
        rintro _ hy ⟨y,memY,rfl⟩
        apply hy.2
        change latticeDist x.val y.val≤a*2^(j+1)-1
        rw [same y memY];omega
    exact Or.inr (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨Finset.mem_range.mpr (by omega),L,H⟩⟩)
  · apply Or.inl
    refine triple a (a*2^J) a3 large le_rfl ?_
    apply disjoint_left.mpr
    rintro _ hy ⟨y,memY,rfl⟩
    apply inZone
    refine ⟨y,memY,?_,hy.1⟩
    have out:¬latticeDist x.val y.val≤a-1:=hy.2
    omega

#print axioms dyadic_bracket
#print axioms flag_subset_edgeCap
end KiwiLean.R404.Triangular.ArmMenger