import KiwiLean.R404.Dec23BoundaryThreePower
import KiwiLean.R404.Dec23GatedDefectPrice
/-! Genuine physical price for pivots even at the outer edge. The original
centre still has its inward four arms, the microscopic pivot event is
disjoint from the outer three-arm collar, and the rest of the bound is
the no-location, one-defect cost. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set Function Pivotal RectPivotal GPSLocal MeasureTheory Real
open scoped Classical ENNReal BigOperators

theorem edge_cap_reads (x:Site){a:ℕ}(J:ℕ):
    ReadsSites (boxAround x (a*2^J)∩(boxAround x (a-1))ᶜ) (edgeCap x a J):=by
  have move {w z:Config}(agree:∀y∈boxAround x (a*2^J)∩(boxAround x (a-1))ᶜ,w y=z y)
      (yes:w∈edgeCap x a J):z∈edgeCap x a J:=by
    have pay(s t:ℕ)(d:a≤s)(tL:t≤a*2^J)(h:w∈edgeThree x s t):z∈edgeThree x s t:=by
      apply (reads_threeAnnulus x s t w z _).mp h
      rintro y ⟨hl,hr⟩
      exact agree y ⟨(show latticeDist x y≤t from hl).trans tL,fun g=>hr ((show latticeDist x y≤a-1 from g).trans (Nat.sub_le_sub_right d _))⟩
    rcases yes with bare|cut
    · exact Or.inl (pay a (a*2^J) le_rfl le_rfl bare)
    obtain ⟨j,Jj⟩:=mem_iUnion.mp cut
    obtain ⟨jj,wl,wh⟩:=mem_iUnion.mp Jj
    have jJ:j≤J:=by have b:=Finset.mem_range.mp jj;omega
    refine Or.inr (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨jj,?_,?_⟩⟩)
    · by_cases eq:j=0
      · simp [loEdge,eq]
      rw [loEdge,ite_eq_right eq] at wl ⊢
      exact pay _ _ le_rfl ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) jJ))) wl
    · by_cases eq:j=J
      · simp [hiEdge,eq]
      rw [hiEdge,ite_eq_right eq] at wh ⊢
      exact pay _ _ (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) le_rfl wh
  intro w z same
  exact ⟨move same,move (fun y hy=>(same y hy).symm)⟩

theorem edge_gated_local_price {c:Site}{T u a J t:ℕ}(x:Board c T)(p:Icc (0:ℝ) 1)
    (u1:1≤u)(uT:u<T)(a3:3≤a)(localGap:t<a)(far:u+a*2^J+2<latticeDist c x.val)
    {G:Set Config}(ge:positiveFlag c T x⊆G)(reads:ReadsSites (boxAround x.val t) G):
    (siteLaw p).real (positiveFlag c T x)≤
      (siteLaw p).real {w|FourBox w c u}*(siteLaw p).real G*(siteLaw p).real (edgeCap x.val a J):=by
  have aR:a≤a*2^J:=Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have mid:Disjoint (boxAround x.val t) (boxAround x.val (a*2^J)∩(boxAround x.val (a-1))ᶜ):=by
    apply disjoint_left.mpr
    intro y h g;exact g.2 ((show latticeDist x.val y≤t from h).trans (by omega))
  have split:=box_disjoint' (x:=c) (y:=x.val) (by omega:u+a*2^J<latticeDist c x.val)
  have cap:=flag_subset_edgeCap x (by omega:1≤T) a3 (by omega:a*2^J+2<latticeDist c x.val)
  have contains:positiveFlag c T x ⊆ ({w|FourBox w c u}∩G)∩edgeCap x.val a J:=
    fun _ h=>⟨⟨inner_gate h.1 u1 uT (by omega),ge h⟩,cap h⟩
  apply (measureReal_mono contains (measure_ne_top (siteLaw p) _)).trans_eq
  exact measureReal_inter_three_of_reads p (finite_boxAround c u) (finite_boxAround x.val t)
    ((finite_boxAround x.val (a*2^J)).subset inter_subset_left) (box_disjoint' (by omega)) (split.mono_right inter_subset_left) mid
      (reads_fourBox c u) reads (edge_cap_reads _ _)

#print axioms edge_cap_reads
#print axioms edge_gated_local_price
end KiwiLean.R404.Triangular.ArmMenger