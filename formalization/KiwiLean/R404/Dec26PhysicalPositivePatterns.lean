import KiwiLean.R404.Dec26TrueFlatLeafCost
import KiwiLean.R404.Dec26GenuinePositiveVote
/-! Classify the actual finite programme atoms, not arbitrary supplied
test events. A genuinely non-negligible enabled atom has TWO DISJOINT
positive-length horizontal or vertical terminals inside ONE proper
rectangular raw room at exact integer scale. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set RimRead LatticeWalkGraph MeasureTheory Filter GPSPlane.Cutoff.Moment.Seam GPSPlane.Cutoff.Moment.Corridor
open scoped Classical Topology
noncomputable section

structure WhitePattern where
  board:Rect
  source:Rect
  target:Rect
  proper:board.xlo<board.xhi ∧ board.ylo<board.yhi
  inside:source.inside board ∧ target.inside board
  lengths:fullLine source ∧ fullLine target
  disjoint:Disjoint source.sites target.sites

def WhitePattern.event (w:WhitePattern):ℕ→Set Config:=whiteEvent w.board w.source w.target
def WhitePattern.atScale (w:WhitePattern){k:ℕ}(kp:0<k):WhitePattern:=by
  let V:=Frame.scaleRect w.board k
  let A:=Frame.scaleRect w.source k
  let B:=Frame.scaleRect w.target k
  have pos:0<(k:ℤ):=by exact_mod_cast kp
  have line (P:Rect)(hl:fullLine P):fullLine (Frame.scaleRect P k):=by
    rcases hl with ⟨eq,hi⟩|⟨eq,hi⟩
    · exact Or.inl ⟨congrArg (fun z:ℤ=>z*(k:ℤ)) eq,mul_lt_mul_of_pos_right hi pos⟩
    exact Or.inr ⟨congrArg (fun z:ℤ=>z*(k:ℤ)) eq,mul_lt_mul_of_pos_right hi pos⟩
  have valid (P:Rect)(hl:fullLine P):validRect P:=by unfold fullLine at hl;unfold validRect;omega
  refine ⟨V,A,B,⟨mul_lt_mul_of_pos_right w.proper.1 pos,mul_lt_mul_of_pos_right w.proper.2 pos⟩,
    ⟨base_ports w.inside.1 _,base_ports w.inside.2 _⟩,⟨line _ w.lengths.1,line _ w.lengths.2⟩,?_⟩
  apply disjoint_left.mpr
  intro z a b
  have hi:=integral_terminal_gap (valid _ w.lengths.1) (valid _ w.lengths.2) w.disjoint a b
  rw [latticeDist_self] at hi
  omega
theorem WhitePattern.event_atScale (w:WhitePattern){k:ℕ}(kp:0<k)(n:ℕ):
    (w.atScale kp).event n=w.event (k*n):=by
  change whiteEvent (Frame.scaleRect w.board k) (Frame.scaleRect w.source k) (Frame.scaleRect w.target k) n=_
  simp only [WhitePattern.event,whiteEvent,same_scaled_window]

theorem inactive_room_tiny (V P Q:Rect)(vac:¬V.sites.Nonempty)(μ:Measure Config):
    Tendsto (fun n=>μ.real (whiteEvent V P Q n)) atTop (𝓝 0):=by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n np
  have eq:whiteEvent V P Q n=∅:=by
    apply eq_empty_iff_forall_notMem.mpr
    rintro ω ⟨a,_,b,_,road⟩
    obtain ⟨x,y⟩:=scaled_site_valid np road.1.1
    exact vac ⟨(V.xlo,V.ylo),le_rfl,x,le_rfl,y⟩
  simp only [eq,measureReal_empty]

theorem classify_true_atom {D P Q:Rect}{B f t:ℕ}(dx:D.xlo<D.xhi)(dy:D.ylo<D.yhi)
    (fp:0<f)(tp:2≤t)(v:RealAtom D P Q B f t)(ok:baseEnabled D P Q B f t v)
    (μ:Measure Config)[IsFiniteMeasure μ]
    (one:∀c:ℕ→Site,Tendsto (fun n=>μ.real (cornerLoss (c n) 20 (n-1))) atTop (𝓝 0)):
    (∃U:WhitePattern,∀n,fixedFamilyEvent D P Q B f t n v=U.event n) ∨
      Tendsto (fun n=>μ.real (fixedFamilyEvent D P Q B f t n v)) atTop (𝓝 0):=by
  let s:=baseMag f t;let m:=t^9;let c:=realCenter D P Q B f t;let ds:=Frame.scaleRect D s
  let V:=atomBoard ds c (2*m) v;let L:=atomPorts ds c (2*m) 1 v
  let A:=meetRects L.1 V;let B':=meetRects L.2 V
  have event (n):fixedFamilyEvent D P Q B f t n v=whiteEvent V A B' n:=by
    ext ω
    change SingleMove.linkRead (Frame.scaleRect V n) (Frame.scaleRect L.1 n) (Frame.scaleRect L.2 n) true ω↔_
    unfold whiteEvent
    dsimp only [A,B',mem_ofPred_eq]
    rw [←meet_scaled,←meet_scaled]
    exact clip_link _ _ _ _ _
  have mt:0<m:=pow_pos (by omega:0<t) _
  have dsPos:0<s:=Nat.mul_pos (Nat.mul_pos (by decide) fp) mt
  have castPos:0<(s:ℤ):=by exact_mod_cast dsPos
  have fdx:ds.xlo<ds.xhi:=mul_lt_mul_of_pos_right dx castPos
  have fdy:ds.ylo<ds.yhi:=mul_lt_mul_of_pos_right dy castPos
  have tr:Transverse ds (c v.1.1) (2*m) 0:=half_grid_transverse ds m 0 mt (base_aligned D f t) v.1.1.val
  obtain ⟨pin,qin,flat,flat',off⟩:=clipped_eligible_banks ds c (2*m) 1 (t^8-1) v (by omega) (by omega) ok
  by_cases live:V.sites.Nonempty
  · have proper:=transverse_room (by omega:0<2*m) fdx fdy tr live
    by_cases pa:fullLine A
    · by_cases pb:fullLine B'
      · exact Or.inl ⟨⟨V,A,B',proper,⟨pin,qin⟩,⟨pa,pb⟩,off⟩,event⟩
      right
      have tiny:=white_point_tiny V B' A flat' pb off.symm μ one
      exact tiny.congr (fun n=>by rw [event,white_reverse V A B'])
    right
    exact (white_point_tiny V A B' flat pa off μ one).congr (fun n=>by rw [event])
  right
  exact (inactive_room_tiny V A B' live μ).congr (fun n=>by rw [event])

#print axioms classify_true_atom
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
