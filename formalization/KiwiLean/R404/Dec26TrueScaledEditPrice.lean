import KiwiLean.R404.Dec26TrueScaledBoardEdit
import KiwiLean.R404.Dec26TrueLiveShoulderPrice
/-! Full finite probability price for introducing a connection by
moving the four sides of a raw rectangle outwards. A single physical
opening is priced at each original chart shoulder; no bound on
the number of microscopic wall sites is used. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set RimRead LatticeWalkGraph MeasureTheory GPSPlane.Cutoff.Moment.Seam
open scoped Classical BigOperators
noncomputable section

theorem actual_scaled_edit_price {ρ:Type*}[Fintype ρ][Nonempty ρ]{D P Q D':Rect}
    {c:ρ→ Site}{x y:Site}{N d r h k b R e w n:ℕ}(gap:2*e<n)
    (wide:(Frame.scaleRect D n).inside D')(thin:D'.inside ((Frame.scaleRect D n).grow e))
    (mid:midWidth k (n*r) h=n*w)
    (L:Layout (Frame.scaleRect D n) (Frame.scaleRect P n) (Frame.scaleRect Q n)
      (fun j=>magnify n (c j)) x y N (n*d) (n*r) h k b R)
    (μ:Measure Config)[IsFiniteMeasure μ]{A B E:ℝ}(ep:0<E)(spacing:n+n*r≤h+2)
    (four:∀u:Site,μ.real (gateLoss u (n*r) h)≤A)
    (one:∀u:Site,μ.real (cornerLoss u (n*r+(h+2)) b)≤B)
    (charges:boundedPortFee μ (4*(n*d)) n e E):
    let U:=Frame.scaleRect D n;let T:=Frame.scaleRect P n;let V:=Frame.scaleRect Q n
    μ.real {ω|¬(SingleMove.linkRead U T V false ω↔SingleMove.linkRead D' T V false ω)}≤
      μ.real (SingleMove.charge U T V R)+((Fintype.card ρ^2*(4*N):ℕ):ℝ)*A+
       ((Fintype.card ρ*8:ℕ):ℝ)*B+(Fintype.card (Atom ρ N):ℝ)*E:=by
  dsimp only
  let C:=fun j=>magnify n (c j)
  let U:=Frame.scaleRect D n
  let g:=fun i:Port ρ N=>gateLoss (vertexCenter C (n*d) (n*r) i) (n*r) h
  let z:=fun j:ρ×CornerIndex=>cornerLoss (panelCorners U C (n*d) j) (n*r+(h+2)) b
  let v:=fun t:Atom ρ N=>movingShoulderLoss U D' C (n*d) (n*r) h e t
  have gp:μ.real (⋃i,g i)≤((Fintype.card ρ^2*(4*N):ℕ):ℝ)*A:=by
    apply (measureReal_iUnion_fintype_le ..).trans
    calc _≤∑_i:Port ρ N,A:=Finset.sum_le_sum (fun i _=>four _)
         _=_:=by simp;left;ring
  have zp:μ.real (⋃i,z i)≤((Fintype.card ρ*8:ℕ):ℝ)*B:=by
    apply (measureReal_iUnion_fintype_le ..).trans
    calc _≤∑_i:ρ×CornerIndex,B:=Finset.sum_le_sum (fun i _=>one _)
         _=_:=by simp [CornerIndex,Fintype.card_prod]
  have vp:μ.real (⋃i,v i)≤(Fintype.card (Atom ρ N):ℝ)*E:=by
    apply (measureReal_iUnion_fintype_le ..).trans
    calc _≤∑_t:Atom ρ N,E:=Finset.sum_le_sum (fun t _=>?_ )
         _=_:=by simp
    apply (live_shoulder_price U D' C (n*d) (n*r) h e n t μ ep wide thin spacing ?_ charges).le
    obtain ⟨leg,mode,s,u⟩:=t
    cases mode
    · exact id
    exact actual_side_grows D c d gap thin leg.1 u
  have bad:=measureReal_mono (μ:=μ) (scaled_board_edit gap wide thin mid L)
  refine bad.trans ((measureReal_union_le ..).trans (add_le_add ?_ vp))
  refine (measureReal_union_le ..).trans (add_le_add ?_ zp)
  exact (measureReal_union_le ..).trans (add_le_add le_rfl gp)

#print axioms actual_scaled_edit_price
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
