import KiwiLean.R404.Dec26ActualSharpRead
/-! Honest quantitative one-board accounting. The regular cost is paid
at most once per boundary gate, the corner cost once per macroscopic
transverse intersection, independent of the length or count of the
contours and of the number of positive queried legs. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set RimRead LatticeWalkGraph MeasureTheory GPSPlane.Cutoff.Moment.Seam
open scoped Classical BigOperators
noncomputable section

def cornerLoss (c:Site)(r h:ℕ):Set Config:={ω|across (openSites ω) (boxAround c r) (boxAround c h)ᶜ}
def gateLoss (c:Site)(r h:ℕ):Set Config:={ω|regularObstruction ω c r h}

theorem actual_sharp_error {ρ:Type*}[Fintype ρ][Nonempty ρ]
    {D P Q:Rect}{cent:ρ→Site}{x y:Site}{N d r h k b R:ℕ}(L:Layout D P Q cent x y N d r h k b R)
    (μ:Measure Config)[IsFiniteMeasure μ]{A B:ℝ}
    (four:∀i:Port ρ N, μ.real (gateLoss (vertexCenter cent d r i) r h)≤A)
    (one:∀v:ρ×CornerIndex, μ.real (cornerLoss (panelCorners D cent d v) (r+(h+2)) b)≤B):
    μ.real {ω|¬((¬SingleMove.linkRead D P Q false ω) ↔
      (wallAtlas D cent N d r h).ordinaryVote D P Q (midWidth k r h) ω x y)} ≤
      μ.real (SingleMove.charge D P Q R) + ((Fintype.card ρ^2*(4*N):ℕ):ℝ)*A +
      ((Fintype.card ρ*8:ℕ):ℝ)*B:=by
  let G:=fun i:Port ρ N=>gateLoss (vertexCenter cent d r i) r h
  let C:=fun v:ρ×CornerIndex=>cornerLoss (panelCorners D cent d v) (r+(h+2)) b
  have gp:μ.real (⋃i,G i)≤((Fintype.card ρ^2*(4*N):ℕ):ℝ)*A:=by
    apply (measureReal_iUnion_fintype_le ..).trans
    calc _≤∑_i:Port ρ N,A:=Finset.sum_le_sum (fun i _=>four i)
         _=_:=by simp;left;ring
  have cp:μ.real (⋃v,C v)≤((Fintype.card ρ*8:ℕ):ℝ)*B:=by
    apply (measureReal_iUnion_fintype_le ..).trans
    calc _≤∑_v:ρ×CornerIndex,B:=Finset.sum_le_sum (fun v _=>one v)
         _=_:=by simp [CornerIndex,Fintype.card_prod]
  have sub:{ω|¬((¬SingleMove.linkRead D P Q false ω) ↔
      (wallAtlas D cent N d r h).ordinaryVote D P Q (midWidth k r h) ω x y)} ⊆
      (SingleMove.charge D P Q R ∪ ⋃i,G i) ∪ ⋃v,C v:=by
    intro ω no
    by_contra absent
    have clean:ω∉SingleMove.charge D P Q R:=fun hit=>absent (Or.inl (Or.inl hit))
    have noGate (i:Port ρ N):¬regularObstruction ω (vertexCenter cent d r i) r h:=
      fun hit=>absent (Or.inl (Or.inr (mem_iUnion.mpr ⟨i,hit⟩)))
    have clear:CornerClear (openSites ω) (fun v=>boxAround (panelCorners D cent d v) (r+(h+2)))
      (fun v=>boxAround (panelCorners D cent d v) b):=
      fun v hit=>absent (Or.inr (mem_iUnion.mpr ⟨v,hit⟩))
    exact no (actual_sharp_read L clean noGate clear)
  have old:=measureReal_mono (μ:=μ) sub
  refine old.trans ((measureReal_union_le ..).trans (add_le_add ?_ cp))
  exact (measureReal_union_le ..).trans (add_le_add le_rfl gp)

#print axioms actual_sharp_error
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
