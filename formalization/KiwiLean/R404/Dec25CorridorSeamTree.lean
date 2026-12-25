import KiwiLean.R404.Dec25CorridorCofinalRails

/-! Terminating two-axis decomposition for an arbitrary finite Boolean
grid of holes. Cut strictly *between two old cuts*, not at the middle of
a dyadic tile. Both overlapping child rooms thereby have fewer old cut
coordinates. All previously-created terminal patches can contribute
arbitrarily many additional *forbidden* levels at the next split without
entering the termination rank or changing any of the old rooms. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open Set
open scoped Classical

structure Window where
  l:ℝ
  r:ℝ
  b:ℝ
  t:ℝ

def levels (X:Finset ℝ)(l r:ℝ):Finset ℝ:=X.filter (fun x=>l<x ∧ x<r)
def Window.complexity (w:Window)(X Y:Finset ℝ):ℕ:=(levels X w.l w.r).card+(levels Y w.b w.t).card
def Window.cut (w:Window)(vertical side:Bool)(l h:ℝ):Window:=
  if vertical then (if side then {w with l:=l} else {w with r:=h}) else
    (if side then {w with b:=l} else {w with t:=h})

private theorem fewer_levels (X:Finset ℝ){l r a b:ℝ}(ha:a∈levels X l r)
    (hb:b∈levels X l r){v w:ℝ}(av:a<v)(_vw:v<w)(wb:w<b):
    (levels X l w).card<(levels X l r).card ∧ (levels X v r).card<(levels X l r).card:=by
  obtain ⟨_,al,_⟩:=Finset.mem_filter.mp ha
  obtain ⟨_,_,br⟩:=Finset.mem_filter.mp hb
  constructor
  · apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
    · intro x hx
      obtain ⟨xi,xa,xb⟩:=Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨xi,xa,xb.trans (wb.trans br)⟩
    intro eq
    have inB:=eq.symm ▸ hb
    exact (wb.not_gt (Finset.mem_filter.mp inB).2.2)
  · apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
    · intro x hx
      obtain ⟨xi,xa,xb⟩:=Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨xi,al.trans (av.trans xa),xb⟩
    intro eq
    have inA:=eq.symm ▸ ha
    exact (av.not_gt (Finset.mem_filter.mp inA).2.1)

private theorem split_level (X extra:Finset ℝ)(S:Set ℝ)(count:S.Countable){l r:ℝ}
    (many:1<(levels X l r).card):
    ∃a b δ:ℝ,l<a ∧ a<b ∧ b<r ∧ a∉S ∧ b∉S ∧ 0<δ ∧ 4*δ<b-a ∧
      (∀x∈extra,3*δ< |a-x| ∧ 3*δ< |b-x|) ∧
      (levels X l b).card<(levels X l r).card ∧ (levels X a r).card<(levels X l r).card:=by
  obtain ⟨u,hu,v,hv,uv⟩:=Finset.one_lt_card.mp many
  have two:∃x y,x∈levels X l r ∧ y∈levels X l r ∧ x<y:=
    uv.lt_or_gt.elim (fun h=>⟨u,v,hu,hv,h⟩) (fun h=>⟨v,u,hv,hu,h⟩)
  obtain ⟨x,y,xin,yin,xy⟩:=two
  obtain ⟨a,b,δ,la,al,ub,bu,ma,mb,dp,sep,clear⟩:=choose_rails xy extra S count
  have xa:x<a:=by linarith
  have by':b<y:=by linarith
  have ab:a<b:=by linarith
  have l0: l<x :=(Finset.mem_filter.mp xin).2.1
  have r0: y<r :=(Finset.mem_filter.mp yin).2.2
  exact ⟨a,b,δ,l0.trans xa,ab,by'.trans r0,ma,mb,dp,sep,clear,fewer_levels X xin yin xa ab by'⟩

/-- A stopping certificate and a strict decrease for both children.
The finite extra sets contain *both* domain and terminal levels. -/
theorem split_window (w:Window)(X Y extraX extraY:Finset ℝ)(S:Set ℝ)(count:S.Countable):
    ((levels X w.l w.r).card≤1 ∧ (levels Y w.b w.t).card≤1) ∨
    ∃(vertical:Bool)(a b δ:ℝ),
      (if vertical then w.l else w.b)<a ∧ a<b ∧ b<(if vertical then w.r else w.t) ∧
      a∉S ∧ b∉S ∧ 0<δ ∧ 4*δ<b-a ∧
      (∀x∈(if vertical then extraX else extraY),3*δ< |a-x| ∧ 3*δ< |b-x|) ∧
      ∀side,(w.cut vertical side a b).complexity X Y<w.complexity X Y :=by
  by_cases mx:1<(levels X w.l w.r).card
  · obtain ⟨a,b,δ,la,ab,br,ac,bc,dp,g,clear,sm,bg⟩:=split_level X extraX S count mx
    refine .inr ⟨true,a,b,δ,la,ab,br,ac,bc,dp,g,clear,fun side=>?_⟩
    cases side
    · exact Nat.add_lt_add_right sm _
    exact Nat.add_lt_add_right bg _
  by_cases my:1<(levels Y w.b w.t).card
  · obtain ⟨a,b,δ,la,ab,br,ac,bc,dp,g,clear,sm,bg⟩:=split_level Y extraY S count my
    refine .inr ⟨false,a,b,δ,la,ab,br,ac,bc,dp,g,clear,fun side=>?_⟩
    cases side
    · exact Nat.add_lt_add_left sm _
    exact Nat.add_lt_add_left bg _
  exact .inl ⟨le_of_not_gt mx,le_of_not_gt my⟩

#print axioms split_window
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end

