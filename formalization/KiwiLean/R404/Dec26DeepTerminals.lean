import KiwiLean.R404.Dec26InteriorContour
/-! Genuine clearance for both winding anchors even when the prescribed
sharp terminal is a *corner or boundary of the board*. Place the anchor
a little way inside the clipped, wired core rather than assuming the
original endpoint is far from the deterministic outside collar. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles
open Set GPSPlane.Cutoff.Moment.Seam
open scoped Classical
noncomputable section

def pushIn (a b t:ℤ)(d:ℕ):ℤ:=max (a+d) (min (b-d) t)
def deepTip (D P:Rect)(d:ℕ):Site:=(pushIn D.xlo D.xhi P.xlo d,pushIn D.ylo D.yhi P.ylo d)

private theorem pushIn_control (a b t:ℤ)(d:ℕ)(span:2*(d:ℤ)≤b-a)(low:a≤t)(high:t≤b):
    a+d≤pushIn a b t d ∧ pushIn a b t d≤b-d ∧
    t-d≤pushIn a b t d ∧ pushIn a b t d≤t+d:=by
  simp only [pushIn,max_def,min_def]
  split_ifs <;> omega

theorem deep_box_wired (D P:Rect)(k d:ℕ)(thick:2*d≤k)(inside:P.inside D)
    (wide:2*(d:ℤ)≤D.xhi-D.xlo)(tall:2*(d:ℤ)≤D.yhi-D.ylo)
    (px:P.xlo≤P.xhi)(py:P.ylo≤P.yhi):
    (Rect.box (deepTip D P d) d).sites ⊆ core D P k:=by
  obtain ⟨lx,hx,ly,hy⟩:=inside
  have tx:=pushIn_control D.xlo D.xhi P.xlo d wide lx (px.trans hx)
  have ty:=pushIn_control D.ylo D.yhi P.ylo d tall ly (py.trans hy)
  have ik:2*(d:ℤ)≤(k:ℤ):=by exact_mod_cast thick
  rintro ⟨u,v⟩ h
  change _≤u ∧ u≤_ ∧ _≤v ∧ v≤_ at h
  dsimp only [Rect.box,deepTip] at h
  change (_≤u ∧ u≤_ ∧ _≤v ∧ v≤_) ∧ (_≤u ∧ u≤_ ∧ _≤v ∧ v≤_)
  dsimp only [Rect.grow]
  omega

theorem deep_tip_in (D P:Rect)(k d:ℕ)(thick:2*d≤k)(inside:P.inside D)
    (wide:2*(d:ℤ)≤D.xhi-D.xlo)(tall:2*(d:ℤ)≤D.yhi-D.ylo)
    (px:P.xlo≤P.xhi)(py:P.ylo≤P.yhi):deepTip D P d∈core D P k:=by
  apply deep_box_wired D P k d thick inside wide tall px py
  rw [Rect.box_sites]
  change latticeDist _ _≤d
  rw [latticeDist_self]
  omega

theorem buffered_signed_board (D P Q:Rect)(k d:ℕ)(thick:2*d≤k)
    (pin:P.inside D)(qin:Q.inside D)(wide:2*(d:ℤ)≤D.xhi-D.xlo)(tall:2*(d:ℤ)≤D.yhi-D.ylo)
    (px:P.xlo≤P.xhi)(py:P.ylo≤P.yhi)(qx:Q.xlo≤Q.xhi)(qy:Q.ylo≤Q.yhi)(ω:Config):
    (¬wireRead D P Q k false ω) ↔ ∃C:LatticeCycle,
      deepTip D Q d∉C.inside (deepTip D P d) ∧ C.vertices⊆(D.grow 1).sites ∧
      Disjoint C.vertices (core D P k∪core D Q k) ∧
      (∀z∈C.vertices, d<latticeDist (deepTip D P d) z ∧ d<latticeDist (deepTip D Q d) z) ∧
      ∀z∈C.vertices,z∈D.sites→ω z=true:=by
  rw [absent_wire_iff_white_contour D P Q k (deep_tip_in D P k d thick pin wide tall px py)
      (deep_tip_in D Q k d thick qin wide tall qx qy)]
  constructor
  · rintro ⟨C,divide,rim,off,white⟩
    refine ⟨C,divide,rim,off,?_,white⟩
    intro z hz
    constructor
    · by_contra! h
      have inside:z∈(Rect.box (deepTip D P d) d).sites:=by rw [Rect.box_sites];exact h
      exact disjoint_left.mp off hz (Or.inl (deep_box_wired D P k d thick pin wide tall px py inside))
    by_contra! h
    have inside:z∈(Rect.box (deepTip D Q d) d).sites:=by rw [Rect.box_sites];exact h
    exact disjoint_left.mp off hz (Or.inr (deep_box_wired D Q k d thick qin wide tall qx qy inside))
  rintro ⟨C,divide,rim,off,_,white⟩
  exact ⟨C,divide,rim,off,white⟩

#print axioms buffered_signed_board
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles
