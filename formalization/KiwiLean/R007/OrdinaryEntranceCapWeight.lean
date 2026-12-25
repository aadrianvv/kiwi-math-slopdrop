import KiwiLean.R007.GenuineFiniteEntrance
import KiwiLean.R007.OrdinaryTrueEntrancePrice
/-! An actual finite entrance cap has an explicit, uniform, temperature-
independent candidate limit: the exponential threshold of its original
nonnegative unrounded marks. All cuts use one fresh positive letter.
No continuity of the particular Borel white-to-exponential decoder and
no independence from the retained wall are needed for this estimate. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.FreshSeed
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.R007.BlockApprox
open KiwiLean.R007.Switch.Low KiwiLean.R007.Switch KiwiLean.R007.BlockFourier

theorem finite_threshold_robust {ι:Type*}(s:Finset ι)(non:s.Nonempty)(f g:ι→ℝ)(δ:ℝ)
    (close:∀i∈s,|f i-g i|≤δ):|s.sup' non f-s.sup' non g|≤δ:=by
  have one:s.sup' non f≤s.sup' non g+δ:=by
    apply (Finset.sup'_le_iff non f).2
    intro i hi
    have H: g i≤s.sup' non g:=Finset.le_sup' g hi
    linarith only [H,(abs_le.mp (close i hi)).2]
  have two:s.sup' non g≤s.sup' non f+δ:=by
    apply (Finset.sup'_le_iff non g).2
    intro i hi
    have H: f i≤s.sup' non f:=Finset.le_sup' f hi
    linarith only [H,(abs_le.mp (close i hi)).1]
  exact abs_le.mpr ⟨by linarith only [two],by linarith only [one]⟩

theorem true_finite_entrance_weight {n:ℕ}{M:ℝ}(mp:0<M)(s:Finset ℕ)(non:s.Nonempty)
    (x y:Fin n→ℝ)(xp:∀i,0≤x i)(yp:∀i,0≤y i)(bar limit:ℕ→ℝ)
    {δ:ℝ}(near:∀k∈s,|bar k-limit k|≤δ):
    let a:=fun i:Fin n=>((i.val:ℝ)+1)/M
    let arrays:=((fun i=>rounded (a i) (x i)),(fun i=>rounded (a i) (y i)))
    let H:=s.sup' non fun k=>bar k-lowGap M arrays k
    let G:=s.sup' non fun k=>limit k-∑i:Fin n,cutW k i.val*(y i-x i)
    |exp (-latticeThreshold (1/M) H)-exp (-max G 0)|≤1/M+δ+(n:ℝ)^2/M:=by
  intro a arrays H G
  have bound:|H-G|≤δ+(n:ℝ)^2/M:=by
    apply finite_threshold_robust
    intro k ks
    let fc:=∑i:Fin n,cutW k i.val*(y i-x i)
    have R:|lowGap M arrays k-fc|≤(n:ℝ)^2/M:=
      actual_finite_entrance_uniform mp x y xp yp k
    have F:bar k-lowGap M arrays k-(limit k-fc)=(bar k-limit k)-(lowGap M arrays k-fc):=by ring
    change |bar k-lowGap M arrays k-(limit k-fc)|≤_
    rw [F]
    exact (abs_sub _ _).trans (add_le_add (near k ks) R)
  exact (rounded_entrance_changes (x:=H) (y:=G) (one_div_pos.mpr mp)).trans
    ((add_le_add le_rfl bound).trans_eq (by ring))
#print axioms true_finite_entrance_weight
end KiwiLean.R007.FreshSeed
