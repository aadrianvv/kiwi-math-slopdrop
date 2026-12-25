import KiwiLean.R404.Dec25CorridorCanonicalDomain
import KiwiLean.R404.Dec25CorridorTerminalGauge

/-! A genuinely moving leaf has deterministic *fixed physical domain*
brackets. For the lower canonical room we only use enclosure and
convergence of its true exposed dual sides to the boundary. The upper
canonical room only needs enclosure. No stochastic coupling of domains
or Hausdorff continuity of a crossing event is used. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Set Filter Metric
open scoped Topology

theorem aboutRect_increasing {c a b:ℝ×ℝ}(kernel:aboutKernel c a b){s t:ℝ}(st:s≤t):
    aboutRect c a b s ⊆ aboutRect c a b t:=by
  rintro z ⟨⟨xl,xh⟩,yl,yh⟩
  obtain ⟨xw,xe,yw,ye⟩:=kernel
  exact ⟨⟨lt_of_le_of_lt (add_le_add (le_refl c.1) (mul_le_mul_of_nonpos_right st (sub_nonpos.mpr xw.le))) xl,
      lt_of_lt_of_le xh (add_le_add (le_refl c.1) (mul_le_mul_of_nonneg_right st (sub_nonneg.mpr xe.le)))⟩,
    lt_of_le_of_lt (add_le_add (le_refl c.2) (mul_le_mul_of_nonpos_right st (sub_nonpos.mpr yw.le))) yl,
    lt_of_lt_of_le yh (add_le_add (le_refl c.2) (mul_le_mul_of_nonneg_right st (sub_nonneg.mpr ye.le)))⟩

private theorem stretched_kernel {c a b:ℝ×ℝ}(kernel:aboutKernel c a b){s:ℝ}(hp:0<s):
    aboutKernel c (stretch c a s) (stretch c b s):=by
  obtain ⟨xl,xh,yl,yh⟩:=kernel
  change _+s*(_-_)<_ ∧ _<_+s*(_-_) ∧ _+s*(_-_)<_ ∧ _<_+s*(_-_)
  exact ⟨lt_of_sub_neg (by linarith only [mul_neg_of_pos_of_neg hp (sub_neg.mpr xl)]),
    lt_of_sub_neg (by linarith only [mul_pos hp (sub_pos.mpr xh)]),
    lt_of_sub_neg (by linarith only [mul_neg_of_pos_of_neg hp (sub_neg.mpr yl)]),
    lt_of_sub_neg (by linarith only [mul_pos hp (sub_pos.mpr yh)])⟩

private theorem single_rectangle (c a b:ℝ×ℝ)(s:ℝ):
    rectUnion (fun _:Unit=>stretch c a s) (fun _:Unit=>stretch c b s)=aboutRect c a b s:=by
  simp only [rectUnion,iUnion_const];rfl

private theorem single_scaled_rectangle (c a b:ℝ×ℝ)(s t:ℝ):
    aboutUnion c (fun _:Unit=>stretch c a s) (fun _:Unit=>stretch c b s) t=aboutRect c a b (s*t):=by
  simp only [aboutUnion,iUnion_const,aboutRect,scaleAxis,stretch]
  ring_nf

theorem finite_rectangle_brackets (R:ℕ→ℝ)(rp:∀n,0 < R n)(inf:Tendsto R atTop atTop)
    (D:ℕ→Rect)(c a b:ℝ×ℝ)(kernel:aboutKernel c a b)(axis:PortLimit R D a b)
    {δ:ℝ}(dp:0<δ)(db:δ<1/2)(L U:ℕ→Set Site)(fl:∀n,(L n).Finite)
    (ll:∀ᶠ n in atTop,axialAt (R n) ⁻¹' aboutRect c a b (1-2*δ)⊆L n)
    (ul:∀ᶠ n in atTop,axialAt (R n) ⁻¹' aboutRect c a b (1+2*δ)⊆U n)
    (wall:∀ε:ℝ,0<ε→∀ᶠ n in atTop,∀w∈domainDual (L n) (R n),
      ∃z∈frontier (nativeAxes ⁻¹' aboutRect c a b (1-2*δ)),dist w z<ε):
    ∀ᶠ n in atTop,L n⊆(D n).sites ∧ (D n).sites ⊆ U n:=by
  let s:=1-2*δ
  have sp:0<s:=by dsimp only [s];linarith
  let lo:=fun _:Unit=>stretch c a s
  let hi:=fun _:Unit=>stretch c b s
  have equ:rectUnion lo hi=aboutRect c a b s:=single_rectangle ..
  have en:∀ᶠ n in atTop,axialAt (R n) ⁻¹' rectUnion lo hi ⊆ L n:=equ.symm ▸ ll
  have near:∀ε:ℝ,0<ε→∀ᶠ n in atTop,∀w∈domainDual (L n) (R n),
      ∃z∈frontier (nativeAxes ⁻¹' rectUnion lo hi),dist w z<ε:=equ.symm ▸ wall
  have low:=canonical_domain_sandwich lo hi c (fun _=>stretched_kernel kernel sp)
     R rp inf L fl en near (show 0<δ/2 by linarith)
  have oldx:=axis_about_kernel R rp _ _ _ _ _ kernel.1 kernel.2.1 axis.xl axis.xh δ dp
  have oldy:=axis_about_kernel R rp _ _ _ _ _ kernel.2.2.1 kernel.2.2.2 axis.yl axis.yh δ dp
  have order:s*(1+δ/2)≤1-δ:=by dsimp [s];nlinarith only [dp,sq_nonneg δ]
  filter_upwards [low,ul,oldx,oldy] with n small big xfit yfit
  constructor
  · intro z hz
    have zs:=small.2 hz
    change axialAt (R n) z∈aboutUnion c lo hi (1+δ/2) at zs
    rw [single_scaled_rectangle] at zs
    have w:=aboutRect_increasing kernel order zs
    exact ⟨(xfit z.1).1 w.1 |>.1,(xfit z.1).1 w.1 |>.2,(yfit z.2).1 w.2⟩
  · rintro z ⟨xl,xh,yl,yh⟩;apply big
    apply aboutRect_increasing kernel (show 1+δ≤1+2*δ by linarith)
    exact ⟨(xfit z.1).2 ⟨xl,xh⟩,(yfit z.2).2 ⟨yl,yh⟩⟩

#print axioms finite_rectangle_brackets
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end

