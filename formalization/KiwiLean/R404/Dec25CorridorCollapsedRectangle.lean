import KiwiLean.R404.Dec25CorridorNarrowSection
import KiwiLean.R404.Dec25CorridorPhysicalScales

/-! Any sequence of genuine finite rectangular leaf domains collapsing
to a line has vanishing crossing probability for separated terminals.
Either orientation, arbitrary rounding and either colour are simultaneous. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Filter Set MeasureTheory KiwiLean.R398.Arm KiwiLean.R404.GPSRoom
open scoped ENNReal Classical Topology

def Rect.axisLow (B:Rect)(s:Bool):ℤ:=if s then B.ylo else B.xlo
def Rect.axisHigh (B:Rect)(s:Bool):ℤ:=if s then B.yhi else B.xhi

private theorem finite_thin_slice {D P Q:Rect}(s:Bool)(a b:ℕ)
    (thin:D.axisHigh (!s)-D.axisLow (!s)≤(a:ℤ))
    (space:P.axisHigh s+2*((b:ℤ)+1)≤Q.axisLow s):
    ∃c:Site,(∀x∈P.sites,readAxis s x≤readAxis s c) ∧ (∀y∈Q.sites,readAxis s c≤readAxis s y) ∧
     (∀z∈D.sites,readAxis s z=readAxis s c→z∈boxAround c a) ∧ (∀x∈P.sites,x∉boxAround c b):=by
  cases s
  · refine ⟨(P.xhi+2*((b:ℤ)+1),D.ylo),?_,?_,?_,?_⟩
    · rintro x ⟨_,xw,_,_⟩;change x.1≤P.xhi+2*((b:ℤ)+1); change x.1≤P.xhi at xw;omega
    · rintro y ⟨yo,_,_,_⟩;exact space.trans yo
    · rintro z ⟨_,_,zl,zh⟩ eq;rw [boxAround_eq_prod]
      change z.1=P.xhi+2*((b:ℤ)+1) at eq
      change D.yhi-D.ylo≤(a:ℤ) at thin
      change (_≤z.1 ∧ z.1≤_) ∧ (_≤z.2 ∧ z.2≤_)
      dsimp only [Prod.fst,Prod.snd];omega
    · rintro x ⟨_,xh,_,_⟩ hit;rw [boxAround_eq_prod] at hit
      have l:P.xhi+2*((b:ℤ)+1)-b≤x.1:=hit.1.1;omega
  · refine ⟨(D.xlo,P.yhi+2*((b:ℤ)+1)),?_,?_,?_,?_⟩
    · rintro x ⟨_,_,_,xw⟩;change x.2≤P.yhi+2*((b:ℤ)+1); change x.2≤P.yhi at xw;omega
    · rintro y ⟨_,_,yo,_⟩;exact space.trans yo
    · rintro z ⟨zl,zh,_,_⟩ eq;rw [boxAround_eq_prod]
      change z.2=P.yhi+2*((b:ℤ)+1) at eq
      change D.xhi-D.xlo≤(a:ℤ) at thin
      change (_≤z.1 ∧ z.1≤_) ∧ (_≤z.2 ∧ z.2≤_)
      dsimp only [Prod.fst,Prod.snd];omega
    · rintro x ⟨_,_,_,xh⟩ hit;rw [boxAround_eq_prod] at hit
      have l:P.yhi+2*((b:ℤ)+1)-b≤x.2:=hit.2.1;omega

theorem collapsed_leaf_price (R:ℕ→ℝ)(rp:∀n,0 < R n)(inf:Tendsto R atTop atTop)
    (D P Q:ℕ→Rect)(s:Bool){g:ℝ}(gp:0<g)
    (thin:Tendsto (fun n=>(((D n).axisHigh (!s):ℝ)-(D n).axisLow (!s))/R n) atTop (𝓝 0))
    (space:∀ᶠ n in atTop,g<(((Q n).axisLow s:ℝ)-(P n).axisHigh s)/R n):
    Tendsto (fun n=>(siteLaw critical).real (⋃e:Bool,colourCross (D n).sites (P n).sites (Q n).sites e))
      atTop (𝓝 0):=by
  apply tendsto_order.mpr
  refine ⟨fun _ h=>Filter.Eventually.of_forall fun _=>h.trans_le measureReal_nonneg,?_⟩
  intro ε ep
  obtain ⟨M,_,cost⟩:=thin_section_budget (show 0<ε/2 by linarith)
  let t:=g/8
  let d:=t/(M+1:ℝ)
  have tp:0<t:=by dsimp [t];positivity
  have hn:0<(M+1:ℝ):=by positivity
  have dp:0<d:=div_pos tp hn
  have md:(M:ℝ)*d<t:=by
    have e:d*(M+1:ℝ)=t:=div_mul_cancel₀ _ hn.ne'
    nlinarith
  let a:=fun n=>cellsAt (R n) d
  let b:=fun n=>cellsAt (R n) t
  have aa:=cellsAt_scaled R rp inf dp.le
  have bb:=cellsAt_scaled R rp inf tp.le
  have room:2*t+0<g:=by dsimp [t];linarith
  filter_upwards [space,thin.eventually_lt aa dp,(scaled_constant R inf 20).eventually_lt aa dp,
    (aa.const_mul (M:ℝ)).eventually_lt bb md,
    (((bb.const_mul (2:ℝ)).add (scaled_constant R inf 2)).eventually_lt_const room)] with n far height large scales inner
  have hz: (D n).axisHigh (!s)-(D n).axisLow (!s)≤(a n:ℤ):=by
    exact_mod_cast ((div_lt_div_iff_of_pos_right (rp n)).mp height).le
  have plenty:20≤a n:=by exact_mod_cast ((div_lt_div_iff_of_pos_right (rp n)).mp large).le
  have s1:(M:ℝ)*((a n:ℝ)/R n)<(b n:ℝ)/R n:=scales
  rw [←mul_div_assoc] at s1
  have small:M*a n≤b n:=by exact_mod_cast ((div_lt_div_iff_of_pos_right (rp n)).mp s1).le
  have s2:2*((b n:ℝ)/R n)+2/R n<(((Q n).axisLow s:ℝ)-(P n).axisHigh s)/R n:=lt_trans inner far
  rw [←mul_div_assoc,←add_div] at s2
  have h2:2*(b n:ℤ)+2<(Q n).axisLow s-(P n).axisHigh s:=by
    exact_mod_cast (div_lt_div_iff_of_pos_right (rp n)).mp s2
  obtain ⟨c,left,right,gate,out⟩:=finite_thin_slice (D:=D n) (P:=P n) (Q:=Q n) s (a n) (b n) hz (by omega)
  exact (cost (D n).sites (P n).sites (Q n).sites s c (a n) (b n) plenty small left right gate out).trans_lt (half_lt_self ep)

#print axioms collapsed_leaf_price
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end

