import KiwiLean.R404.Dec26GenuineCoreMargins
import KiwiLean.R404.Dec26PhysicalWindowExtent
import KiwiLean.R404.Dec26ScaleGeometry
/-! Honest construction of every ingredient of `Layout` for the
actual disjoint source rectangles: no favorable initial paint, no
unspecified graph, no geometric port condition, and neither terminal
must lie in the interior. Coordinates are normalized BEFORE choosing
the number of thin rail windows. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set GPSPlane.Cutoff.Moment.Seam
open scoped Classical
noncomputable section

def baseMag (f t:ℕ):ℕ:=2*f*t^9
def coarseRows (B f:ℕ):ℕ:=2*B*f+20
def realTip (D P:Rect)(f t:ℕ):Site:=
  deepTip (Frame.scaleRect D (baseMag f t)) (Frame.scaleRect P (baseMag f t)) (8*t^9)
def familyIndex (D P Q:Rect)(B f t:ℕ):Set Site:=
  halfIndices (coarseRows B f) (t^9) (realTip D P f t) (realTip D Q f t)
def realCenter (D P Q:Rect)(B f t:ℕ)(j:familyIndex D P Q B f t):Site:=
  halfCenter (coarseRows B f) (t^9) (realTip D P f t) (realTip D Q f t) j

theorem base_span {D:Rect}(dx:D.xlo<D.xhi)(dy:D.ylo<D.yhi)(s n:ℕ):
    (s*n:ℕ)≤(Frame.scaleRect (Frame.scaleRect D s) n).xhi-(Frame.scaleRect (Frame.scaleRect D s) n).xlo ∧
    (s*n:ℕ)≤(Frame.scaleRect (Frame.scaleRect D s) n).yhi-(Frame.scaleRect (Frame.scaleRect D s) n).ylo:=by
  have one (a b:ℤ)(h:a<b):((s*n:ℕ):ℤ)≤b*(s:ℤ)*n-a*(s:ℤ)*n:=by
    have le:(1:ℤ)≤b-a:=by omega
    have raw:=mul_le_mul_of_nonneg_right le (Int.natCast_nonneg (s*n))
    push_cast at raw ⊢
    linarith only [raw]
  exact ⟨one _ _ dx,one _ _ dy⟩

theorem base_ports {D P:Rect}(pin:P.inside D)(s:ℕ):(Frame.scaleRect P s).inside (Frame.scaleRect D s):=
  ⟨mul_le_mul_of_nonneg_right pin.1 (Int.natCast_nonneg s),
   mul_le_mul_of_nonneg_right pin.2.1 (Int.natCast_nonneg s),
   mul_le_mul_of_nonneg_right pin.2.2.1 (Int.natCast_nonneg s),
   mul_le_mul_of_nonneg_right pin.2.2.2 (Int.natCast_nonneg s)⟩
theorem base_valid {P:Rect}(v:validRect P)(s:ℕ):validRect (Frame.scaleRect P s):=
  ⟨mul_le_mul_of_nonneg_right v.1 (Int.natCast_nonneg s),mul_le_mul_of_nonneg_right v.2 (Int.natCast_nonneg s)⟩
theorem base_aligned (D:Rect)(f t:ℕ):aligned (Frame.scaleRect D (baseMag f t)) (t^9):=by
  have eq (z:ℤ):z*(baseMag f t:ℕ)=2*(z*f)*(t^9:ℕ):=by unfold baseMag;push_cast;ring
  exact ⟨⟨D.xlo*f,eq _⟩,⟨D.xhi*f,eq _⟩,⟨D.ylo*f,eq _⟩,⟨D.yhi*f,eq _⟩⟩
theorem many_scale {f t:ℕ}(coarse:50≤f)(n:ℕ):
    60*(n*t^9)≤baseMag f t*n:=by
  calc 60*(n*t^9)=60*(t^9*n):=by ring
       _≤(2*f)*(t^9*n):=Nat.mul_le_mul_right _ (by omega)
       _=baseMag f t*n:=by unfold baseMag;ring

theorem board_extent {D:Rect}{B f t:ℕ}(bd:coordBound D B)(tp:0<t){n:ℕ}(np:0<n):
    ∀z∈((Frame.scaleRect (Frame.scaleRect D (baseMag f t)) n).grow 1).sites,
      latticeDist (halfShift (n*t^9)) z≤coarseRows B f*(2*(n*t^9)):=by
  apply dilation_extent _ (coord_scaled D B (baseMag f t) bd) _ np
  have t1:1≤t^9:=Nat.one_le_pow 9 t tp
  have nom:B*(baseMag f t)=(2*B*f)*t^9:=by unfold baseMag;ring
  rw [nom]
  calc _≤(2*B*f+2)*t^9:=by rw [Nat.add_mul];omega
       _≤(coarseRows B f)*t^9:=Nat.mul_le_mul_right _ (by unfold coarseRows;omega)
       _≤(coarseRows B f)*(2*t^9):=Nat.mul_le_mul_left _ (by omega)

theorem real_family_layout {D P Q:Rect}{B f t n:ℕ}(bd:coordBound D B)(dx:D.xlo<D.xhi)(dy:D.ylo<D.yhi)
    (vp:validRect P)(vq:validRect Q)(pin:P.inside D)(qin:Q.inside D)(off:Disjoint P.sites Q.sites)
    (coarse:50≤f)(tp:2≤t)(np:2≤n):
    let s:=baseMag f t; let ds:=Frame.scaleRect D s; let ps:=Frame.scaleRect P s; let qs:=Frame.scaleRect Q s
    let m:=t^9; let h:=n*t^8-1; let x:=realTip D P f t; let y:=realTip D Q f t
    Layout (Frame.scaleRect ds n) (Frame.scaleRect ps n) (Frame.scaleRect qs n)
      (fun j=>magnify n (realCenter D P Q B f t j)) (magnify n x) (magnify n y)
      (8*m+1) (2*(n*m)) n h (16*(n*m)) (n*m) (27*(n*m)):=by
  dsimp only
  let s:=baseMag f t
  let m:=t^9
  let d:=2*(n*m)
  let h:=n*t^8-1
  let k:=16*(n*m)
  let hard:=hardWidth k n h d
  let dn:=Frame.scaleRect (Frame.scaleRect D s) n
  let pn:=Frame.scaleRect (Frame.scaleRect P s) n
  let qn:=Frame.scaleRect (Frame.scaleRect Q s) n
  have posn:0<n:=by omega
  have post:0<t:=by omega
  have pm:0<m:=pow_pos post _
  have product:0<n*m:=Nat.mul_pos posn pm
  have complete:=chart_scale_geometry np tp
  dsimp only at complete
  obtain ⟨nn,fine,count,all,low,cover,sep,tr,thick,cost⟩:=complete
  have hh:h+1=n*t^8:=by have yes:=Nat.mul_pos posn (pow_pos post 8);dsimp [h];omega
  have e:hard=24*(n*m)+n+n*t^8:=by dsimp only [hard,hardWidth,midWidth];rw [hh];unfold k d;omega
  have less:hard<27*(n*m):=e.trans_lt cost
  have Nwide:60*(n*m)≤s*n:=many_scale coarse n
  have gap:2*hard+1<s*n:=by omega
  have far:Disjoint (core dn pn hard) (core dn qn hard) ∧
      ∀a∈core dn pn hard,∀b'∈core dn qn hard,¬adjacent a b':=by
    simpa only [pn,qn,same_scaled_window] using (dilated_cores_apart (D:=dn) vp vq off gap)
  have stays:pn.inside dn:=base_ports (base_ports pin s) n
  have stays':qn.inside dn:=base_ports (base_ports qin s) n
  have rp':validRect pn:=base_valid (base_valid vp s) n
  have rq':validRect qn:=base_valid (base_valid vq s) n
  have dims:((s*n:ℕ):ℤ)≤dn.xhi-dn.xlo ∧ ((s*n:ℕ):ℤ)≤dn.yhi-dn.ylo:=base_span dx dy s n
  have nw:(60:ℤ)*(↑(n*m):ℤ)≤((s*n:ℕ):ℤ):=by exact_mod_cast Nwide
  have wide:2*(↑(4*d):ℤ)≤dn.xhi-dn.xlo ∧ 2*(↑(4*d):ℤ)≤dn.yhi-dn.ylo:=by
    dsimp only [d];push_cast at dims nw ⊢;constructor <;> omega
  have deep_span:4*(d:ℤ)<dn.xhi-dn.xlo ∧ 4*(d:ℤ)<dn.yhi-dn.ylo:=by
    dsimp only [d] at wide ⊢; push_cast at wide ⊢;constructor <;> omega
  have anchor (U:Rect):magnify n (realTip D U f t)=
      deepTip dn (Frame.scaleRect (Frame.scaleRect U s) n) (4*d):=by
    have rad:4*d=n*(8*m):=by dsimp only [d];ring
    rw [rad,deep_tip_scaled]
    rfl
  have thickK:2*(4*d)≤k:=thick
  have thickH:2*(4*d)≤hard:=by rw [e];dsimp only [d];omega
  have main:=half_grid_layout (Frame.scaleRect D s) (Frame.scaleRect P s) (Frame.scaleRect Q s)
    (realTip D P f t) (realTip D Q f t) (K:=coarseRows B f) (m:=m) (n:=n) (N:=8*m+1)
    (r:=n) (h:=h) (k:=k) (b:=n*m) (R:=27*(n*m)) posn pm (base_aligned D f t) tr
    ⟨nn,fine,count,all,low,cover,sep⟩ deep_span ⟨stays,stays'⟩
    ⟨(anchor P) ▸ deep_tip_in dn pn k (4*d) thickK stays wide.1 wide.2 rp'.1 rp'.2,
     (anchor Q) ▸ deep_tip_in dn qn k (4*d) thickK stays' wide.1 wide.2 rq'.1 rq'.2⟩
    ⟨(anchor P) ▸ deep_box_wired dn pn hard (4*d) thickH stays wide.1 wide.2 rp'.1 rp'.2,
     (anchor Q) ▸ deep_box_wired dn qn hard (4*d) thickH stays' wide.1 wide.2 rq'.1 rq'.2⟩
    less far.1 far.2 (board_extent bd post posn)
  exact main

#print axioms real_family_layout
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
