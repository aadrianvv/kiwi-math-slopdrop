import KiwiLean.R404.Dec26TrueLiveShoulderPrice
import KiwiLean.R404.Dec25CorridorPhysicalRectangles
/-! Unconditional native bounded microscopic terminal edits at all
sufficiently large scales. The sitewise probes and the room may change
arbitrarily with the mesh; the two ports may be sharp or singletons. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set RimRead LatticeWalkGraph MeasureTheory Filter GPSPlane.Cutoff.Moment.Seam
open KiwiLean.R404.GPSRoom KiwiLean.R398.Arm
open scoped Classical Topology
noncomputable section

theorem finite_charge_monotone (D A Z:Rect){e E:ℕ}(leq:e≤E):
    SingleMove.charge D A Z e⊆SingleMove.charge D A Z E:=by
  rintro ω ⟨col,diff⟩
  refine ⟨col,?_⟩
  intro large
  apply diff
  constructor
  · rintro ⟨x,xa,y,yz,w⟩
    apply large.mp
    have grow (K:Rect):(K.grow e).sites⊆(K.grow E).sites:=by
      rintro x ⟨f,g,h,i⟩
      change K.xlo-(e:ℤ)≤x.1 at f
      change x.1≤K.xhi+(e:ℤ) at g
      change K.ylo-(e:ℤ)≤x.2 at h
      change x.2≤K.yhi+(e:ℤ) at i
      change K.xlo-(E:ℤ)≤x.1 ∧ x.1≤K.xhi+(E:ℤ) ∧ K.ylo-(E:ℤ)≤x.2 ∧ x.2≤K.yhi+(E:ℤ)
      omega
    exact ⟨x,grow _ xa,y,grow _ yz,w⟩
  rintro ⟨x,xa,y,yz,w⟩
  exact ⟨x,A.self_grow e xa,y,Z.self_grow e yz,w⟩

theorem uniform_physical_edit_price (w:ℕ){δ:ℝ}(p:0<δ):
    ∃m:ℕ,0<m ∧ ∀ᶠ n:ℕ in atTop,∀e:ℕ,e*m≤n→boundedPortFee (siteLaw critical) (n*w) n e δ:=by
  let T:=fun n:ℕ=>((n+1:ℕ):ℝ)
  have inf:Tendsto T atTop atTop:=tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have pos:∀n,0<T n:=fun n=>by dsimp only [T];exact_mod_cast Nat.succ_pos n
  obtain ⟨m,mp,cost⟩:=((eventually_gt_atTop (0:ℕ)).and
    (physical_rectangle_ports T pos inf (w+3) (b:=1/4) (by norm_num) p)).exists
  refine ⟨m,mp,?_⟩
  filter_upwards [cost,eventually_ge_atTop (2:ℕ)] with n cal n2
  intro e big
  dsimp only at cal
  have mpos:0<(m:ℝ):=by exact_mod_cast mp
  have mny:(e:ℝ)*m≤T n:=by change (e:ℝ)*m≤((n+1:ℕ):ℝ);exact_mod_cast (show e*m≤n+1 by omega)
  have wid:e≤cellsAt (T n) (1/(m:ℝ)):=by
    apply Nat.le_floor
    rw [mul_one_div]
    exact (le_div_iff₀ mpos).mpr mny
  intro B A Z ai zi ae ze ax zx gap
  have small (K:Rect)(ks:integerSpan K (n*w)):K.smallAt (T n) (((w+3:ℕ):ℝ)-1):=by
    obtain ⟨sx,sy⟩:=ks
    have x:(K.xhi:ℝ)-K.xlo≤(n:ℝ)*w:=by exact_mod_cast sx
    have y:(K.yhi:ℝ)-K.ylo≤(n:ℝ)*w:=by exact_mod_cast sy
    have s:(n:ℝ)*w/T n<((w+3:ℕ):ℝ)-1:=by
      apply (div_lt_iff₀ (pos n)).mpr
      dsimp only [T]
      push_cast
      nlinarith only [Nat.cast_nonneg (α:=ℝ) n,Nat.cast_nonneg (α:=ℝ) w]
    exact ⟨(div_le_div_of_nonneg_right x (pos n).le).trans_lt s,
      (div_le_div_of_nonneg_right y (pos n).le).trans_lt s⟩
  obtain ⟨a,axl,axh,ayl,ayh⟩:=ae
  obtain ⟨z,zxl,zxh,zyl,zyh⟩:=ze
  have far:∀x∈A.sites,∀y∈Z.sites,2*(1/4:ℝ)<(latticeDist x y:ℝ)/T n:=by
    intro x h y k
    have ds:(n:ℝ)≤latticeDist x y:=by exact_mod_cast gap x h y k
    apply (lt_div_iff₀ (pos n)).mpr
    dsimp only [T]
    push_cast
    have lt:(2:ℝ)≤n:=by exact_mod_cast n2
    linarith
  exact (measureReal_mono (finite_charge_monotone B A Z wid)).trans_lt
    (cal B A Z ai zi (axl.trans axh) (ayl.trans ayh) (zxl.trans zxh) (zyl.trans zyh)
      (small _ ax) (small _ zx) far)

theorem fixed_physical_edit_price (w e:ℕ){δ:ℝ}(p:0<δ):
    ∀ᶠ n:ℕ in atTop,boundedPortFee (siteLaw critical) (n*w) n e δ:=by
  obtain ⟨m,_,price⟩:=uniform_physical_edit_price w p
  filter_upwards [price,eventually_ge_atTop (e*m)] with n ok good
  exact ok e good

#print axioms uniform_physical_edit_price
#print axioms fixed_physical_edit_price
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
