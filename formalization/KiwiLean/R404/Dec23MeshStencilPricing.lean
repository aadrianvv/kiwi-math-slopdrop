import KiwiLean.R404.Dec23BuildOrdinaryDeck
import KiwiLean.R404.Dec23PhysicalNormalizedSparse
import KiwiLean.R404.Dec23FixedSignedDataset
import KiwiLean.R404.Dec23SparseLatticeScales
/-! An explicitly finite rank-independent vector of ordinary separated
disks and critical proper-annulus area masses approximates an authentic
tilted root-volume test. The larger windows and small spacing are selected
once, then unchanged as the Bernoulli lattice mesh tends to zero. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm Pivotal HeavyRim
open scoped ENNReal symmDiff Classical Topology

theorem physical_stencil_price {M:ℕ}{R β U γ h e H A K E L crop:ℝ}{m s t:ℕ}
    (rp:0<R)(bp:0<β)(gp:0<γ)(hp:0<h)(A0:0≤A)(K0:0≤K)(lp:0≤L)
    (bsmall:38*β≤1)(gsmall:γ≤β)(bR:2≤β*R)(gR:12≤γ*R)(um:1000+β+20*A≤U)
    (he:2*h≤e)(eH:e≤H)(Hγ:H≤γ/32)(size:U/(2*h)+1≤(M:ℝ))
    (inner:4*H*R≤((s-1:ℕ):ℝ))(sp:0<s)(st:s≤t)(room:4*(t:ℝ)<γ*R)
    (p:Icc (0:ℝ) 1)(φ:ℝ→ℝ)(hc:Continuous φ)(zero:φ 0=0)(unit:∀a,0≤φ a ∧ φ a≤1)
    (lip:∀a b,|φ a-φ b|≤L*|a-b|)(cut:∀j:ℕ,m≤j→φ (R^(-volumeExponent)*(j:ℝ))=0)
    (arms:∀x:Site,∀j:ℕ,0<j→(j:ℝ)≤R→(siteLaw p).real (fullPlaneArm x j)≤K*(j:ℝ)^(-armExponent))
    (cropped:R^armExponent*(siteLaw p).real {w|fullStatistic (cropCode m) w≠boxStatistic (cropCode m) ⌊A*R⌋₊ w}≤crop)
    (occ:∀Z:Finset Site,R^(-volumeExponent)*(∫v,occupationError Z p (γ*R) s t v ∂shortcutUniformProduct)≤((Z.card:ℝ)/R^2)*E):
    let S:SignedAreaStencil:=⟨M,h,β,U,γ,H⟩
    |R^armExponent*(∫w,fullStatistic (fun j=>φ (R^(-volumeExponent)*(j:ℝ))) w ∂siteLaw p)-
      (R^2/((S.roots R).card:ℝ))*(∫v,S.probe hc (S.observe e R p v) ∂shortcutUniformProduct)|≤
      crop+|E|+2*((400*coreSecondConstant K)*β^(2*volumeExponent-2))+
       (L/4)*(14400*(U/β)^2)*|E|+L*((armPairConstant K*8)*((16*γ)^(2-2*armExponent)+(38*β)^(2-2*armExponent))):=by
  intro S
  let I:=S.roots R;let W:=S.crop R
  let n:=⌊β*R⌋₊;let N:=⌈35*β*R⌉₊;let F:=⌈12*γ*R⌉₊
  let idx:=deckIndex M R h
  have Up:0<U:=by linarith only [um,bp,A0]
  have bu:β≤U:=by linarith only [um,A0]
  have H0:0≤H:=(show 0≤2*h by positivity).trans (he.trans eH)
  have Hg:H≤γ:=by linarith only [Hγ,gp]
  have normW (z:Site)(zw:z∈W):‖scaledEquilateral R z‖≤U:=scaled_root_norm Up rp zw
  have own (z:Site)(zw:z∈W): z∈locatedDisk R (S.cs (idx z)) e:=fixed_deck_contains_every_site hp he Up.le size (normW z zw)
  have inc:I⊆W:=fun z zi=>(in_real_root_core 0 z Up.le rp).mpr (((in_real_root_core 0 z bp.le rp).mp zi).trans (mul_le_mul_of_nonneg_right bu rp.le))
  have choices:=actual_collar_choices (e:=H) rp bp gp (by linarith only [bR]) (by linarith only [gR]) (Hg.trans gsmall) Hg
  have nr:(n:ℝ)≤β*R:=Nat.floor_le (mul_nonneg bp.le rp.le)
  have np:0<n:=((Nat.le_floor_iff (mul_pos bp rp).le).mpr (by norm_num;linarith only [bR]):1≤n)
  have frame:occupiedRim (boxAround 0 N)⊆(W:Set Site):=by
    intro z hz
    have low:latticeDist 0 z≤N:=hz.1
    have hi:(N:ℝ)<35*β*R+1:=Nat.ceil_lt_add_one (by positivity)
    have Uwide:720*β≤U:=by linarith only [um,bsmall,A0,bp]
    apply (in_real_root_core 0 z Up.le rp).mpr
    have C:(latticeDist 0 z:ℝ)≤(N:ℝ):=by exact_mod_cast low
    linarith only [C,hi,bR,mul_le_mul_of_nonneg_right Uwide rp.le]
  have small:4*e*R≤((s-1:ℕ):ℝ):=(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left eH (by norm_num:(0:ℝ)≤4)) rp.le).trans inner
  have wide:2*R*(16*β+e)≤N:=(mul_le_mul_of_nonneg_left (add_le_add_left eH _) (mul_nonneg (by norm_num) rp.le)).trans choices.2.1
  obtain ⟨D,idD,qD,actD,farD,jD,edgeD⟩:=build_ordinary_site_deck W I inc idx S.cs rp eH small wide
    (by linarith only [bp,gsmall,eH,Hg]:β+3*e+2*γ≤16*β) choices.2.2.1 own (fun _ z=>scaled_root_norm bp rp z) frame
  have remote:∀z∈I,∀y∈finiteTerminalUnion D.J D.Q,3*n≤latticeDist z y:=by
    rw [jD,qD]
    intro z zi y inB
    apply remote_radius_cost rp _ S.cs Finset.univ (scaled_root_norm bp rp zi) y inB
    have H':6*(n:ℝ)≤(16*β-β-H)*R:=choices.2.2.2.2.2
    exact H'.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left eH _) rp.le)
  have goalArms (x:Site)(j:ℕ)(jp:0<j)(limit:j≤max (3*n) (max F (n/20+N))):
      (siteLaw p).real (fullPlaneArm x j)≤K*(j:ℝ)^(-armExponent):=by
    apply arms x j jp
    have tri:(3*n:ℝ)≤R:=by linarith only [nr,bsmall,mul_le_mul_of_nonneg_right bsmall rp.le,bp,rp]
    have jf:(F:ℝ)≤R:=by
      have E:(F:ℝ)+1≤14*γ*R:=choices.2.2.2.1
      linarith only [E,mul_le_mul_of_nonneg_right gsmall rp.le,mul_le_mul_of_nonneg_right bsmall rp.le,mul_pos bp rp]
    have jn:(↑(n/20+N:ℕ):ℝ)≤R:=by
      have E:(↑(n/20+N:ℕ):ℝ)+1≤38*β*R:=choices.2.2.2.2.1
      linarith only [E,mul_le_mul_of_nonneg_right bsmall rp.le]
    have lb:(j:ℝ)≤max (3*(n:ℝ)) (max (F:ℝ) (↑(n/20+N:ℕ):ℝ)):=by exact_mod_cast limit
    exact lb.trans (max_le tri (max_le jf jn))
  let G:=oldCircleGate S.cs idx R (2*γ/3)
  obtain ⟨gm,gate⟩:=frozen_circle_read S.cs idx rp (by linarith only [gR]:8≤R*(2*γ/3))
    (by linarith only [eH,Hγ]:e≤(2*γ/3)/16) W own
  have lrg:=full_crop_fits rp bp Up A0 (by linarith only [um]:β+20*A≤U)
  have BN:(F:ℝ)+1≤16*γ*R:=by linarith only [choices.2.2.2.1,mul_pos gp rp]
  have raw:=normalized_finite_deck_mean W 0 np rp nr K0 (show (0:ℝ)≤16*γ by positivity) (show (0:ℝ)≤38*β by positivity)
    BN choices.2.2.2.2.1 D inc G gm sp st room gate lp φ zero unit lip lrg cut choices.1 remote p goalArms cropped occ
  simp only [idD,qD,actD,farD,jD,edgeD] at raw
  apply raw.trans
  have ratio:=actual_outer_core_ratio rp bp Up bR (bR.trans (mul_le_mul_of_nonneg_right bu rp.le))
  have wp:0≤((W.card:ℝ)/(I.card:ℝ)):=div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have bound:=mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (le_abs_self E) wp).trans (mul_le_mul_of_nonneg_right ratio (abs_nonneg E))) (div_nonneg lp (by norm_num:(0:ℝ)≤4))
  linarith only [bound,le_abs_self E]

#print axioms physical_stencil_price
end KiwiLean.R404.Triangular.RecordCross
end
