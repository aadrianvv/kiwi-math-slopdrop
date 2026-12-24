import KiwiLean.R398.HalfRingBarrier
import KiwiLean.R398.PeelBanks

/-! The exact CARDY §3 one-ring conclusion from two deterministic
spatial facts. The random-set estimate is uniform for all admissible
finite domains; no RSW or arm estimate remains as a hypothesis. -/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter Metric MeasureTheory ProbabilityTheory Real
open scoped ENNReal Classical Topology
noncomputable section

namespace Pointed

variable {V : Set Site} (D : Pointed V)

def bankCenter (h : ℝ) (K : ℕ) (c : Bool) : ℂ :=
  D.map (Crosscut.anchor (D.bank h c) h K)

def bankDepth (h : ℝ) (K : ℕ) (c : Bool) : ℝ :=
  clearance V (D.bankCenter h K c)

end Pointed

/-- A chain with both endpoints rounded to the site nearest the
specified physical bank anchor. The requested widths are explicit. -/
structure RawBankChain {V : Set Site} (D : Pointed V) (h : ℝ) (K M : ℕ) where
  m : ℕ
  mp : 0 < m
  count : m ≤ M
  G : ChainGeometry m (D.belt h)
  near₀ : dist (center (G.center 0)) (D.bankCenter h K false) ≤ 1
  near₁ : dist (center (G.center (Fin.last m))) (D.bankCenter h K true) ≤ 1
  size₀ : G.size 0 = anchorScale (D.bankDepth h K false)
  size₁ : G.size (Fin.last m) = anchorScale (D.bankDepth h K true)

def RawBankChain.geometry {V : Set Site} {D : Pointed V} {h : ℝ} {K M : ℕ}
    (J : RawBankChain D h K M) (kp : 1 ≤ K) (hp : 0 < h) (hs : h ≤ 1/100)
    (mesh : D.Mesh (h/100)) (deep : ∀ c, 20000*(K:ℝ) ≤ D.bankDepth h K c) :
    BarrierGeometry V (D.belt h) D.project (D.bank h false) (D.bank h true) h K M := by
  have h1 : h ≤ 1 := by linarith only [hs]
  have mm : D.Mesh (h/12) := fun x hx z hz w hw =>
    (mesh x hx z hz w hw).trans (by linarith only [hp])
  refine ⟨J.m,J.mp,J.count,J.G,D.bankCenter h K false,D.bankCenter h K true,
    D.bankDepth h K false,D.bankDepth h K true,J.size₀,J.size₁,
    AnchorScene.of_diskMap D.toDiskMap (D.bank_norm h false) hp h1 kp mm J.near₀ (deep false),
    AnchorScene.of_diskMap D.toDiskMap (D.bank_norm h true) hp h1 kp mm J.near₁ (deep true),
    ?_,?_⟩
  · exact fun _ hx => D.patch_subset hp hs false ⟨hx.1,hx.2.2⟩
  · exact fun _ hx => D.patch_subset hp hs true ⟨hx.1,hx.2.2⟩

/-- The remaining deterministic chain construction may choose
arbitrarily large absolute clearance and count bounds depending on K. -/
def UniformBankChains : Prop :=
  ∀ (K : ℕ), 1 ≤ K → ∃ (depth : ℝ) (M : ℕ), 20000*(K:ℝ) ≤ depth ∧
    ∀ {V : Set Site}, Domain V → ∀ (D : Pointed V) {h : ℝ}, 0 < h → h ≤ 1/100 →
      D.Mesh (h/100) → (∀ c, depth ≤ D.bankDepth h K c) → Nonempty (RawBankChain D h K M)

/-- Pure planar separation, for every deterministically disjoint
color set, of a crosscut whose exposed edge midpoints are on the
two actual banks of the band. -/
def BankSeparation : Prop :=
  ∀ {V : Set Site} (D : Pointed V) {h : ℝ}, 0 < h → h ≤ 1/100 → D.Mesh (h/100) →
    ∀ {ω : Config} {B : Set Site}, Disjoint (openSites ω) B →
    ∀ {x₀ y₀ x₁ y₁ : Site}, Exposed V x₀ y₀ → Exposed V x₁ y₁ →
      dist (D.project (middle x₀ y₀)) (D.bank h false) < h/4 →
      dist (D.project (middle x₁ y₁)) (D.bank h true) < h/4 →
      Walk (B ∩ D.belt h) x₀ x₁ → ω ∉ bridge V D.coord h

theorem black_barrier_compl (sep : BankSeparation) {V : Set Site} (D : Pointed V) {h : ℝ}
    (hp : 0 < h) (hs : h ≤ 1/100) (mesh : D.Mesh (h/100)) :
    bridge V D.coord h ⊆ (blackBarrier V (D.belt h) D.project (D.bank h false) (D.bank h true) h)ᶜ := by
  rintro ω bridge_mem ⟨x₀,y₀,x₁,y₁,e₀,e₁,he₀,he₁,walk⟩
  have dis : Disjoint (openSites ω) (openSites (flipColors ω)) := Set.disjoint_left.mpr (by
    intro x hx hy
    change ω x = true at hx
    change (!ω x) = true at hy
    rw [hx] at hy
    exact Bool.false_ne_true hy)
  exact sep D hp hs mesh dis e₀ e₁ he₀ he₁ walk bridge_mem

theorem ringGap_of_bank_chains (chains : UniformBankChains) (sep : BankSeparation) : RingGap := by
  obtain ⟨p,K,rs,kp,anchor⟩ := exists_landing_parameters
  obtain ⟨depth,M,ge,geometry⟩ := chains K kp
  let β := min holder Crosscut.exponent
  let A := max 1 (100*tileConstant)
  have ap : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have ep : 0 < Crosscut.exponent := by norm_num [Crosscut.exponent]
  have bp : 0 < β := lt_min holder_pos ep
  let q := min (1/2 : ℝ) ((p^9/2)^2*p^(4*(M+1)+M))
  have pos := rs.pos
  have qp : 0 < q := lt_min (by norm_num) (by positivity)
  have qtop : q ≤ 1/2 := min_le_left _ _
  obtain ⟨L,large⟩ := eventually_atTop.mp (Crosscut.eventually_deep K depth)
  refine ⟨A,β,max 1 L,1-q,ap,bp,by linarith only [qtop],by linarith only [qp],?_⟩
  intro V dom D vL h hlow high
  have one : 1 ≤ radius V := (le_max_left _ _).trans vL
  have vlarge : L ≤ radius V := (le_max_right _ _).trans vL
  have rpos : 0 < radius V := lt_of_lt_of_le zero_lt_one one
  have hp : 0 < h := (mul_pos ap (rpow_pos_of_pos rpos _)).trans_le hlow
  have hs : h ≤ 1/100 := by linarith only [hp,high]
  have h1 : h ≤ 1 := by linarith only [hs]
  have exp : Crosscut.exponent ≥ β := min_le_right _ _
  have low : (radius V)^(-Crosscut.exponent) ≤ h :=
    (rpow_le_rpow_of_exponent_le one (neg_le_neg exp)).trans
      ((le_mul_of_one_le_left (rpow_nonneg rpos.le _) (le_max_left _ _)).trans hlow)
  have deep (c : Bool) : depth ≤ D.bankDepth h K c :=
    large (radius V) vlarge D.toDiskMap rfl (D.bank_norm h c) low h1
  have scale : localError (100*tileConstant) holder V ≤ localError A β V :=
    error_mono one (by positivity [tileConstant_pos]) (le_max_right _ _) (min_le_left _ _)
  have mm : tileConstant*radius V^(-holder) ≤ h/100 := by
    have H := scale.trans hlow
    unfold localError at H
    linarith only [H]
  have mesh : D.Mesh (h/100) := fun s sm z hz w hw =>
    (D.toDiskMap.power_mesh s sm z hz w hw).trans mm
  obtain ⟨J⟩ := geometry dom D hp hs mesh deep
  let B := J.geometry kp hp hs mesh (fun c => ge.trans (deep c))
  have Wfin : (D.belt h).Finite := dom.1.subset (fun _ hx => hx.1)
  have lower := B.lower_black Wfin rs (anchor dom B.left) (anchor dom B.right)
  have sub := black_barrier_compl sep D hp hs mesh
  have le := measureReal_mono (μ := siteLaw critical) sub
  rw [probReal_compl_eq_one_sub (blackBarrier_measurable Wfin _ _ _ _)] at le
  exact le.trans (sub_le_sub_left ((min_le_right _ _).trans lower) 1)

#print axioms ringGap_of_bank_chains

end
end KiwiLean.R398.Arm.Transform.Stop.Peel

