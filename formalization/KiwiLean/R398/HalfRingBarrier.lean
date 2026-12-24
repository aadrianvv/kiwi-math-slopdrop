import KiwiLean.R398.HalfRingChain
import KiwiLean.R398.PeelScenePower

/-! A finite critical RSW chain provides a literal black barrier,
with exposed midpoint endpoints. Ring blocking then uses only
deterministic chart geometry and the bank-separation statement. -/

namespace KiwiLean.R398.Arm

open KiwiLean.R404.Triangular Set Metric MeasureTheory ProbabilityTheory
open Transform.Stop.Peel
open scoped ENNReal Classical
noncomputable section

namespace ChainGeometry

variable {m : ℕ} {W : Set Site} (G : ChainGeometry m W)

def Fits (i : Fin (m+1)) (ω : Config) (C : LatticeCycle) : Prop :=
  C.Surrounds (G.center i) ∧ ∀ x ∈ C.vertices,
    38*G.size i < latticeDist (G.center i) x ∧
    latticeDist (G.center i) x ≤ 40*G.size i ∧ x ∈ openSites ω

theorem connects {ω : Config} (mp : 0 < m) (H : ω ∈ G.tests)
    {A B : LatticeCycle} (L : G.Fits 0 ω A) (R : G.Fits (Fin.last m) ω B)
    {u v : Site} (hu : u ∈ A.vertices) (hv : v ∈ B.vertices) :
    Walk (openSites ω ∩ W) u v := by
  have ends : (0 : Fin (m+1)) ≠ Fin.last m := by
    intro eq
    have := congrArg Fin.val eq
    simp at this
    omega
  have available : ∀ i, ∃ C : LatticeCycle,
      G.Fits i ω C ∧ (i=0 → C=A) ∧ (i=Fin.last m → C=B) := by
    intro i
    by_cases h : i=0
    · subst i
      exact ⟨A,L,fun _ => rfl,fun e => (ends e).elim⟩
    by_cases h' : i=Fin.last m
    · subst i
      exact ⟨B,R,fun e => (h e).elim,fun _ => rfl⟩
    obtain ⟨C,hC⟩ := (show ω ∈ G.contour i from mem_iInter.mp H.1 i)
    exact ⟨C,hC,fun e => (h e).elim,fun e => (h' e).elim⟩
  choose C fits first last using available
  have mem (i : Fin (m+1)) : (C i).vertex 0 ∈ (C i).vertices := ⟨0,rfl⟩
  have lift (i : Fin (m+1)) : (C i).vertices ⊆ openSites ω ∩ W :=
    fun s hs => let h := (fits i).2 s hs; ⟨h.2.2,G.circle_room i h.2.1⟩
  have start : Walk (openSites ω ∩ W) u ((C 0).vertex 0) := by
    have hu' : u ∈ (C 0).vertices := by rwa [first 0 rfl]
    exact ((C 0).vertices_connected hu' (mem 0)).mono (lift 0)
  have step (i : Fin m) : Walk (openSites ω ∩ W) ((C i.castSucc).vertex 0) ((C i.succ).vertex 0) :=
    G.connect_pair i (mem_iInter.mp H.2 i) (fits i.castSucc).1 (fits i.succ).1
      (fits i.castSucc).2 (fits i.succ).2 (mem _) (mem _)
  have reach (i : Fin (m+1)) : Walk (openSites ω ∩ W) u ((C i).vertex 0) :=
    Fin.induction start (fun i ih => ih.trans (step i)) i
  have hv' : v ∈ (C (Fin.last m)).vertices := by rwa [last (Fin.last m) rfl]
  exact (reach (Fin.last m)).trans
    (((C (Fin.last m)).vertices_connected (mem _) hv').mono (lift (Fin.last m)))

end ChainGeometry

def openBarrier (V W : Set Site) (P : ℂ → ℂ) (b₀ b₁ : ℂ) (h : ℝ) : Set Config :=
  {ω | ∃ x₀ y₀ x₁ y₁ : Site, Exposed V x₀ y₀ ∧ Exposed V x₁ y₁ ∧
    dist (P (middle x₀ y₀)) b₀ < h/4 ∧ dist (P (middle x₁ y₁)) b₁ < h/4 ∧
    Walk (openSites ω ∩ W) x₀ x₁}

def blackBarrier (V W : Set Site) (P : ℂ → ℂ) (b₀ b₁ : ℂ) (h : ℝ) : Set Config :=
  flipColors ⁻¹' openBarrier V W P b₀ b₁ h

theorem openBarrier_local (V W : Set Site) (P : ℂ → ℂ) (b₀ b₁ : ℂ) (h : ℝ) :
    SiteLocal W (openBarrier V W P b₀ b₁ h) := by
  intro ω ν he
  have tr {ω' ν' : Config} (eq : ∀ x ∈ W, ω' x = ν' x) :
      ω' ∈ openBarrier V W P b₀ b₁ h → ν' ∈ openBarrier V W P b₀ b₁ h := by
    rintro ⟨x₀,y₀,x₁,y₁,e₀,e₁,h₀,h₁,path⟩
    have sub : openSites ω' ∩ W ⊆ openSites ν' ∩ W :=
      fun x hx => ⟨(eq x hx.2).symm.trans hx.1,hx.2⟩
    exact ⟨x₀,y₀,x₁,y₁,e₀,e₁,h₀,h₁,path.mono sub⟩
  exact ⟨tr he,tr (fun x hx => (he x hx).symm)⟩

theorem blackBarrier_measurable {V W : Set Site} (fin : W.Finite)
    (P : ℂ → ℂ) (b₀ b₁ : ℂ) (h : ℝ) : MeasurableSet (blackBarrier V W P b₀ b₁ h) :=
  ((openBarrier_local V W P b₀ b₁ h).measurableSet fin).preimage measurable_flipColors

/-- Only geometric data: no crossing probabilities, no connectivity
assertion about a random configuration, and no inferred boundary
points. Either bank provides a physical anchor with a chart exit. -/
structure BarrierGeometry (V W : Set Site) (P : ℂ → ℂ) (b₀ b₁ : ℂ)
    (h : ℝ) (K M : ℕ) where
  m : ℕ
  mp : 0 < m
  count : m ≤ M
  G : ChainGeometry m W
  z₀ : ℂ
  z₁ : ℂ
  d₀ : ℝ
  d₁ : ℝ
  size₀ : G.size 0 = anchorScale d₀
  size₁ : G.size (Fin.last m) = anchorScale d₁
  left : AnchorScene V (G.center 0) z₀ d₀ P b₀ h K
  right : AnchorScene V (G.center (Fin.last m)) z₁ d₁ P b₁ h K
  room₀ : anchorPatch V z₀ d₀ P b₀ h ⊆ W
  room₁ : anchorPatch V z₁ d₁ P b₁ h ⊆ W

namespace BarrierGeometry

variable {V W : Set Site} {P : ℂ → ℂ} {b₀ b₁ : ℂ} {h : ℝ} {K M : ℕ}
    (J : BarrierGeometry V W P b₀ b₁ h K M)

def event₀ := LandedAnchor V (J.G.center 0) J.z₀ J.d₀ P b₀ h
def event₁ := LandedAnchor V (J.G.center (Fin.last J.m)) J.z₁ J.d₁ P b₁ h

theorem subset_barrier : J.event₀ ∩ (J.event₁ ∩ J.G.tests) ⊆ openBarrier V W P b₀ b₁ h := by
  rintro ω ⟨⟨A,hA,L,a,ha,x₀,y₀,e₀,p₀,w₀⟩,⟨B,hB,R,b,hb,x₁,y₁,e₁,p₁,w₁⟩,tests⟩
  have L' : J.G.Fits 0 ω A := by
    refine ⟨hA,fun u hu => ?_⟩
    rw [J.size₀]
    obtain ⟨lo,hi,open_mem,near⟩ := L u hu
    exact ⟨lo,hi,open_mem⟩
  have R' : J.G.Fits (Fin.last J.m) ω B := by
    refine ⟨hB,fun u hu => ?_⟩
    rw [J.size₁]
    obtain ⟨lo,hi,open_mem,near⟩ := R u hu
    exact ⟨lo,hi,open_mem⟩
  have join := J.G.connects J.mp tests L' R' ha hb
  exact ⟨x₀,y₀,x₁,y₁,e₀,e₁,p₀,p₁, (walk_reverse (w₀.mono (inter_subset_inter_right _ J.room₀))).trans
    (join.trans (w₁.mono (inter_subset_inter_right _ J.room₁)))⟩

theorem lower_open (fin : W.Finite) {p : ℝ} (rs : StripRSW p)
    (L : p^9/2 ≤ (siteLaw critical).real J.event₀)
    (R : p^9/2 ≤ (siteLaw critical).real J.event₁) :
    (p^9/2)^2 * p^(4*(M+1)+M) ≤ (siteLaw critical).real (openBarrier V W P b₀ b₁ h) := by
  let μ := siteLaw critical
  let q := p^9/2
  have p1 := (rs.lower 1 le_rfl).trans measureReal_le_one
  have q0 : 0 ≤ q := div_nonneg (pow_nonneg rs.pos.le _) (by norm_num)
  have T : p^(4*(M+1)+M) ≤ μ.real J.G.tests := by
    apply le_trans _ (J.G.tests_lower fin rs)
    exact pow_le_pow_of_le_one rs.pos.le p1 (by have := J.count; omega)
  have a : SiteLocal W J.event₀ := (landedAnchor_local _ _ _ _ _ _ _).mono J.room₀
  have b : SiteLocal W J.event₁ := (landedAnchor_local _ _ _ _ _ _ _).mono J.room₁
  have ua : IsUpperSet J.event₀ := landedAnchor_upper _ _ _ _ _ _ _
  have ub : IsUpperSet J.event₁ := landedAnchor_upper _ _ _ _ _ _ _
  have incl : W ∪ W ⊆ W := union_subset Subset.rfl Subset.rfl
  have lo : q * p^(4*(M+1)+M) ≤ μ.real (J.event₁ ∩ J.G.tests) :=
    (mul_le_mul R T (pow_nonneg rs.pos.le _) measureReal_nonneg).trans
      (critical_harris fin fin ub J.G.tests_upper b J.G.tests_local)
  calc
    _ = q * (q * p^(4*(M+1)+M)) := by rw [pow_two,mul_assoc]
    _ ≤ μ.real (J.event₀ ∩ (J.event₁ ∩ J.G.tests)) :=
      (mul_le_mul L lo (mul_nonneg q0 (pow_nonneg rs.pos.le _)) measureReal_nonneg).trans
        (critical_harris fin fin ua (ub.inter J.G.tests_upper) a ((b.inter J.G.tests_local).mono incl))
    _ ≤ _ := measureReal_mono J.subset_barrier

theorem lower_black (fin : W.Finite) {p : ℝ} (rs : StripRSW p)
    (L : p^9/2 ≤ (siteLaw critical).real J.event₀)
    (R : p^9/2 ≤ (siteLaw critical).real J.event₁) :
    (p^9/2)^2 * p^(4*(M+1)+M) ≤ (siteLaw critical).real (blackBarrier V W P b₀ b₁ h) := by
  have mp : MeasurePreserving flipColors (siteLaw critical) (siteLaw critical) :=
    ⟨measurable_flipColors,criticalLaw_map_flip⟩
  rw [blackBarrier,mp.measureReal_preimage ((openBarrier_local V W P b₀ b₁ h).measurableSet fin).nullMeasurableSet]
  exact J.lower_open fin rs L R

end BarrierGeometry

end
end KiwiLean.R398.Arm

