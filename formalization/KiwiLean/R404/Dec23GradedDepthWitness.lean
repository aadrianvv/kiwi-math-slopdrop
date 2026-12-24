import KiwiLean.R404.Dec23AnchoredAperture
import KiwiLean.R404.Dec23AnchoredLocalWitness
import KiwiLean.R404.Dec23PhysicalDepthGrids
/-! An observable local event enclosing the original positive-pivotal event,
with a physical core-depth and a wall/corner clearance. It is measured on its
own ball, so independent global gates can be multiplied afterwards. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set MeasureTheory Real Pivotal RectPivotal GPSLocal ArmScaleCost KiwiLean.R398.Arm
open scoped ENNReal Classical BigOperators

def wallPrice (B:ℝ):ℝ:= suffixBudget (max 1 B*(2:ℝ)^(5/16:ℝ)) (dyadicRatio (9/32)-dyadicRatio (5/16)) 3
def gradedPrice (K B:ℝ):ℝ:=armBudget K*wallPrice B*((48:ℝ)^(5/4:ℝ)*48^(9/32:ℝ))

theorem armBudget_nonneg {K:ℝ}(K1:1≤K):0≤armBudget K:=by
  have K0:=zero_le_one.trans K1
  have ap:=zero_le_one.trans (rootFourCoeff_ge K1)
  have g₁:=exponent_grid_gap (by norm_num:(2:ℝ)<33/16)
  have g₂:=exponent_grid_gap (by norm_num:(5/4:ℝ)<2)
  exact add_nonneg ap (div_nonneg (mul_nonneg ap (suffixBudget_nonneg (mul_nonneg K0 (by positivity)) (sub_pos.mpr g₁) 2)) (sub_nonneg.mpr g₂.le))

theorem wallPrice_nonneg (B:ℝ):0≤wallPrice B:=by
  exact suffixBudget_nonneg (mul_nonneg (zero_le_one.trans (le_max_left 1 B)) (by positivity))
    (sub_pos.mpr (exponent_grid_gap (by norm_num:(9/32:ℝ)<5/16))) 3

theorem graded_price_nonneg {K B:ℝ}(K1:1≤K):0≤gradedPrice K B:=
  mul_nonneg (mul_nonneg (armBudget_nonneg K1) (wallPrice_nonneg B)) (by positivity)

theorem true_depth_witness {Q:ShellQuery}{K B:ℝ}(K1:1≤K) (p:Icc (0:ℝ) 1) (cp:(critical:ℝ)≤p)
    (lower:WeightedLowerQueries Q p K anchorWeight) (v:Board Q.center Q.outer){d h:ℕ}(G:DepthGrids d h)
    (three:∀x:Site,∀s t:ℕ,2≤s→s≤t→(t:ℝ)≤(Q.outer:ℝ)/2→(siteLaw p).real {w|ThreeAnnulus w x s t}≤B*((s:ℝ)/t)^(5/16:ℝ))
    (small:2*geomGrid (geomGrid 3 G.N) G.M≤Q.outer)
    (room:0<G.N→boxAround v.val (geomGrid 3 G.N)⊆boxAround Q.center Q.outer∩(boxAround Q.center (Q.inner-1))ᶜ)
    (apart:0<G.N→Disjoint (boxAround v.val (geomGrid 3 G.N)) (boxAround Q.center Q.inner∪{y|latticeDist Q.center y=Q.outer}))
    (ports:0<G.M→Disjoint (boxAround v.val (geomGrid (geomGrid 3 G.N) G.M)) (innerPort Q.center Q.inner))
    (far:0<G.M→Disjoint (boxAround v.val (geomGrid (geomGrid 3 G.N) G.M)) (boxAround Q.center Q.inner) ∨
       Disjoint (boxAround v.val (geomGrid (geomGrid 3 G.N) G.M)) {y|latticeDist Q.center y=Q.outer}):
    ∃L:Set Config, shellTimeFlag Q.whites Q.center Q.inner Q.outer v.val⊆L ∧
       ReadsSites (boxAround v.val (geomGrid (geomGrid 3 G.N) G.M)) L ∧
       (siteLaw p).real L≤gradedPrice K B*((1+(d:ℝ))^(-(31/32:ℝ))*(1+(h:ℝ))^(-(9/32:ℝ))):=by
  let a:=geomGrid 3 G.N
  let z:=geomGrid a G.M
  have a3:3≤a:=(show geomGrid 3 0≤geomGrid 3 G.N from (geomGrid_strict (by decide:0<3)).monotone (Nat.zero_le _))
  have az:a≤z:=Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have farT:a≤Q.outer:=by change 2*z≤Q.outer at small;omega
  have four:=anchored_phase_to_grid (p:=p) 2 v.val K1 (by norm_num:0≤(5/4:ℝ)) 3 G.N (by decide)
    (fun t st h=> by simpa only [show phaseExponent 2 3=(5/4:ℝ) by norm_num [phaseExponent]] using smaller_true_annulus cp lower 2 (Or.inl rfl) v.val 3 t (by decide) st (h.trans_le farT))
  have six:=raw_phase_to_grid (p:=p) 4 v.val K1 (by norm_num:0≤(33/16:ℝ)) 3 G.N (by decide)
    (fun s t s2 st h=> by simpa only [phaseExponent,ite_eq_right (by decide:(4:ℕ)≠2)] using smaller_true_annulus cp lower 4 (Or.inr rfl) v.val s t (by omega) st (h.trans_le farT))
  have tri:=raw_three_to_grid (p:=p) v.val (le_max_left 1 B) (by norm_num:0≤(5/16:ℝ)) a G.M (by omega)
    (fun s t s2 st tz=>by
       have qq:2*t≤Q.outer:=by change 2*z≤Q.outer at small;change t<z at tz;omega
       have rr:(2:ℝ)*(t:ℝ)≤Q.outer:=by exact_mod_cast qq
       exact (three v.val _ _ s2 st (by linarith only [rr])).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by positivity) _)))
  have K0:=zero_le_one.trans K1
  have bound:Q.whites≤2+2:=by rcases Q.kind with k|k <;> omega
  obtain ⟨L,sub,read,pay⟩:=anchored_local_pivot_witness (k:=Q.whites) (m:=2) v (geomGrid 3) (geomGrid a) bound Q.pos Q.ordered
    (geomGrid_strict (by decide:0<3)) (geomGrid_strict (by omega:0<a)) (by norm_num [geomGrid]) (by simpa [geomGrid] using a3) (by simp [geomGrid,a])
    room apart ports far p (mul_nonneg K0 (by positivity)) (mul_nonneg K0 (by positivity)) (mul_nonneg (zero_le_one.trans (le_max_left 1 B)) (by positivity)) (by positivity:0≤((2:ℝ)^(33/16:ℝ))⁻¹)
    (exponent_grid_gap (by norm_num:(2:ℝ)<33/16)) (exponent_grid_gap (by norm_num:(5/4:ℝ)<2)) (by positivity:0≤((2:ℝ)^(5/16:ℝ))⁻¹)
    (exponent_grid_gap (by norm_num:(9/32:ℝ)<5/16)) four six tri
  refine ⟨L,sub,read,pay.trans ?_⟩
  change (armBudget K*(dyadicRatio (5/4))^G.N)*(wallPrice B*(dyadicRatio (9/32))^G.M)≤_
  have cost:=G.price (e:=5/4) (g:=9/32) (by norm_num) (by norm_num)
  rw [show (5/4-9/32:ℝ)=31/32 by norm_num] at cost
  calc _=(armBudget K*wallPrice B)*(((dyadicRatio (5/4))^G.N)*((dyadicRatio (9/32))^G.M)):=by ring
       _≤_:=mul_le_mul_of_nonneg_left cost (mul_nonneg (armBudget_nonneg K1) (wallPrice_nonneg B))
       _=_:=by unfold gradedPrice;ring

#print axioms true_depth_witness
end KiwiLean.R404.Triangular.ArmMenger