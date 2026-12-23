# S0007 individual emitted source checkpoints (not a complete theorem)

Source objects locally emitted and fresh, full closure review pending.

## KiwiLean/S0007/CorridorSeal.lean
SHA-256 76e98995cc74e5c78f4906279cd3d4a6dc2ac5425267becf1b939d3f68676ab6

````lean
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.Push

/-! From a short-edge forcing rule to canonical maximal endpoint cliques.
This purely finite statement does not postulate anything about outsiders.
The forcing rule itself is the locally quantitative electrical conclusion;
it must be independently instantiated for a Kemeny maximizer. -/
namespace KiwiLean.S0007
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The common *closed* neighborhood of a clique seed, including the seed. -/
noncomputable def corridorSeal (G : SimpleGraph V) (P : Finset V) : Finset V := by
  classical
  exact univ.filter (fun x ↦ ∀ p∈P, x=p ∨ G.Adj x p)

@[simp] lemma mem_corridorSeal {G : SimpleGraph V} {P : Finset V} {x : V} :
    x∈corridorSeal G P ↔ ∀ p∈P, x=p ∨ G.Adj x p := by
  classical simp [corridorSeal]

/-- If all pairs within two steps of C with k common neighbors are edges,
then the seal of any clique seed P ⊆ C of size at least k+2 is a clique.
Every outsider has strictly fewer than k neighbors in the *whole seal*,
not just the seed. Thus the bound survives arbitrarily small exceptions. -/
theorem corridorSeal_clique_and_cap (G : SimpleGraph V) [DecidableRel G.Adj]
    (C P : Finset V) (k : ℕ) (hk : 0<k) (hlarge : k+2≤P.card)
    (hPC : P⊆C) (hP : G.IsClique (P : Set V))
    (force : ∀ x y : V, (∃ a∈C, G.dist a x≤2) → (∃ b∈C, G.dist b y≤2) → x≠y →
      ∀ D : Finset V, k≤D.card → (∀ w∈D, G.Adj x w ∧ G.Adj y w) → G.Adj x y) :
    let A := corridorSeal G P
    P⊆A ∧ G.IsClique (A : Set V) ∧
      (∀ a∈P, ∀ x∈A, G.dist a x≤1) ∧
      (∀ z∉A, (A.filter (G.Adj z)).card<k) := by
  classical
  let A := corridorSeal G P
  change P⊆A ∧ G.IsClique (A : Set V) ∧ _ ∧ _
  have sub : P⊆A := by
    intro x hx
    apply mem_corridorSeal.mpr
    intro p hp
    by_cases h : x=p
    · exact Or.inl h
    · exact Or.inr (hP hx hp h)
  have near (p : V) (hp : p∈P) (x : V) (hx : x∈A) : G.dist p x≤1 := by
    rcases mem_corridorSeal.mp hx p hp with h|h
    · subst x; simp
    · exact (SimpleGraph.dist_eq_one_iff_adj.mpr h.symm).le
  obtain ⟨p,hp⟩ := card_pos.mp (by omega : 0<P.card)
  have near₂ (x : V) (hx : x∈A) : ∃ a∈C,G.dist a x≤2 :=
    ⟨p,hPC hp,(near p hp x hx).trans (by decide)⟩
  have clique : G.IsClique (A : Set V) := by
    intro x hx y hy hxy
    let D := (P.erase x).erase y
    have big : k≤D.card := by
      have h₁ := Finset.pred_card_le_card_erase (s:=P) (a:=x)
      have h₂ := Finset.pred_card_le_card_erase (s:=P.erase x) (a:=y)
      dsimp only [D]; omega
    apply force x y (near₂ x hx) (near₂ y hy) hxy D big
    intro w hw
    obtain ⟨hwy,hw'⟩ := mem_erase.mp hw
    obtain ⟨hwx,hwP⟩ := mem_erase.mp hw'
    exact ⟨(mem_corridorSeal.mp hx w hwP).resolve_left hwx.symm,
      (mem_corridorSeal.mp hy w hwP).resolve_left hwy.symm⟩
  refine ⟨sub,clique,near,?_⟩
  intro z hz
  let D := A.filter (G.Adj z)
  change D.card<k
  by_contra! hbig
  have hy : ¬ ∀ y∈P,z=y ∨ G.Adj z y := fun h ↦ hz (mem_corridorSeal.mpr h)
  push Not at hy
  obtain ⟨y,hy,hzy,hnot⟩ := hy
  obtain ⟨w,hw⟩ := card_pos.mp (hk.trans_le hbig)
  obtain ⟨hwA,hzw⟩ := mem_filter.mp hw
  have nearz : G.dist y z≤2 := by
    have h₁ := near y hy w hwA
    have h₂ := hzw.symm.reachable.dist_triangle_right y
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hzw.symm] at h₂
    omega
  apply hnot
  apply force z y ⟨y,hPC hy,nearz⟩ (near₂ y (sub hy)) hzy D hbig
  intro u hu
  obtain ⟨huA,hzu⟩ := mem_filter.mp hu
  have hyu : y≠u := by
    rintro rfl
    exact hnot hzu
  exact ⟨hzu,clique (sub hy) huA hyu⟩

#print axioms corridorSeal_clique_and_cap
end KiwiLean.S0007

````

## KiwiLean/S0007/CutBudget.lean
SHA-256 6015db66fe9d27b5e7011125a2b56d82e619f3b75883b4ca3d426ea769748e77

````lean
import KiwiLean.S0007.TreeCuts
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Sharp per-cut estimate for clusters as actual finite fibers, and the
weighted tree bound with the exact coefficient 1/8 (including empty or
massless sides). -/
open Finset
namespace KiwiLean.S0007
noncomputable section
variable {Q V : Type*} [Fintype Q] [DecidableEq Q] [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
def pushWeight (f : V → Q) (w : V → ℝ) (q : Q) : ℝ :=
  ∑ v,if f v=q then w v else 0

omit [DecidableEq V] in
lemma sum_pushWeight (f : V → Q) (w : V → ℝ) (φ : Q → ℝ) :
    ∑ q,pushWeight f w q*φ q = ∑ v,w v*φ (f v) := by
  simp only [pushWeight,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  classical simp

omit [DecidableEq V] in
lemma pushWeight_total (f : V → Q) (w : V → ℝ) :
    weightMass (pushWeight f w)=weightMass w := by
  simpa [weightMass] using sum_pushWeight f w (fun _ ↦ 1)

omit [DecidableEq V] in
lemma pushWeight_numerator (f : V → Q) (w : V → ℝ) (R : Q → Q → ℝ) :
    weightedNumerator (pushWeight f w) R =
    weightedNumerator w (fun i j ↦ R (f i) (f j)) := by
  have point (q) : ∑ r,pushWeight f w r*R q r = ∑ j,w j*R q (f j) :=
    sum_pushWeight f w _
  unfold weightedNumerator weightSum
  congr 1
  simp_rw [mul_assoc, ← Finset.mul_sum, point]
  exact sum_pushWeight f w _

omit [Fintype Q] [DecidableEq Q] [Fintype V] [DecidableEq V] in
lemma balanced_cut_budget {a b x y M : ℝ} (ha : 0≤a) (hb : 0≤b)
    (hx : 0≤x) (hy : 0≤y) (h₁ : x≤a^2) (h₂ : y≤b^2) (hm : x+y≤M) :
    x*y ≤ M*(a+b)^2/8 := by
  let u := Real.sqrt x
  let v := Real.sqrt y
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have hu' : u^2=x := Real.sq_sqrt hx
  have hv' : v^2=y := Real.sq_sqrt hy
  have h₃ : u≤a := by nlinarith
  have h₄ : v≤b := by nlinarith
  have huv : u*v≤a*b := mul_le_mul h₃ h₄ hv ha
  have h₅ : 2*(u*v)≤x+y := by nlinarith [sq_nonneg (u-v)]
  have h₆ := mul_le_mul_of_nonneg_right h₅ (mul_nonneg hu hv)
  have h₇ := mul_le_mul_of_nonneg_left huv (add_nonneg hx hy)
  have h₈ := mul_le_mul_of_nonneg_right hm (mul_nonneg ha hb)
  have h₉ := mul_nonneg (le_trans (add_nonneg hx hy) hm) (sq_nonneg (a-b))
  calc
    x*y = (u*v)*(u*v) := by rw [← hu',← hv']; ring
    _ ≤ (x+y)*(u*v)/2 := by linarith only [h₆]
    _ ≤ (x+y)*(a*b)/2 := by linarith only [h₇]
    _ ≤ M*(a*b)/2 := by linarith only [h₈]
    _ ≤ _ := by nlinarith only [h₉]

omit [Fintype V] [DecidableEq V] in
lemma massOn_sum (w : Q → ℝ) (L : Finset Q) : massOn w L=∑ i∈L,w i := by
  classical simp [massOn,weightMass,onSet]

omit [Fintype V] [DecidableEq V] in
lemma cut_budget_of_clusters (a w : Q → ℝ) (ha : ∀ q, 0≤a q)
    (hw : ∀ q,0≤w q) (hb : ∀ q, w q ≤ (a q)^2) {M : ℝ} (hM : weightMass w ≤ M)
    (L : Finset Q) :
    massOn w L * massOn w Lᶜ ≤ M*(∑ q,a q)^2/8 := by
  classical
  have mass_bound (t : Finset Q) : massOn w t≤ (∑ i∈t,a i)^2 := by
    rw [massOn_sum]; exact (Finset.sum_le_sum fun i _ ↦ hb i).trans
      (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ ha i)
  have pos (t : Finset Q) : 0≤massOn w t := by rw [massOn_sum]; exact Finset.sum_nonneg fun i _ ↦ hw i
  have hm : massOn w L + massOn w Lᶜ ≤ M := by
    rwa [massOn_sum,massOn_sum,Finset.sum_add_sum_compl] 
  have hl := balanced_cut_budget (a:=∑ i∈L,a i) (b:=∑ i∈Lᶜ,a i)
    (Finset.sum_nonneg fun i _ ↦ ha i) (Finset.sum_nonneg fun i _ ↦ ha i) (pos _) (pos _)
    (mass_bound _) (mass_bound _) hm
  rwa [Finset.sum_add_sum_compl] at hl

omit [Fintype V] [DecidableEq V] in
theorem tree_cluster_budget (T : SimpleGraph Q) [DecidableRel T.Adj] (hT : T.IsTree)
    (r : Q) (a w : Q → ℝ) (ha : ∀ q,0≤a q) (hw : ∀ q,0≤w q)
    (hb : ∀ q,w q≤(a q)^2) {M : ℝ} (hM : weightMass w≤M) :
    weightedNumerator w (fun i j ↦ (T.dist i j:ℝ)) ≤
      T.edgeFinset.card * (M*(∑ q,a q)^2/8) := by
  rw [tree_weighted_distance T hT r]
  calc
    _ ≤ ∑ _e∈T.edgeFinset,M*(∑ q,a q)^2/8 :=
      Finset.sum_le_sum fun _ _ ↦ cut_budget_of_clusters a w ha hw hb hM _
    _ = _ := by simp

#print axioms tree_cluster_budget
end
end KiwiLean.S0007

````

## KiwiLean/S0007/CutStability.lean
SHA-256 8f365cb69a2ee348d9b5e9d4332307e107316a494ecece20afc0e762dc6e2580

````lean
import KiwiLean.S0007.CutBudget
import Mathlib.Data.Finset.Max

/-! Quantitative inverse to the sharp cut budget. For a near-best edge the two
sides are balanced, each contains a single cluster carrying all but O(g/n)
vertices, and its own missing degree-square mass is O(g). Everything is
finite: there is no compactness or subsequence premise. -/
namespace KiwiLean.S0007
noncomputable section
open Finset
variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- Joint slack decomposition: the gap controls size imbalance and the
loss in the geometric mean of the heavy masses *at once*. -/
theorem inverse_cut_budget {a b x y M : ℝ} (ha : 0≤a) (hb : 0≤b) (hx : 0≤x)
    (hy : 0≤y) (h₁ : x≤a^2) (h₂ : y≤b^2) (hM : 0<M) (hxy : x+y≤M) :
    let g := (a+b)^2/8-x*y/M
    (a-b)^2 ≤ 8*g ∧ b*(a^2-x) ≤ 4*a*g ∧ a*(b^2-y) ≤ 4*b*g := by
  let u := Real.sqrt x
  let v := Real.sqrt y
  let g := (a+b)^2/8-x*y/M
  have up : 0≤u := Real.sqrt_nonneg _
  have vp : 0≤v := Real.sqrt_nonneg _
  have ue : u^2=x := Real.sq_sqrt hx
  have ve : v^2=y := Real.sq_sqrt hy
  have ua : u≤a := by nlinarith
  have vb : v≤b := by nlinarith
  have uvp := mul_nonneg up vp
  have bound : x*y/M≤u*v/2 := by
    apply (div_le_iff₀ hM).2
    have h := mul_le_mul_of_nonneg_right
      (show 2*(u*v)≤M from (by nlinarith [sq_nonneg (u-v)] : 2*(u*v)≤x+y).trans hxy) uvp
    rw [← ue,← ve]
    nlinarith only [h]
  have joint : (a-b)^2+4*(a*b-u*v) ≤ 8*g := by dsimp [g]; linarith only [bound]
  have p := mul_le_mul ua vb vp ha
  have loss : a*b-u*v≤2*g := by nlinarith only [joint,sq_nonneg (a-b)]
  have gp : 0≤g := by nlinarith only [joint,p,sq_nonneg (a-b)]
  have ab : b*(a-u)≤2*g := by nlinarith only [loss,mul_nonneg up (sub_nonneg.mpr vb)]
  have ba : a*(b-v)≤2*g := by nlinarith only [loss,mul_nonneg vp (sub_nonneg.mpr ua)]
  change (a-b)^2≤8*g ∧ b*(a^2-x)≤4*a*g ∧ a*(b^2-y)≤4*b*g
  refine ⟨by nlinarith only [joint,p],?_,?_⟩
  · have hh := mul_le_mul ab (by linarith : a+u≤2*a) (add_nonneg ha up) (by linarith : 0≤2*g)
    rw [← ue]; nlinarith only [hh]
  · have hh := mul_le_mul ba (by linarith : b+v≤2*b) (add_nonneg hb vp) (by linarith : 0≤2*g)
    rw [← ve]; nlinarith only [hh]

omit [Fintype Q] in
/-- A side with nearly square total mass must contain an actual single
dominant cluster, whose own missing internal edge weight is no larger
than the deficit on the whole side. In particular no pair of medium-sized
components can masquerade as one dense end. -/
theorem dominant_cut_cluster (a w : Q → ℝ) (ha : ∀ i,0≤a i) (hw : ∀ i,w i≤(a i)^2)
    (C : Finset Q) (hc : C.Nonempty) :
    ∃ p∈C,
      let A := ∑ i∈C,a i
      let W := ∑ i∈C,w i
      A*(A-a p) ≤ A^2-W ∧ (a p)^2-w p ≤ A^2-W ∧
        ∑ i∈C.erase p,w i ≤ (A-a p)^2 := by
  classical
  obtain ⟨p,hp,hmax⟩ := Finset.exists_max_image C a hc
  refine ⟨p,hp,?_⟩
  let A := ∑ i∈C,a i
  let W := ∑ i∈C,w i
  have sqrest := Finset.sum_sq_le_sq_sum_of_nonneg (s:=C.erase p) (fun i _ ↦ ha i)
  have old := Finset.add_sum_erase C a hp
  have oldw := Finset.add_sum_erase C w hp
  have ae : ∑ i∈C.erase p,a i=A-a p := by dsimp [A]; linarith only [old]
  have we : ∑ i∈C.erase p,w i=W-w p := by dsimp [W]; linarith only [oldw]
  have smax : W≤A*a p := by
    dsimp [W,A]; rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi ↦ (hw i).trans (by
      rw [pow_two]; exact mul_le_mul_of_nonneg_left (hmax i hi) (ha i))
  have rest : ∑ i∈C.erase p,w i≤(A-a p)^2 := by
    rw [← ae]
    exact (Finset.sum_le_sum fun i _ ↦ hw i).trans sqrest
  have ap : a p≤A := Finset.single_le_sum (fun i _ ↦ ha i) hp
  change A*(A-a p)≤A^2-W ∧ (a p)^2-w p≤A^2-W ∧ _
  refine ⟨by nlinarith only [smax],?_,rest⟩
  rw [we] at rest
  nlinarith only [rest,mul_nonneg (ha p) (sub_nonneg.mpr ap)]

/-- A finite family of genuine distinct edge cuts with near-sharp total
contribution has one edge of deficit at most the average deficit. -/
theorem near_saturating_tree_edge {E : Type*} (F : Finset E) (hn : F.Nonempty)
    (u : E → ℝ) (B Δ : ℝ) (hdef : (F.card:ℝ)*B-(∑ e∈F,u e)≤Δ) :
    ∃ e∈F,B-u e≤Δ/F.card := by
  classical
  obtain ⟨e,he,hmax⟩ := Finset.exists_max_image F u hn
  refine ⟨e,he,?_⟩
  have hsum : ∑ j∈F,u j≤F.card*u e := by
    simpa using Finset.sum_le_sum (fun j hj ↦ hmax j hj)
  apply (le_div_iff₀ (by exact_mod_cast Finset.card_pos.mpr hn : (0:ℝ)<F.card)).2
  nlinarith only [hdef,hsum]

#print axioms inverse_cut_budget
#print axioms dominant_cut_cluster
#print axioms near_saturating_tree_edge
end
end KiwiLean.S0007

````

## KiwiLean/S0007/EdgeUpdate.lean
SHA-256 8ec06c96ad18b384850cfbf8ad870136ca228b654e33a1e17c4379d0c243e4c5

````lean
import KiwiLean.S0007.ElectricalNetwork

/-!
The exact resistance update after adding a unit-conductance edge, including
the uniform loss bound used to force short missing edges at the heavy ends
of an extremal graph. The proof uses reciprocity of grounded voltages and
does not take a matrix inverse or postulate a Sherman–Morrison bound.
-/
open scoped BigOperators
open Finset KiwiLean.S0001
noncomputable section
namespace KiwiLean.S0007.Electrical

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (N : Network V)

/-- Insert a unit bond in each direction without changing any other
conductance. Existing bonds are allowed in weighted networks. -/
def addUnit (x y : V) : Network V where
  c i j := N.c i j + Cut.cutDelta x i * Cut.cutDelta y j +
    Cut.cutDelta y i * Cut.cutDelta x j
  nonneg i j := add_nonneg (add_nonneg (N.nonneg _ _)
    (mul_nonneg (Cut.cutDelta_nonneg _ _) (Cut.cutDelta_nonneg _ _)))
    (mul_nonneg (Cut.cutDelta_nonneg _ _) (Cut.cutDelta_nonneg _ _))
  symm i j := by rw [N.symm i j]; ring
  connected A hA hA' := by
    obtain ⟨i, hi, j, hj, hij⟩ := N.connected A hA hA'
    refine ⟨i, hi, j, hj, ?_⟩
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hij
      (mul_nonneg (Cut.cutDelta_nonneg _ _) (Cut.cutDelta_nonneg _ _)))
      (mul_nonneg (Cut.cutDelta_nonneg _ _) (Cut.cutDelta_nonneg _ _))

lemma addUnit_laplacian (x y i : V) (f : V → ℝ) :
    Cut.fullL (addUnit N x y).c f i = Cut.fullL N.c f i +
      (Cut.cutDelta x i - Cut.cutDelta y i) * (f x-f y) := by
  have term (a b : V) : (∑ j, (Cut.cutDelta a i * Cut.cutDelta b j) * (f i-f j)) =
      Cut.cutDelta a i * (f i-f b) := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    simp [Cut.cutDelta, ite_mul]
  change (∑ j, (N.c i j + Cut.cutDelta x i * Cut.cutDelta y j +
    Cut.cutDelta y i * Cut.cutDelta x j) * (f i-f j)) = _
  simp_rw [add_mul, Finset.sum_add_distrib]
  rw [term, term]
  unfold Cut.fullL
  by_cases hx : i = x <;> by_cases hy : i = y <;>
    simp_all [Cut.cutDelta]

/-- Bi-terminal drops for the old and new graph. -/
theorem voltage_update (x y i j s t : V) :
    voltage N s t i - voltage N s t j =
      (voltage (addUnit N x y) s t i - voltage (addUnit N x y) s t j) +
      (voltage (addUnit N x y) s t x - voltage (addUnit N x y) s t y) *
      (voltage N x y i - voltage N x y j) := by
  let U := voltage (addUnit N x y) s t
  have he : (∑ z, voltage N i j z * Cut.fullL (addUnit N x y).c U z) =
      voltage N i j s - voltage N i j t := by
    dsimp only [U]
    simp_rw [voltage_laplacian]
    exact sum_injection _ _ _
  simp_rw [addUnit_laplacian, mul_add, Finset.sum_add_distrib] at he
  rw [voltage_pair] at he
  have hs : (∑ z, voltage N i j z * ((Cut.cutDelta x z-Cut.cutDelta y z)*(U x-U y))) =
      (voltage N i j x - voltage N i j y) * (U x-U y) := by
    simp_rw [← mul_assoc, ← Finset.sum_mul, sum_injection]
  rw [hs] at he
  rw [reciprocity N s t i j, reciprocity N x y i j]
  change _ = (U i-U j) + (U x-U y)*(voltage N i j x-voltage N i j y)
  linarith only [he]

/-- Sherman–Morrison/electrical single-edge update, proved from unit
current solutions rather than assumed for a resistance matrix. -/
theorem resistance_update (x y i j : V) :
    resistance N i j - resistance (addUnit N x y) i j =
      (voltage N x y i-voltage N x y j)^2 / (1+resistance N x y) := by
  let v := voltage (addUnit N x y) i j x - voltage (addUnit N x y) i j y
  let d := voltage N x y i-voltage N x y j
  have h1 := voltage_update N x y i j i j
  simp only [voltage_ground, sub_zero] at h1
  change resistance N i j = resistance (addUnit N x y) i j + v*d at h1
  have h2 := voltage_update N x y x y i j
  rw [reciprocity N i j x y] at h2
  simp only [voltage_ground, sub_zero] at h2
  change d = v+v*resistance N x y at h2
  have h2' : d = v*(1+resistance N x y) := by linarith only [h2]
  have hpos : 0 < 1+resistance N x y := by linarith [resistance_nonneg N x y]
  apply (eq_div_iff (ne_of_gt hpos)).2
  change _ = d^2
  calc
    _ = (v*d)*(1+resistance N x y) := by rw [h1]; ring
    _ = d*(v*(1+resistance N x y)) := by ring
    _ = d^2 := by rw [← h2']; ring

theorem resistance_loss_bounds (x y i j : V) :
    0 ≤ resistance N i j - resistance (addUnit N x y) i j ∧
    resistance N i j - resistance (addUnit N x y) i j ≤ (resistance N x y)^2 := by
  have hR := resistance_nonneg N x y
  have hpos : 0 < 1+resistance N x y := by linarith
  rw [resistance_update]
  refine ⟨div_nonneg (sq_nonneg _) hpos.le, (div_le_iff₀ hpos).2 ?_⟩
  let d := voltage N x y i-voltage N x y j
  have hc : |d| ≤ resistance N x y := abs_transfer_le N x y i j
  have hlo : 0 ≤ resistance N x y + d := by linarith [(abs_le.mp hc).1]
  have hhi : 0 ≤ resistance N x y - d := sub_nonneg.mpr (abs_le.mp hc).2
  change d^2 ≤ _
  nlinarith only [mul_nonneg hlo hhi, mul_nonneg (sq_nonneg (resistance N x y)) hR]

def degreeMass (i : V) : ℝ := ∑ j, N.c i j

lemma degree_addUnit (x y : V) :
    degreeMass (addUnit N x y) = degreeMass N + pointWeight x + pointWeight y := by
  funext i
  simp [degreeMass, addUnit, Finset.sum_add_distrib, Cut.cutDelta,
    pointWeight]

/-- The manuscript's (3) for the actual network resistances. Only the
ordinary positive-volume proviso remains. -/
theorem true_add_edge_comparison (x y : V) (hvol : 0 < weightMass (degreeMass N)) :
    weightedK (degreeMass (addUnit N x y)) (resistance (addUnit N x y)) -
      weightedK (degreeMass N) (resistance N) ≥
      (fromPoint (degreeMass N) (resistance N) x +
       fromPoint (degreeMass N) (resistance N) y + resistance N x y -
       2 * weightedK (degreeMass N) (resistance N)) / (weightMass (degreeMass N)+2) -
       (weightMass (degreeMass N)+2)/2*(resistance N x y)^2 := by
  rw [degree_addUnit]
  exact add_edge_comparison x y hvol (fun i ↦ Finset.sum_nonneg fun j _ ↦ N.nonneg i j)
    (resistance_symm N) (resistance_self N) (fun i j ↦ (resistance_loss_bounds N x y i j).2)

#print axioms resistance_update
#print axioms true_add_edge_comparison
end KiwiLean.S0007.Electrical

````

## KiwiLean/S0007/ElectricalNetwork.lean
SHA-256 a9fa123b96d6958d87eed913f9b35e6d34973ef57cc2823a92eb3861a2bc4862

````lean
import KiwiLean.S0001.CutGreen
import KiwiLean.S0007.WeightedComparisons

/-!
Canonical electrical resistance for a finite connected conductance network.
The potential of a unit current from `s` to `t` is grounded at `t` and is
constructed by inverting the killed Laplacian.  In particular, resistance
and reciprocity are not assumptions on an abstract matrix.
-/

open scoped BigOperators
open Finset KiwiLean.S0001
noncomputable section
namespace KiwiLean.S0007.Electrical

/-- Symmetric nonnegative conductances and connected support. -/
structure Network (V : Type*) [Fintype V] [DecidableEq V] where
  c : V → V → ℝ
  nonneg : ∀ i j, 0 ≤ c i j
  symm : ∀ i j, c i j = c j i
  connected : Poisson.cutIrreducible c

variable {V : Type*} [Fintype V] [DecidableEq V]

variable (N : Network V)

def voltage (s t : V) : V → ℝ := Classical.choose
  (Poisson.exists_unique_dirichlet N.c (Cut.cutDelta s) t N.nonneg N.connected
    (Cut.cutDelta_nonneg s)).exists

lemma voltage_spec (s t : V) :
    (∀ i, 0 ≤ voltage N s t i) ∧ voltage N s t t = 0 ∧
      ∀ i ≠ t, Cut.fullL N.c (voltage N s t) i = Cut.cutDelta s i :=
  Classical.choose_spec (Poisson.exists_unique_dirichlet N.c (Cut.cutDelta s) t
    N.nonneg N.connected (Cut.cutDelta_nonneg s)).exists

def resistance (s t : V) : ℝ := voltage N s t s

lemma balanced : Cut.balanced N.c := fun i ↦
  Finset.sum_congr rfl fun j _ ↦ N.symm i j

@[simp] lemma voltage_ground (s t : V) : voltage N s t t = 0 :=
  (voltage_spec N s t).2.1

@[simp] lemma resistance_self (s : V) : resistance N s s = 0 :=
  voltage_ground N s s

lemma resistance_nonneg (s t : V) : 0 ≤ resistance N s t :=
  (voltage_spec N s t).1 s

/-- The equilibrium equation holds even at the ground, by conservation. -/
lemma voltage_laplacian (s t i : V) :
    Cut.fullL N.c (voltage N s t) i = Cut.cutDelta s i - Cut.cutDelta t i := by
  have hoff (j : V) (hj : j ≠ t) :
      Cut.fullL N.c (voltage N s t) j = Cut.cutDelta s j - Cut.cutDelta t j := by
    simpa [Cut.cutDelta, hj] using (voltage_spec N s t).2.2 j hj
  by_cases hi : i = t
  · subst i
    have hz := Cut.fullL_sum_zero N.c (balanced N) (voltage N s t)
    have hz' : (∑ j, (Cut.cutDelta s j - Cut.cutDelta t j)) = 0 := by
      simp [Finset.sum_sub_distrib, Cut.cutDelta]
    rw [← Finset.sum_erase_add univ _ (mem_univ t)] at hz hz'
    have hsub :
        (∑ j ∈ univ.erase t, Cut.fullL N.c (voltage N s t) j) =
        ∑ j ∈ univ.erase t, (Cut.cutDelta s j-Cut.cutDelta t j) :=
      Finset.sum_congr rfl fun j hj ↦ hoff j (Finset.ne_of_mem_erase hj)
    linarith
  · exact hoff i hi

lemma sum_injection (f : V → ℝ) (s t : V) :
    (∑ i, f i * (Cut.cutDelta s i - Cut.cutDelta t i)) = f s-f t := by
  simp [mul_sub, Finset.sum_sub_distrib, Cut.cutDelta, mul_ite]

lemma voltage_pair (f : V → ℝ) (s t : V) :
    (∑ i, voltage N s t i * Cut.fullL N.c f i) = f s - f t := by
  rw [Cut.fullL_symm_pair N.c N.symm]
  simp_rw [voltage_laplacian]
  exact sum_injection f s t

/-- Reciprocity of the transfer impedance, including coincident terminals. -/
lemma reciprocity (s t i j : V) :
    voltage N s t i-voltage N s t j = voltage N i j s-voltage N i j t := by
  have h := voltage_pair N (voltage N s t) i j
  simp_rw [voltage_laplacian] at h
  rw [sum_injection] at h
  exact h.symm

lemma resistance_symm (s t : V) : resistance N s t = resistance N t s := by
  have h := reciprocity N s t t s
  simpa [resistance] using congrArg Neg.neg h

/-- The maximum principle: the source is where the potential is highest. -/
lemma voltage_le_resistance (s t i : V) : voltage N s t i ≤ resistance N s t := by
  let f := fun j ↦ resistance N s t - voltage N s t j
  have hL (j : V) : Cut.fullL N.c f j = -Cut.fullL N.c (voltage N s t) j := by
    unfold Cut.fullL
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    dsimp [f]
    ring
  have h0 := Poisson.nonnegative_of_killed_nonnegative N.c s f N.nonneg N.connected
    (by
      intro j
      rw [Poisson.killed_apply]
      by_cases hj : j = s
      · subst j
        simp [f, resistance]
      · simp only [hj, ite_false]
        change 0 ≤ Cut.fullL N.c f j
        rw [hL, voltage_laplacian]
        simpa [Cut.cutDelta, hj] using Cut.cutDelta_nonneg t j) i
  exact sub_nonneg.mp h0

/-- No interior voltage drop exceeds the source-to-ground drop. -/
lemma abs_transfer_le (s t i j : V) :
    |voltage N s t i - voltage N s t j| ≤ resistance N s t := by
  have hi := voltage_le_resistance N s t i
  have hj := voltage_le_resistance N s t j
  have h := (voltage_spec N s t).1
  exact abs_le.mpr ⟨by linarith [h i], by linarith [h j]⟩

end KiwiLean.S0007.Electrical

````

## KiwiLean/S0007/EmbeddedMass.lean
SHA-256 d244d47cc2a122ff358423c3716a20897a2d8e834cc35d66ffc8f0a569717aa5

````lean
import KiwiLean.S0007.SpanningSwitch

/-! Discarding edges and vertices: the old support may be a proper subset.
This discharges all resistance and degree-mass hypotheses of equation (6)
on arbitrary actual finite simple graphs. The old network need not be an
induced graph, nor need it span. -/
open scoped BigOperators
open Finset
noncomputable section
namespace KiwiLean.S0007.Electrical
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

def extendWeight (W : Type*) (d : V → ℝ) : V ⊕ W → ℝ := Sum.elim d (fun _ ↦ 0)

omit [DecidableEq V] [DecidableEq W] in
lemma mass_extend (d : V → ℝ) :
    weightMass (extendWeight W d) = weightMass d := by
  simp [weightMass,extendWeight,Fintype.sum_sum_type]

omit [DecidableEq V] [DecidableEq W] in
lemma weightedNumerator_extend (d : V → ℝ) (R : V⊕W → V⊕W → ℝ) :
    weightedNumerator (extendWeight W d) R =
    weightedNumerator d (fun i j ↦ R (.inl i) (.inl j)) := by
  simp [weightedNumerator,weightSum,extendWeight,Fintype.sum_sum_type]

/-- Restricting conductances to an embedded, possibly nonspanning
connected core of a simple graph changes Kemeny's constant upwards by
at most n times the discarded degree mass. No assumption on effective
resistance or on hitting times is needed. -/
theorem arbitrary_core_upper (J : Network V) [Nontrivial V]
    (G : SimpleGraph (V⊕W)) [DecidableRel G.Adj] (hG : G.Connected)
    (hedge : ∀ i j, J.c i j ≤ (ofGraph G hG).c (.inl i) (.inl j))
    (s : V⊕W) (t : V) :
    randomTarget (ofGraph G hG) s ≤ randomTarget J t +
      (Fintype.card (V⊕W):ℝ) * (volume (ofGraph G hG)-volume J) := by
  let C := ofGraph G hG
  let d := extendWeight W (degreeMass J)
  let D := degreeMass C
  let δ := fun x ↦ D x-d x
  let RM := fun i j : V⊕W ↦ Sum.elim (fun a ↦ Sum.elim (resistance J a) (fun _ ↦ 0) j)
    (fun _ ↦ 0) i
  have hd (x) : 0 ≤ d x := by cases x with
    | inl a => exact degreeMass_nonneg J a
    | inr _ => exact le_rfl
  have hδ (x) : 0 ≤ δ x := by
    cases x with
    | inr b => simpa [δ,d,extendWeight] using (degreeMass_nonneg C (Sum.inr b))
    | inl a =>
      apply sub_nonneg.mpr
      change degreeMass J a ≤ ∑ j : V⊕W, C.c (.inl a) j
      rw [Fintype.sum_sum_type]
      exact le_add_of_le_of_nonneg (Finset.sum_le_sum fun b _ ↦ hedge a b)
        (Finset.sum_nonneg fun b _ ↦ C.nonneg _ _)
  have heq : d+δ=D := by ext x; change d x+(D x-d x)=D x; ring
  have hmass : weightMass d=volume J := mass_extend (degreeMass J)
  have hK : weightedK d RM = weightedK (degreeMass J) (resistance J) := by
    unfold weightedK
    rw [hmass,weightedNumerator_extend]
    rfl
  have hnn : 0 ≤ weightedK d RM := by
    rw [hK]
    exact div_nonneg (div_nonneg (weightSum_nonneg (degreeMass_nonneg J) (degreeMass_nonneg J)
      (resistance_nonneg J)) (by norm_num)) (volume_pos J).le
  have demb : ∀ i j, resistance C (.inl i) (.inl j) ≤ resistance J i j :=
    rayleigh_embedded J C Function.Embedding.inl hedge
  have hold : weightedNumerator d (resistance C) ≤ weightedNumerator d RM - 0 := by
    rw [sub_zero,weightedNumerator_extend,weightedNumerator_extend]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (demb i j)
        (mul_nonneg (degreeMass_nonneg J i) (degreeMass_nonneg J j))
  have bound := added_mass_with_loss (d:=d) (δ:=δ) (R₀:=RM) (R:=resistance C)
    (n:=(Fintype.card (V⊕W):ℝ)) (by rw [hmass]; exact volume_pos J) hδ hd hnn
    (fun i j ↦ (resistance_lt_card G hG i j).le) (by positivity) hold
  rw [heq,hK] at bound
  have hmass' := weightMass_add d δ
  rw [heq,hmass] at hmass'
  change volume C = volume J+weightMass δ at hmass'
  have hmass'' : volume C-volume J=weightMass δ := by linarith only [hmass']
  rw [kemeny_eq_weighted_resistance,kemeny_eq_weighted_resistance]
  change weightedK D (resistance C) ≤ weightedK (degreeMass J) (resistance J) +
    _ * (volume C-volume J)
  simpa only [hmass'',zero_div,sub_zero] using bound

#print axioms arbitrary_core_upper
end KiwiLean.S0007.Electrical

````

## KiwiLean/S0007/ExplicitCutStability.lean
SHA-256 ba1a7fefcaf71be5d215d7814fa60dc8abe4fd367dab18413719553186d151b9

````lean
import KiwiLean.S0007.CutStability

/-! Explicit quantitative bridge for the global Kemeny maximizer proof.
Use q = n^(1/4) instead of fractional real powers, keeping all estimates
polynomial. All edges below belong to the same finite cut family. -/
namespace KiwiLean.S0007
noncomputable section
open Finset
variable {E : Type*}

/-- The actual quotient edge sum forces the total active size and the
best distinct edge cut into a small neighborhood. The fourth-root parameter
avoids a convergence or compactness premise. -/
theorem explicit_best_cut_with_budget {q n H s k K : ℝ} (F : Finset E) (u : E → ℝ)
    (hq : 10^10 ≤ q) (hn : n=q^4)
    (hH : q^2≤H) (hH' : H≤q^2+1)
    (hs : 0≤s) (hsn : s≤n) (hk : 0≤k) (hks : H*k≤s)
    (ht : (F.card:ℝ)+1=n-s+k)
    (hu : ∀ e∈F,0≤u e ∧ u e≤s^2/8)
    (hlower : n^3/54-n^2/3≤K)
    (hupper : K≤(∑ e∈F,u e)+n^2*H+3*n^3/H) :
    |s-2*n/3|≤13*q^3 ∧
    (32/100:ℝ)*n≤F.card ∧ (F.card:ℝ)≤(34/100:ℝ)*n ∧
    (F.card:ℝ)*(s^2/8)≤n^3/54+q^10/8 ∧ K≤n^3/54+(41/8:ℝ)*q^10 ∧
    ∃ e∈F, s^2/8-u e≤22*q^6 := by
  let t : ℝ := F.card
  let B := s^2/8
  let A := ∑ e∈F,u e
  have qpos : 0<q := by linarith only [hq]
  have qone : 1≤q := by linarith
  have q2pos : 0<q^2 := sq_pos_of_pos qpos
  have npos : 0<n := by rw [hn]; positivity
  have Hpos : 0<H := q2pos.trans_le hH
  have Bpos : 0≤B := by dsimp [B]; positivity
  have qt : q^2*k≤n := (mul_le_mul_of_nonneg_right hH hk).trans (hks.trans hsn)
  -- q² k ≤ q⁴ ⇒ k ≤ q², after one exact division.
  have kbd' : k≤q^2 := by
    rw [hn] at qt
    apply (mul_le_mul_iff_right₀ q2pos).mp
    nlinarith only [qt]
  have sumBound : A≤t*B := by
    dsimp [A,t,B]
    simpa using sum_le_sum (fun e he ↦ (hu e he).2)
  have tbd : t≤n-s+k := by dsimp [t]; linarith only [ht]
  have tBbd : t*B≤(n-s)*B+q^10/8 := by
    have kb := mul_le_mul kbd' (pow_le_pow_left₀ hs hsn 2)
      (sq_nonneg s) (sq_nonneg q)
    rw [hn] at kb
    dsimp [B]
    nlinarith only [mul_le_mul_of_nonneg_right tbd (sq_nonneg s),kb]
  have hdvd : n^3/H≤q^10 := by
    apply (div_le_iff₀ Hpos).2
    rw [hn]
    have hmul := mul_le_mul_of_nonneg_right hH (show 0≤q^10 by positivity)
    nlinarith only [hmul]
  have hq8_10 : q^8≤q^10 := by
    have h := mul_le_mul_of_nonneg_right (show 1≤q^2 by nlinarith [sq_nonneg (q-1)])
      (show 0≤q^8 by positivity)
    nlinarith only [h]
  have err : n^2*H+3*n^3/H≤5*q^10 := by
    have hmul := mul_le_mul_of_nonneg_left hH' (sq_nonneg n)
    have e₁ : n^2*H≤q^10+q^8 := by
      rw [hn] at hmul ⊢; nlinarith only [hmul]
    rw [show 3*n^3/H=3*(n^3/H) by ring]
    linarith only [e₁,hdvd,hq8_10]
  have lowloss : n^2/3≤q^10/3 := by rw [hn]; nlinarith only [hq8_10]
  have shapeIdentity : n^3/54-(n-s)*B=(3*s-2*n)^2*(3*s+n)/216 := by dsimp [B]; ring
  have shape_nonneg : 0≤n^3/54-(n-s)*B := by rw [shapeIdentity]; positivity
  have shapeGap : n^3/54-(n-s)*B≤7*q^10 := by
    nlinarith only [hlower,hupper,sumBound,tBbd,err,lowloss]
  have edgeGap : t*B-A≤7*q^10 := by
    nlinarith only [hlower,hupper,tBbd,err,lowloss,shape_nonneg]
  have hsquare : (s-2*n/3)^2≤168*q^6 := by
    have h := mul_nonneg (sq_nonneg (3*s-2*n)) (show 0≤3*s by positivity)
    have h' : (3*s-2*n)^2*n≤1512*q^10 := by
      nlinarith only [shapeGap,shapeIdentity,h]
    have rel : (s-2*n/3)^2*q^4≤168*q^6*q^4 := by rw [hn] at h' ⊢; nlinarith only [h']
    exact (mul_le_mul_iff_left₀ (show 0<q^4 by positivity)).mp rel
  have habs : |s-2*n/3|≤13*q^3 := by
    have hs' : |s-2*n/3|^2=(s-2*n/3)^2 := sq_abs _
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    nlinarith only [hsquare,hs',show 0≤q^6 by positivity]
  have hq3small : 13*q^3≤n/1000 := by
    rw [hn]
    have hh := mul_le_mul_of_nonneg_right (show 13000≤q by linarith) (show 0≤q^3 by positivity)
    nlinarith only [hh]
  have hq2small : q^2≤n/1000 := by
    rw [hn]
    have hh := mul_le_mul_of_nonneg_right (show 1000≤q^2 by nlinarith [sq_nonneg (q-1000)]) (sq_nonneg q)
    nlinarith only [hh]
  have hone : 1≤n/1000 := by rw [hn]; nlinarith [sq_nonneg (q^2-1000)]
  have tlow : (32/100:ℝ)*n≤t := by
    have hh := (abs_le.mp habs).2
    dsimp [t] at *; linarith only [ht,hk,hh,hq3small,hone,npos]
  have thigh : t≤(34/100:ℝ)*n := by
    have hh := (abs_le.mp habs).1
    dsimp [t] at *; linarith only [ht,kbd',hh,hq2small,hq3small,npos]
  have tpos : 0<t := by linarith
  have hF : F.Nonempty := card_pos.mp (by exact_mod_cast (show (0:ℝ)<(F.card:ℝ) from tpos))
  obtain ⟨e,he,hgap⟩ := near_saturating_tree_edge F hF u B (7*q^10) edgeGap
  have target : 7*q^10/t≤22*q^6 := by
    apply (div_le_iff₀ tpos).2
    have hh := mul_le_mul_of_nonneg_right tlow (show 0≤22*q^6 by positivity)
    rw [hn] at hh
    nlinarith only [hh,show 0≤q^10 by positivity]
  have tmax : t*B≤n^3/54+q^10/8 := by linarith only [tBbd,shape_nonneg]
  have Kmax : K≤n^3/54+(41/8:ℝ)*q^10 := by
    change K≤A+n^2*H+3*n^3/H at hupper
    linarith only [hupper,sumBound,tmax,err]
  exact ⟨habs,tlow,thigh,tmax,Kmax,e,he,hgap.trans target⟩

theorem explicit_best_cut {q n H s k K : ℝ} (F : Finset E) (u : E → ℝ)
    (hq : 10^10 ≤ q) (hn : n=q^4)
    (hH : q^2≤H) (hH' : H≤q^2+1)
    (hs : 0≤s) (hsn : s≤n) (hk : 0≤k) (hks : H*k≤s)
    (ht : (F.card:ℝ)+1=n-s+k)
    (hu : ∀ e∈F,0≤u e ∧ u e≤s^2/8)
    (hlower : n^3/54-n^2/3≤K)
    (hupper : K≤(∑ e∈F,u e)+n^2*H+3*n^3/H) :
    |s-2*n/3|≤13*q^3 ∧
    (32/100:ℝ)*n≤F.card ∧ (F.card:ℝ)≤(34/100:ℝ)*n ∧
    ∃ e∈F, s^2/8-u e≤22*q^6 := by
  obtain ⟨snear,tl,tu,_,_,e,he,hgap⟩ :=
    explicit_best_cut_with_budget F u hq hn hH hH' hs hsn hk hks ht hu hlower hupper
  exact ⟨snear,tl,tu,e,he,hgap⟩

#print axioms explicit_best_cut_with_budget
#print axioms explicit_best_cut
end
end KiwiLean.S0007

````

## KiwiLean/S0007/ExtraAttachment.lean
SHA-256 9440849b1aa9e7b7882e7253f3141a95bd8d10da891aea2ca3ac83b22bfa5d90

````lean
import KiwiLean.S0007.BridgeSeries
import KiwiLean.S0007.NetworkBounds

/-! A sharper, finite version of the last attachment argument in §4.
Let two networks meet only through a unit bridge p--q. Adding a second
edge b--q decreases every cross resistance by at least 1/(2+R_A(b,p)).
If b and p already share a unit bond, this is at least 1/3, without any
large-clique hypothesis. Any additional edges or vertices only help. -/

open scoped BigOperators
open Finset KiwiLean.S0001
noncomputable section
namespace KiwiLean.S0007.Electrical

variable {V W Z : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype Z] [DecidableEq Z]

lemma voltage_drop_of_solution (N : Network V) (s t : V) (f : V → ℝ)
    (h : ∀ i, Cut.fullL N.c f i = Cut.cutDelta s i-Cut.cutDelta t i) (i j : V) :
    voltage N s t i-voltage N s t j = f i-f j := by
  have he := voltage_pair N f i j
  simp_rw [h] at he
  rw [sum_injection] at he
  exact (reciprocity N s t i j).trans he

abbrev unitJoin (A : Network V) (B : Network W) (p : V) (q : W) : Network (V ⊕ W) :=
  bridgeJoin A B p q 1 (by norm_num)

/-- A unit current from a second left terminal to the right attachment has
constant potential on the whole right network, and at least one unit of
potential everywhere on the left. -/
theorem attachment_transfer (A : Network V) (B : Network W) (p : V) (q : W)
    (b i : V) (j : W) :
    voltage (unitJoin A B p q) (.inl b) (.inr q) (.inl i) -
      voltage (unitJoin A B p q) (.inl b) (.inr q) (.inr j) =
      voltage A b p i+1 := by
  let v := voltage A b p
  let f : V ⊕ W → ℝ := Sum.elim (fun l ↦ v l+1) (fun _ ↦ 0)
  have he (z : V ⊕ W) : Cut.fullL (unitJoin A B p q).c f z =
      Cut.cutDelta (.inl b) z-Cut.cutDelta (.inr q) z := by
    rcases z with l|r
    · rw [join_left_L]
      have hL : Cut.fullL A.c (fun j ↦ f (.inl j)) l = Cut.fullL A.c v l := by
        simp [Cut.fullL,f]
      rw [hL]
      change Cut.fullL A.c (voltage A b p) l + _ * (1*((voltage A b p p+1)-0)) = _
      rw [voltage_laplacian,voltage_ground]
      simp [Cut.cutDelta]
    · rw [join_right_L]
      change Cut.fullL B.c (fun _ ↦ 0) r + _*(1*(0-(voltage A b p p+1))) = _
      rw [voltage_ground]
      simp [Cut.fullL,Cut.cutDelta]
  have hh := voltage_drop_of_solution (unitJoin A B p q) (.inl b) (.inr q) f he (.inl i) (.inr j)
  simpa only [f,Sum.elim_inl,Sum.elim_inr,sub_zero] using hh

theorem attachment_loss (A : Network V) (B : Network W) (p : V) (q : W)
    (b i : V) (j : W) :
    let J := unitJoin A B p q
    1/(2+resistance A b p) ≤ resistance J (.inl i) (.inr j) -
       resistance (addUnit J (.inl b) (.inr q)) (.inl i) (.inr j) := by
  dsimp only
  rw [resistance_update,attachment_transfer]
  have h := join_resistance_cross A B p q 1 (by norm_num) b q
  change resistance (unitJoin A B p q) (.inl b) (.inr q) = _ at h
  rw [resistance_self,add_zero,div_one] at h
  rw [h, show 1+(resistance A b p+1)=2+resistance A b p by ring]
  apply div_le_div_of_nonneg_right
  · have hh := (voltage_spec A b p).1 i
    nlinarith only [hh,sq_nonneg (voltage A b p i)]
  · linarith [resistance_nonneg A b p]

/-- Every cross pair loses at least 1/3 on any supernetwork containing
the original core and its extra attachment, using only b--p adjacency
of unit conductance. No assumption whatsoever on the inner structure
of the other component or on the resistances in the new graph. -/
theorem one_third_extra_attachment (A : Network V) (B : Network W) (p : V) (q : W)
    (b : V) (hb : b ≠ p) (hunit : 1 ≤ A.c b p) (C : Network Z) (e : V ⊕ W ↪ Z)
    (hc : ∀ u v, (addUnit (unitJoin A B p q) (.inl b) (.inr q)).c u v ≤ C.c (e u) (e v))
    (i : V) (j : W) :
    resistance C (e (.inl i)) (e (.inr j)) + 1/3 ≤
      resistance (unitJoin A B p q) (.inl i) (.inr j) := by
  have hnon := resistance_nonneg A b p
  have hu := own_bond_drop A b p hb
  have hR : resistance A b p ≤ 1 :=
    (by simpa using mul_le_mul_of_nonneg_right hunit hnon : resistance A b p ≤
      A.c b p*resistance A b p) |>.trans hu
  have hfrac : (1:ℝ)/3 ≤ 1/(2+resistance A b p) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have hdrop := attachment_loss A B p q b i j
  have hray := rayleigh_embedded (addUnit (unitJoin A B p q) (.inl b) (.inr q)) C e hc
    (.inl i) (.inr j)
  linarith

#print axioms attachment_transfer
#print axioms one_third_extra_attachment
end KiwiLean.S0007.Electrical

````

## KiwiLean/S0007/GraphRealization.lean
SHA-256 26fced70defbb40d266b5760f8fe91ae192907705f4ac736de1bbd84e4563e8b

````lean
import KiwiLean.S0007.BridgeInsertion

/-! Composition in the electrical proofs uses conductance networks. If the
pieces are ordinary simple graphs, the constructed competitors really are
ordinary simple graphs, with identical conductances and random walk. -/
noncomputable section
namespace KiwiLean.S0007.Electrical
variable {V W U : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype U] [DecidableEq U]

def SimpleUnit (N : Network V) : Prop :=
  (∀ i, N.c i i=0) ∧ ∀ i j, N.c i j=0 ∨ N.c i j=1

lemma simpleUnit_ofGraph (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) :
    SimpleUnit (ofGraph G hG) := by
  constructor
  · intro i; simp [ofGraph]
  · intro i j
    by_cases h : G.Adj i j <;> simp [ofGraph,h]

lemma simpleUnit_join (A : Network V) (B : Network W) (p : V) (q : W)
    (hA : SimpleUnit A) (hB : SimpleUnit B) : SimpleUnit (unitJoin A B p q) := by
  constructor
  · rintro (i|i)
    · exact hA.1 i
    · exact hB.1 i
  · rintro (i|i) (j|j)
    · exact hA.2 i j
    · change (if i=p ∧ j=q then (1:ℝ) else 0)=0 ∨ (if i=p ∧ j=q then (1:ℝ) else 0)=1
      split <;> simp
    · change (if i=q ∧ j=p then (1:ℝ) else 0)=0 ∨ (if i=q ∧ j=p then (1:ℝ) else 0)=1
      split <;> simp
    · exact hB.2 i j

/-- An irreducible loop-free 0/1 conductance matrix has a connected
simple-graph realization with exactly the same network (not just isomorphic
walk behavior). -/
theorem simpleUnit_realization (N : Network V) [Nonempty V] (h : SimpleUnit N) :
    ∃ (G : SimpleGraph V) (dG : DecidableRel G.Adj) (hG : G.Connected),
      @ofGraph V _ _ G dG hG=N := by
  classical
  let G : SimpleGraph V := {
    Adj := fun i j ↦ 0<N.c i j
    symm := ⟨fun i j hij ↦ by rwa [N.symm j i]⟩
    loopless := ⟨fun i ↦ by rw [h.1]; exact lt_irrefl _⟩ }
  let dG : DecidableRel G.Adj := Classical.decRel _
  have hG : G.Connected := ⟨fun i j ↦ (G.reachable_iff_reflTransGen i j).mpr
    (KiwiLean.S0001.Cut.cutIrreducible_path N.c N.connected i j)⟩
  refine ⟨G,dG,hG,?_⟩
  have hc : (@ofGraph V _ _ G dG hG).c=N.c := by
    funext i j
    change (if G.Adj i j then (1:ℝ) else 0)=_
    by_cases e : G.Adj i j
    · have hp : 0<N.c i j := e
      rcases h.2 i j with hz|ho
      · linarith
      · simp [e,ho]
    · have hp : ¬0<N.c i j := e
      have hz := le_antisymm (le_of_not_gt hp) (N.nonneg _ _)
      simp [e,hz]
  have ext' {A B : Network V} (hC : A.c=B.c) : A=B := by cases A; cases B; congr
  exact ext' hc

theorem inserted_simple_realization (A : Network V) (B : Network W) (P : Network U)
    (p : V) (q : W) (u v : U) (hA : SimpleUnit A) (hB : SimpleUnit B) (hP : SimpleUnit P) :
    ∃ (G : SimpleGraph ((V⊕U)⊕W)) (dG : DecidableRel G.Adj) (hG : G.Connected),
      @ofGraph _ _ _ G dG hG=insertMiddle A B P p q u v := by
  let : Nonempty ((V⊕U)⊕W) := ⟨.inr q⟩
  apply simpleUnit_realization
  exact simpleUnit_join _ B (.inr v) q (simpleUnit_join _ _ p u hA hP) hB

#print axioms inserted_simple_realization
end KiwiLean.S0007.Electrical

````

## KiwiLean/S0007/HeavyClusters.lean
SHA-256 c32317c6b8bb41518f35cb68b7ee8ab98d52c0ff9a7cd6e280dd2c5b97de9970

````lean
import KiwiLean.S0007.CorridorGeodesics
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

/-! The components of the heavy-incident-edge subgraph are exactly the
neighborhood clusters (with an additional singleton for every uncovered
light vertex). A double count of incidences on a geodesic gives a short
direct bound for the diameter of *every* component. -/
namespace KiwiLean.S0007
noncomputable section
open Finset
variable {V : Type*} [Fintype V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (h : ℕ)

def heavyGraph : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (h ≤ G.degree x ∨ h ≤ G.degree y)
  symm := ⟨fun _ _ a ↦ ⟨a.1.symm,a.2.symm⟩⟩
  loopless := ⟨fun _ a ↦ a.1.ne rfl⟩

instance heavyAdjDec : DecidableRel (heavyGraph G h).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (G.Adj i j ∧ (h≤G.degree i ∨ h≤G.degree j)))

abbrev clusterMap := (heavyGraph G h).connectedComponentMk

def clusterFiber (q : (heavyGraph G h).ConnectedComponent) : Finset V := by
  classical
  exact univ.filter (fun v ↦ clusterMap G h v=q)

@[simp] lemma mem_clusterFiber {q} {x : V} :
    x∈clusterFiber G h q ↔ clusterMap G h x=q := by classical simp [clusterFiber]

lemma heavy_neighbors_in_fiber (u : V) (hu : h≤G.degree u) :
    G.neighborFinset u ⊆ clusterFiber G h (clusterMap G h u) := by
  intro v hv
  apply (mem_clusterFiber G h).2
  exact SimpleGraph.ConnectedComponent.sound (G:=heavyGraph G h)
    (SimpleGraph.Adj.reachable (show (heavyGraph G h).Adj v u from
      ⟨((G.mem_neighborFinset _ _).mp hv).symm,Or.inr hu⟩))

lemma heavy_min_fiber {q} {x : V} (hx : x∈clusterFiber G h q) (hh : h≤G.degree x) :
    h ≤ (clusterFiber G h q).card := by
  rw [← (mem_clusterFiber G h).1 hx]
  exact hh.trans (card_le_card (heavy_neighbors_in_fiber G h x hh))

/-- Uniform geodesic bound for a single heavy cluster; no packing certificate
or construction hypotheses. Each removed light-light edge is irrelevant
inside a cluster, each geodesic edge touches a heavy vertex, and any vertex
is adjacent to at most three positions of this geodesic. -/
theorem heavy_fiber_diameter {x y : V} (hxy : clusterMap G h x=clusterMap G h y) :
    h * G.dist x y ≤ 6 * (clusterFiber G h (clusterMap G h x)).card := by
  classical
  let H := heavyGraph G h
  let C := clusterFiber G h (clusterMap G h x)
  obtain ⟨p,_,hlen⟩ := (SimpleGraph.ConnectedComponent.exact hxy).exists_path_of_dist
  let v : Fin (p.length+1) → V := fun i ↦ p.getVert i.val
  let wt : Fin (p.length+1) → ℕ := fun i ↦ if h ≤ G.degree (v i) then 1 else 0
  have hedge (i : Fin p.length) : 1 ≤ wt i.castSucc + wt i.succ := by
    have e : H.Adj (p.getVert i.val) (p.getVert (i.val+1)) := p.adj_getVert_succ i.isLt
    rcases e.2 with he|he
    · simp [wt,v,he]
    · simp [wt,v,he]
  have hcnt : p.length ≤ 2*∑ i, wt i := by
    have he := Finset.sum_le_sum (s:=Finset.univ) (fun i _ ↦ hedge i)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one,
      Finset.sum_add_distrib] at he
    have h₀ := Fin.sum_univ_succ wt
    have h₁ := Fin.sum_univ_castSucc wt
    omega
  have loc (i : Fin (p.length+1)) : clusterMap G h x=clusterMap G h (v i) :=
    SimpleGraph.ConnectedComponent.sound (p.take i.val).reachable
  let A (i : Fin (p.length+1)) (z : V) : ℕ := if H.Adj z (v i) then 1 else 0
  have col (z : V) : ∑ i, A i z ≤ 3 := by
    change (∑ i : Fin (p.length+1), if H.Adj z (v i) then (1:ℕ) else 0)≤3
    rw [Finset.sum_boole (R:=ℕ) (fun i ↦ H.Adj z (v i)) univ]
    exact shortest_neighborhood_card p hlen z
  have row (i : Fin (p.length+1)) : h*wt i ≤ ∑ z∈C, A i z := by
    by_cases heavy : h≤G.degree (v i)
    · have hset : C.filter (fun z ↦ H.Adj z (v i))=G.neighborFinset (v i) := by
        ext z
        simp only [mem_filter,SimpleGraph.mem_neighborFinset]
        constructor
        · intro hz; exact hz.2.1.symm
        · intro hz
          have hm := heavy_neighbors_in_fiber G h (v i) heavy ((G.mem_neighborFinset _ _).2 hz)
          have hh := loc i
          change z∈clusterFiber G h (clusterMap G h x) ∧ _
          rw [hh]
          exact ⟨hm,hz.symm,Or.inr heavy⟩
      change h*(if h≤G.degree (v i) then 1 else 0)≤∑ z∈C,if H.Adj z (v i) then 1 else 0
      rw [ite_eq_left heavy,mul_one,Finset.sum_boole (R:=ℕ) (fun z ↦ H.Adj z (v i)) C,
        hset,G.card_neighborFinset_eq_degree]
      exact heavy
    · simp [wt,heavy]
  have hdeg : h*∑ i, wt i ≤ 3*C.card := by
    calc
      _ = ∑ i,h*wt i := Finset.mul_sum ..
      _ ≤ ∑ i,∑ z∈C,A i z := Finset.sum_le_sum fun i _ ↦ row i
      _ = ∑ z∈C,∑ i,A i z := Finset.sum_comm
      _ ≤ ∑ _z∈C,3 := Finset.sum_le_sum fun z _ ↦ col z
      _ = _ := by simp [Nat.mul_comm]
  have hle : H≤G := fun _ _ he ↦ he.1
  have hdist : G.dist x y≤p.length := by simpa using G.dist_le (p.mapLe hle)
  calc
    _ ≤ h*(2*∑ i,wt i) := Nat.mul_le_mul_left _ (hdist.trans hcnt)
    _ = 2*(h*∑ i,wt i) := by ring
    _ ≤ 2*(3*C.card) := Nat.mul_le_mul_left _ hdeg
    _ = _ := by dsimp [C]; ring

/-- Absence of heavy vertices leaves a singleton component, not an
extra contracted light path. -/
theorem inactive_fiber_singleton (q : (heavyGraph G h).ConnectedComponent)
    (hx : ∀ x∈clusterFiber G h q, ¬h≤G.degree x) :
    (clusterFiber G h q).card = 1 := by
  classical
  induction q using SimpleGraph.ConnectedComponent.ind with
  | h x =>
    have hset : clusterFiber G h (clusterMap G h x)={x} := by
      ext y
      simp only [mem_clusterFiber,Finset.mem_singleton]
      constructor
      · intro hh
        by_contra hne
        let H := heavyGraph G h
        have reach : H.Reachable y x := SimpleGraph.ConnectedComponent.exact hh
        obtain ⟨z,e⟩ := (H.degree_pos_iff_exists_adj y).mp (reach.degree_pos_left hne)
        have hzy : clusterMap G h z=clusterMap G h y :=
          SimpleGraph.ConnectedComponent.sound e.symm.reachable
        rcases e.2 with h₁|h₂
        · exact hx _ ((mem_clusterFiber G h).2 hh) h₁
        · exact hx _ ((mem_clusterFiber G h).2 (hzy.trans hh)) h₂
      · rintro rfl; rfl
    simp [hset]

#print axioms heavy_fiber_diameter
#print axioms inactive_fiber_singleton
end
end KiwiLean.S0007

````

## KiwiLean/S0007/HeavyObjective.lean
SHA-256 7839cf2ebf08d56c7b464b50311affb6b4a07b4b81fc3207192d068b3fe88371

````lean
import KiwiLean.S0007.ClusterStats
import KiwiLean.S0007.ProjectObjective
import KiwiLean.S0007.NetworkBounds

/-! A finite, uniform global upper bound for genuine simple random walk,
via canonical degree clusters. No diameter, partition, resistance, cut
weight, or mass assumption on the input graph. -/
namespace KiwiLean.S0007
noncomputable section
open Finset Electrical
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Nontrivial V] in
private lemma graph_mass_witness (hc : G.Connected) (i : V) :
    degreeMass (ofGraph G hc) i=(G.degree i:ℝ) := by
  change (∑ j, if G.Adj i j then (1:ℝ) else 0)=_
  rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
  simp

/-- All objects are the canonical heavy-edge components of this very graph.
In particular the sum is over *actual* distinct edges of a quotient tree,
and a near-maximal cut therefore determines two actual disjoint dense cells. -/
theorem actual_tree_cut_witness (hc : G.Connected) (x : V) (h : ℕ) (hh : 0<h) :
    let Q := (heavyGraph G h).ConnectedComponent
    let f : V → Q := clusterMap G h
    let a : Q → ℝ := fun q ↦ (activeSize G h q:ℝ)
    let s : ℝ := ∑ q,a q
    let n : ℝ := Fintype.card V
    let H : ℝ := h
    let k : ℝ := ∑ q : Q,(activeFlag G h q:ℝ)
    let w : V → ℝ := fun i ↦ if h≤G.degree i then (G.degree i:ℝ) else 0
    let W := pushWeight f w
    let M := volume (ofGraph G hc)
    ∃ (T : SimpleGraph Q) (dT : DecidableRel T.Adj),
      letI := dT
      T.IsTree ∧ (T.edgeFinset.card:ℝ)+1=n-s+k ∧
      0≤s ∧ s≤n ∧ 0≤k ∧ H*k≤s ∧ 0<M ∧ M≤n^2 ∧
      (∀ q,0≤a q ∧ 0≤W q ∧ W q≤(a q)^2) ∧ weightMass W≤M ∧
      (∀ i j, H*(G.dist i j:ℝ) ≤ H*(T.dist (f i) (f j):ℝ)+6*s) ∧
      (∀ e∈T.edgeFinset, 0≤massOn W (rootSide T (f x) e)*massOn W (rootSide T (f x) e)ᶜ/M ∧
        massOn W (rootSide T (f x) e)*massOn W (rootSide T (f x) e)ᶜ/M≤s^2/8) ∧
      randomTarget (ofGraph G hc) x ≤
        (∑ e∈T.edgeFinset, massOn W (rootSide T (f x) e)*massOn W (rootSide T (f x) e)ᶜ/M)+
        n^2*H+3*n^3/H := by
  classical
  let Q := (heavyGraph G h).ConnectedComponent
  let f : V → Q := clusterMap G h
  let a : Q → ℝ := fun q ↦ (activeSize G h q:ℝ)
  let s : ℝ := ∑ q,a q
  let n : ℝ := Fintype.card V
  let H : ℝ := h
  let k : ℝ := ∑ q : Q,(activeFlag G h q:ℝ)
  let w : V → ℝ := fun i ↦ if h≤G.degree i then (G.degree i:ℝ) else 0
  let l : V → ℝ := fun i ↦ if h≤G.degree i then 0 else (G.degree i:ℝ)
  let d := degreeMass (ofGraph G hc)
  let M := weightMass d
  let R := resistance (ofGraph G hc)
  have he : d=w+l := by
    funext i; simp only [d,graph_mass_witness,w,l,Pi.add_apply]
    split <;> simp
  have hw (i) : 0≤w i := by dsimp [w]; split <;> positivity
  have hl (i) : 0≤l i := by dsimp [l]; split <;> positivity
  have ha (q) : 0≤a q := Nat.cast_nonneg _
  have sp : 0≤s := sum_nonneg fun q _ ↦ ha q
  have Hp : 0<H := by dsimp [H]; exact_mod_cast hh
  have np : 0≤n := Nat.cast_nonneg _
  have mpos : 0<M := volume_pos _
  have ltN (i) : (G.degree i:ℝ)≤n := by dsimp [n]; exact_mod_cast (G.degree_lt_card_verts i).le
  have hM : M≤n^2 := by
    calc
      _ = ∑ i,(G.degree i:ℝ) := by simp [M,weightMass,d,graph_mass_witness]
      _ ≤ ∑ _i : V,n := Finset.sum_le_sum fun i _ ↦ ltN i
      _ = n^2 := by simp [n,pow_two]
  have hL : weightMass l ≤ n*H := by
    calc
      _ ≤ ∑ _i : V,H := Finset.sum_le_sum fun i _ ↦ by
        dsimp [l]; split
        · exact Hp.le
        · rename_i hn; dsimp [H]; exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hn))
      _ = _ := by simp [n]
  have counts := contracted_counts G h
  have cnt : (Fintype.card Q:ℝ)+s=n+k := by
    dsimp [s,n,k,a]; exact_mod_cast counts.1
  have kbd : H*k≤s := by dsimp [H,k,s,a]; exact_mod_cast counts.2.1
  have sn : s≤n := by dsimp [s,a,n]; exact_mod_cast counts.2.2
  obtain ⟨T,ht,hd⟩ := heavy_metric_tree G h hc hh
  have err (i j) : R i j - (T.dist (f i) (f j):ℝ) ≤ 6*s/H := by
    apply (le_div_iff₀ Hp).2
    have hc' : H*(G.dist i j:ℝ)≤H*(T.dist (f i) (f j):ℝ)+6*s := by
      dsimp [H,s,a,f]; exact_mod_cast hd i j
    have hr := mul_le_mul_of_nonneg_left (resistance_le_graph_distance G hc i j) Hp.le
    change H*R i j ≤ _ at hr
    nlinarith only [hc',hr]
  have wbd (q : Q) : pushWeight f w q≤(a q)^2 := by
    have hsum : pushWeight f w q=∑ i∈clusterFiber G h q,w i := by
      simp [pushWeight,clusterFiber,Finset.sum_filter,f]
    rw [hsum]
    by_cases hact : clusterActive G h q
    · have hsize : a q = (clusterFiber G h q).card := by simp [a,activeSize,hact]
      rw [hsize,pow_two]
      calc
        _ ≤ ∑ _i∈clusterFiber G h q,((clusterFiber G h q).card:ℝ) :=
          Finset.sum_le_sum fun i hi ↦ by
            dsimp [w]; split
            · rename_i hh'
              have hs := card_le_card (heavy_neighbors_in_fiber G h i hh')
              rw [(mem_clusterFiber G h).1 hi] at hs
              exact_mod_cast hs
            · positivity
        _ = _ := by simp
    · have z (i) (hi : i∈clusterFiber G h q) : w i=0 := by
        have hni : ¬h≤G.degree i := fun hi' ↦ hact ⟨i,hi,hi'⟩
        simp [w,hni]
      rw [Finset.sum_eq_zero z]; positivity
  have wmass : weightMass (pushWeight f w) ≤ M := by
    rw [pushWeight_total]
    change weightMass w ≤ weightMass d
    rw [he,weightMass_add]
    linarith [show 0≤weightMass l from sum_nonneg (fun i _ ↦ hl i)]
  have wqp q : 0≤pushWeight f w q := sum_nonneg fun i _ ↦ by
    split <;> first | exact hw i | rfl
  have htcount : (T.edgeFinset.card:ℝ)+1=n-s+k := by
    have hc' : (T.edgeFinset.card:ℝ)+1=Fintype.card Q := by exact_mod_cast ht.card_edgeFinset
    linarith only [hc',cnt]
  have kp : 0≤k := Finset.sum_nonneg fun q _ ↦ Nat.cast_nonneg _
  have distbd (i j) : H*(G.dist i j:ℝ)≤H*(T.dist (f i) (f j):ℝ)+6*s := by
    dsimp [H,s,a,f]; exact_mod_cast hd i j
  let W := pushWeight f w
  have pos (L : Finset Q) : 0≤massOn W L := by
    rw [massOn_sum]; exact sum_nonneg fun q _ ↦ wqp q
  have individual (e : Sym2 Q) :
      0≤massOn W (rootSide T (f x) e)*massOn W (rootSide T (f x) e)ᶜ/M ∧
        massOn W (rootSide T (f x) e)*massOn W (rootSide T (f x) e)ᶜ/M≤s^2/8 := by
    refine ⟨div_nonneg (mul_nonneg (pos _) (pos _)) mpos.le,?_⟩
    have hh := cut_budget_of_clusters a W ha wqp wbd wmass (rootSide T (f x) e)
    apply (div_le_iff₀ mpos).2
    change _ ≤ s^2/8*M
    change _ ≤ M*s^2/8 at hh
    linarith only [hh]
  have hm' : 0 < weightMass (w+l) := he ▸ mpos
  have wle := projected_cut_sum T ht (f x) w l hw hl f R
    (6*s/H) n (by positivity) np err (fun i j ↦ (resistance_lt_card G hc i j).le) hm'
  rw [← he] at wle
  have wle' : weightedK d R ≤
      (∑ e∈T.edgeFinset,massOn W (rootSide T (f x) e)*massOn W (rootSide T (f x) e)ᶜ/M)+
          (6*s/H)*M/2+n*weightMass l := by
    simpa only [W,M,Finset.sum_div] using wle
  have e₂ := mul_le_mul_of_nonneg_left hL np
  have e₃ : s*M ≤ n^3 := by
    calc
      _ ≤ n*(n^2) := mul_le_mul sn hM mpos.le np
      _ = _ := by ring
  have ej : (6*s/H)*M/2 ≤ 3*n^3/H := by
    field_simp [Hp.ne']; nlinarith only [e₃]
  refine ⟨T,Classical.decRel _,ht,htcount,sp,sn,kp,kbd,mpos,hM,
    fun q ↦ ⟨ha q,wqp q,wbd q⟩,wmass,distbd,fun e _ ↦ individual e,?_⟩
  rw [kemeny_eq_weighted_resistance]
  change weightedK d R ≤ (∑ e∈T.edgeFinset,massOn W (rootSide T (f x) e)*massOn W (rootSide T (f x) e)ᶜ/M)+n^2*H+3*n^3/H
  nlinarith only [wle',e₂,ej]

/-- Sharp global finite upper bound, before optimizing s. -/
theorem arbitrary_graph_cluster_upper (hc : G.Connected) (x : V) (h : ℕ) (hh : 0<h) :
    ∃ s : ℝ, 0≤s ∧ s≤Fintype.card V ∧
      randomTarget (ofGraph G hc) x ≤
        ((Fintype.card V:ℝ)-s)*s^2/8+(Fintype.card V:ℝ)^2*(h:ℝ)+
        25*(Fintype.card V:ℝ)^3/(8*(h:ℝ)) := by
  classical
  let Q := (heavyGraph G h).ConnectedComponent
  let f : V → Q := clusterMap G h
  let a : Q → ℝ := fun q ↦ (activeSize G h q:ℝ)
  let s : ℝ := ∑ q,a q
  let n : ℝ := Fintype.card V
  let H : ℝ := h
  let k : ℝ := ∑ q : Q,(activeFlag G h q:ℝ)
  let w : V → ℝ := fun i ↦ if h≤G.degree i then (G.degree i:ℝ) else 0
  let W := pushWeight f w
  let M := volume (ofGraph G hc)
  have Hp : 0 < H := by dsimp [H]; exact_mod_cast hh
  have np : 0 ≤ n := Nat.cast_nonneg _
  obtain ⟨T, dt, ht⟩ := actual_tree_cut_witness G hc x h hh
  let : DecidableRel T.Adj := dt
  obtain ⟨_,cnt,sp,sn,_,kbd,_,_,_,_,_,cap,objective⟩ := ht
  let u := fun e ↦ massOn W (rootSide T (f x) e)*massOn W (rootSide T (f x) e)ᶜ/M
  change randomTarget (ofGraph G hc) x ≤ (∑ e∈T.edgeFinset,u e)+n^2*H+3*n^3/H at objective
  change (T.edgeFinset.card:ℝ)+1 = n-s+k at cnt
  change H*k≤s at kbd
  have cap' : (∑ e∈T.edgeFinset,u e) ≤ T.edgeFinset.card*(s^2/8) := by
    calc
      _ ≤ ∑ _e∈T.edgeFinset,s^2/8 := Finset.sum_le_sum fun e he ↦ (cap e he).2
      _ = _ := by simp
  have tbd : (T.edgeFinset.card:ℝ)≤n-s+k := by linarith only [cnt]
  have e₁ := mul_le_mul_of_nonneg_right tbd (sq_nonneg s)
  have K : k≤n/H := (le_div_iff₀ Hp).2 (by nlinarith only [kbd,sn])
  have e₄ : k*s^2 ≤ n/H*n^2 := mul_le_mul K (pow_le_pow_left₀ sp sn 2) (sq_nonneg _) (by positivity)
  have ex : (n/H*n^2)/8 + 3*n^3/H = 25*n^3/(8*H) := by ring
  refine ⟨s,sp,sn,?_⟩
  change randomTarget (ofGraph G hc) x ≤ (n-s)*s^2/8+n^2*H+25*n^3/(8*H)
  rw [← ex]
  nlinarith only [objective,cap',e₁,e₄]

/-- The uniform upper half of the Aldous–Fill leading-constant problem.
The value s=2n/3 is forced by the sharp cubic shape profile. -/
theorem arbitrary_graph_threshold_upper (hc : G.Connected) (x : V) (h : ℕ) (hh : 0<h) :
    randomTarget (ofGraph G hc) x ≤ (Fintype.card V:ℝ)^3/54+
      (Fintype.card V:ℝ)^2*(h:ℝ)+25*(Fintype.card V:ℝ)^3/(8*(h:ℝ)) := by
  obtain ⟨s,hs,_,hb⟩ := arbitrary_graph_cluster_upper G hc x h hh
  let n : ℝ := Fintype.card V
  have hn : 0≤n := Nat.cast_nonneg _
  have e : n^3/54-(n-s)*s^2/8=(3*s-2*n)^2*(3*s+n)/216 := by ring
  have err := mul_nonneg (sq_nonneg (3*s-2*n)) (by linarith : 0≤3*s+n)
  change _≤n^3/54+n^2*(h:ℝ)+25*n^3/(8*(h:ℝ))
  linarith only [hb,e,err]

#print axioms actual_tree_cut_witness
#print axioms arbitrary_graph_threshold_upper
end
end KiwiLean.S0007

````

## KiwiLean/S0007/IntegerOptimum.lean
SHA-256 b3e1c30604c15110c2174cc162e098607b6d4832391c7270930525f11346501d

````lean
import KiwiLean.S0007.Parameters
import Mathlib.Tactic

/-!
The exact optimal integer parameters conditional only on a loose balance
condition and optimality of the stated rational formula over barbell triples.
-/
namespace KiwiLean.S0007

theorem balance_improves {a b I : ℝ} (hI : 0 ≤ I)
    (ha : I/2+1 ≤ a) (hb : a+2 ≤ b) :
    objective a b I < objective (a+1) (b-1) I := by
  apply gain_improves <;> try linarith
  let x := a-I/2-1
  let y := b-a-2
  let z := I/2
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hy : 0 ≤ y := by dsimp [y]; linarith
  have hz : 0 ≤ z := by dsimp [z]; linarith
  have h := balance_gain x y z hx hy hz
  have e1 : z+x+1 = a := by dsimp [x,z]; ring
  have e2 : z+x+y+3 = b := by dsimp [x,y,z]; ring
  have e3 : 2*z = I := by dsimp [z]; ring
  have e4 : z+x+2 = a+1 := by dsimp [x,z]; ring
  have e5 : z+x+y+2 = b-1 := by dsimp [x,y,z]; ring
  simpa only [e1,e2,e3,e4,e5] using h

theorem even_up_improves {k I : ℝ} (hk : 3 ≤ k) (hI : k+2 ≤ I) :
    objective k k I < objective (k+1) (k+1) (I-2) := by
  apply gain_improves <;> try linarith
  let x := k-3
  let y := I-k-2
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hy : 0 ≤ y := by dsimp [y]; linarith
  have h := even_up_gain x y hx hy
  have e1 : x+3 = k := by dsimp [x]; ring
  have e2 : x+y+5 = I := by dsimp [x,y]; ring
  have e3 : x+4 = k+1 := by dsimp [x]; ring
  have e4 : x+y+3 = I-2 := by dsimp [x,y]; ring
  simpa only [e1,e2,e3,e4] using h

theorem even_down_improves {k I : ℝ} (hI : 2 ≤ I) (hk : I+2 ≤ k) :
    objective k k I < objective (k-1) (k-1) (I+2) := by
  apply gain_improves <;> try linarith
  let x := I-2
  let y := k-I-2
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hy : 0 ≤ y := by dsimp [y]; linarith
  have h := even_down_gain x y hx hy
  have e1 : x+y+4 = k := by dsimp [x,y]; ring
  have e2 : x+2 = I := by dsimp [x]; ring
  have e3 : x+y+3 = k-1 := by dsimp [x,y]; ring
  have e4 : x+4 = I+2 := by dsimp [x]; ring
  simpa only [e1,e2,e3,e4] using h

theorem odd_down_improves {k I : ℝ} (hI : 3 ≤ I) (hk : I ≤ k) :
    objective k (k+1) I < objective k k (I+1) := by
  apply gain_improves <;> try linarith
  let x := I-3
  let y := k-I
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hy : 0 ≤ y := by dsimp [y]; linarith
  have h := odd_down_gain x y hx hy
  have e1 : x+y+3 = k := by dsimp [x,y]; ring
  have e2 : x+y+4 = k+1 := by dsimp [x,y]; ring
  have e3 : x+3 = I := by dsimp [x]; ring
  have e4 : x+4 = I+1 := by dsimp [x]; ring
  simpa only [e1,e2,e3,e4] using h

theorem odd_up_improves {k I : ℝ} (hk : 3 ≤ k) (hI : k+1 ≤ I) :
    objective k (k+1) I < objective (k+1) (k+1) (I-1) := by
  apply gain_improves <;> try linarith
  let x := k-3
  let y := I-k-1
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hy : 0 ≤ y := by dsimp [y]; linarith
  have h := odd_up_gain x y hx hy
  have e1 : x+3 = k := by dsimp [x]; ring
  have e2 : x+4 = k+1 := by dsimp [x]; ring
  have e3 : x+y+4 = I := by dsimp [x,y]; ring
  have e4 : x+y+3 = I-1 := by dsimp [x,y]; ring
  simpa only [e1,e2,e3,e4] using h

def BarbellMax (a b I : ℕ) : Prop :=
  ∀ a' b' I' : ℕ, 0 < a' → 0 < b' → a'+b'+I' = a+b+I →
    objective a' b' I' ≤ objective a b I

theorem maximizing_parameters_ordered (a b I : ℕ) (hab : a ≤ b)
    (ha : 4 ≤ a) (hI : 4 ≤ I) (hnear : I+2 ≤ 2*a)
    (hmax : BarbellMax a b I) :
    a = b ∧ a = (a+b+I+1)/3 := by
  have haR : (4:ℝ) ≤ a := by exact_mod_cast ha
  have hIR : (4:ℝ) ≤ I := by exact_mod_cast hI
  have hnearR : (I:ℝ)+2 ≤ 2*a := by exact_mod_cast hnear
  have hbal : b ≤ a+1 := by
    by_contra hbal
    have hb2 : a+2 ≤ b := by omega
    have hb2R : (a:ℝ)+2 ≤ b := by exact_mod_cast hb2
    have h := balance_improves (a:=a) (b:=b) (I:=I)
      (by linarith) (by linarith) hb2R
    have hc := hmax (a+1) (b-1) I (by omega) (by omega) (by omega)
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one] at hc
    exact (not_lt_of_ge hc) h
  have hsame : a = b := by
    by_contra hn
    have hb : b = a+1 := by omega
    subst b
    by_cases h : I ≤ a
    · have hR : (I:ℝ) ≤ a := by exact_mod_cast h
      have hh := odd_down_improves (k:=a) (I:=I) (by linarith) hR
      have hc := hmax a a (I+1) (by omega) (by omega) (by omega)
      push_cast at hc
      exact (not_lt_of_ge hc) hh
    · have h' : a+1 ≤ I := by omega
      have hR : (a:ℝ)+1 ≤ I := by exact_mod_cast h'
      have hh := odd_up_improves (k:=a) (I:=I) (by linarith) hR
      have hc := hmax (a+1) (a+1) (I-1) (by omega) (by omega) (by omega)
      rw [Nat.cast_sub (by omega : 1 ≤ I)] at hc
      push_cast at hc
      exact (not_lt_of_ge hc) hh
  subst b
  have hup : I ≤ a+1 := by
    by_contra h
    have h' : a+2 ≤ I := by omega
    have hR : (a:ℝ)+2 ≤ I := by exact_mod_cast h'
    have hh := even_up_improves (k:=a) (I:=I) (by linarith) hR
    have hc := hmax (a+1) (a+1) (I-2) (by omega) (by omega) (by omega)
    rw [Nat.cast_sub (by omega : 2 ≤ I)] at hc
    push_cast at hc
    exact (not_lt_of_ge hc) hh
  have hdown : a ≤ I+1 := by
    by_contra h
    have h' : I+2 ≤ a := by omega
    have hR : (I:ℝ)+2 ≤ a := by exact_mod_cast h'
    have hh := even_down_improves (k:=a) (I:=I) (by linarith) hR
    have hc := hmax (a-1) (a-1) (I+2) (by omega) (by omega) (by omega)
    simp only [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one, Nat.cast_add,
      Nat.cast_ofNat] at hc
    exact (not_lt_of_ge hc) hh
  constructor <;> omega

/-- All globally maximizing triples satisfying the stated loose balance
conditions have the precise eventual clique order in the manuscript. -/
theorem maximizing_parameters (a b I : ℕ)
    (ha : 4 ≤ a) (hb : 4 ≤ b) (hI : 4 ≤ I)
    (hna : I+2 ≤ 2*a) (hnb : I+2 ≤ 2*b)
    (hmax : BarbellMax a b I) :
    a = b ∧ a = (a+b+I+1)/3 := by
  by_cases hab : a ≤ b
  · exact maximizing_parameters_ordered a b I hab ha hI hna hmax
  · have hmax' : BarbellMax b a I := by
      intro a' b' I' ha' hb' ht
      rw [objective_symm (b:ℝ) (a:ℝ)]
      exact hmax a' b' I' ha' hb' (by omega)
    have h := maximizing_parameters_ordered b a I (by omega) hb hI hnb hmax'
    omega

#print axioms maximizing_parameters

end KiwiLean.S0007

````

## KiwiLean/S0007/KemenyWalk.lean
SHA-256 bb1081b723ac660ac0e48311eed8183a338ae4432f843d296b14039cd1ddf79e

````lean
import KiwiLean.S0007.EdgeUpdate
import KiwiLean.S0001.HittingSeries
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! Exact bridge from the random-target (Kemeny) constant of a finite
non-lazy simple random walk to the degree-weighted resistance sum. Hitting
times are realized as sums of actual killed-transition survival probabilities,
not merely required to obey a first-step recurrence. -/

open scoped BigOperators
open Finset KiwiLean.S0001
noncomputable section
namespace KiwiLean.S0007.Electrical

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (N : Network V)

lemma degreeMass_nonneg (i : V) : 0 ≤ degreeMass N i :=
  Finset.sum_nonneg fun j _ ↦ N.nonneg i j

lemma degreeMass_pos [Nontrivial V] (i : V) : 0 < degreeMass N i := by
  obtain ⟨j, hj⟩ := exists_ne i
  have hp : ({i} : Finset V) ≠ univ := by
    intro he
    have hm : j ∈ ({i} : Finset V) := he ▸ mem_univ j
    exact hj (Finset.mem_singleton.mp hm)
  obtain ⟨u, hu, z, _, hz⟩ := N.connected {i} (by simp) hp
  have hi := Finset.mem_singleton.mp hu
  subst u
  exact Finset.sum_pos' (fun j _ ↦ N.nonneg _ _) ⟨z, mem_univ _, hz⟩

def volume : ℝ := weightMass (degreeMass N)

lemma volume_pos [Nontrivial V] : 0 < volume N :=
  Finset.sum_pos (fun i _ ↦ degreeMass_pos N i) univ_nonempty

/-- Target-first convention: `hit N y x` is the mean time from x to y. -/
def hit (y : V) : V → ℝ := Classical.choose
  (Poisson.exists_unique_dirichlet N.c (degreeMass N) y N.nonneg N.connected
    (degreeMass_nonneg N)).exists

lemma hit_spec (t : V) :
    (∀ i, 0 ≤ hit N t i) ∧ hit N t t = 0 ∧
      ∀ i ≠ t, Cut.fullL N.c (hit N t) i = degreeMass N i :=
  Classical.choose_spec (Poisson.exists_unique_dirichlet N.c (degreeMass N) t
    N.nonneg N.connected (degreeMass_nonneg N)).exists

@[simp] lemma hit_ground (t : V) : hit N t t = 0 := (hit_spec N t).2.1

def transition (i j : V) : ℝ := N.c i j / degreeMass N i

lemma transition_stochastic [Nontrivial V] (i : V) : (∑ j, transition N i j) = 1 := by
  simp only [transition, ← Finset.sum_div]
  exact div_self (degreeMass_pos N i).ne'

lemma stationary_transition [Nontrivial V] (j : V) :
    (∑ i, degreeMass N i / volume N * transition N i j) = degreeMass N j / volume N := by
  have h (i : V) : degreeMass N i / volume N * transition N i j = N.c j i/volume N := by
    unfold transition
    rw [N.symm i j]
    field_simp [(degreeMass_pos N i).ne', (volume_pos N).ne']
  simp_rw [h, ← Finset.sum_div]
  rfl

lemma hit_laplacian (t i : V) :
    Cut.fullL N.c (hit N t) i = degreeMass N i - volume N * Cut.cutDelta t i := by
  have hoff (j : V) (hj : j ≠ t) :
      Cut.fullL N.c (hit N t) j = degreeMass N j - volume N * Cut.cutDelta t j := by
    simpa [Cut.cutDelta, hj] using (hit_spec N t).2.2 j hj
  by_cases hi : i = t
  · subst i
    have hz := Cut.fullL_sum_zero N.c (balanced N) (hit N t)
    have hz' : (∑ j, (degreeMass N j - volume N * Cut.cutDelta t j)) = 0 := by
      simp [Finset.sum_sub_distrib, Cut.cutDelta, mul_ite, volume, weightMass]
    rw [← Finset.sum_erase_add univ _ (mem_univ t)] at hz hz'
    have hsub :
        (∑ j ∈ univ.erase t, Cut.fullL N.c (hit N t) j) =
        ∑ j ∈ univ.erase t, (degreeMass N j - volume N * Cut.cutDelta t j) :=
      Finset.sum_congr rfl fun j hj ↦ hoff j (Finset.ne_of_mem_erase hj)
    linarith
  · exact hoff i hi

lemma hit_first_step [Nontrivial V] (t : V) :
    hit N t = HittingSeries.alive t + HittingSeries.step (transition N) t (hit N t) := by
  ext i
  by_cases hi : i = t
  · subst i; simp [HittingSeries.alive, HittingSeries.step_apply]
  · have he := (hit_spec N t).2.2 i hi
    simp only [Cut.fullL, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at he
    change degreeMass N i * hit N t i - (∑ j, N.c i j * hit N t j) = degreeMass N i at he
    simp only [Pi.add_apply, HittingSeries.alive, HittingSeries.step_apply, hi, ite_false]
    unfold transition
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
    field_simp [(degreeMass_pos N i).ne']
    linarith only [he]

/-- At every start the mean is the sum of the probabilities of survival
past step n for the discrete-time walk with transition c(i,j)/d(i). -/
theorem hit_is_survival_sum [Nontrivial V] (t i : V) :
    HasSum (fun n ↦ HittingSeries.evolve (HittingSeries.step (transition N) t)
      n (HittingSeries.alive t) i) (hit N t i) := by
  let H := ∑ j, hit N t j
  apply HittingSeries.survival_series_eq _ _ _ H
  · exact fun a b ↦ div_nonneg (N.nonneg _ _) (degreeMass_nonneg N _)
  · exact (hit_spec N t).1
  · intro j
    by_cases hj : j = t
    · subst j; simp [HittingSeries.alive]
    · simp [HittingSeries.alive, hj]
      exact Finset.single_le_sum (fun k _ ↦ (hit_spec N t).1 k) (mem_univ j)
  · exact hit_first_step N t

/-- Tetali's potential-difference identity in unit-current form. -/
lemma hit_diff (x y t : V) :
    hit N t x - hit N t y = (∑ z, degreeMass N z * voltage N x y z) -
      volume N * voltage N x y t := by
  rw [← voltage_pair N (hit N t) x y]
  simp_rw [hit_laplacian, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun z _ ↦ mul_comm _ _
  · simp [Cut.cutDelta, mul_ite]
    ring

/-- The nonlazy commute time is total degree times effective resistance. -/
theorem commute (x y : V) : hit N y x + hit N x y = volume N * resistance N x y := by
  have h1 := hit_diff N x y x
  have h2 := hit_diff N x y y
  simp only [hit_ground, voltage_ground, mul_zero, sub_zero, zero_sub] at h1 h2
  unfold resistance
  linarith only [h1,h2]

def randomTarget (x : V) : ℝ := (∑ t, degreeMass N t * hit N t x) / volume N

theorem randomTarget_independent (x y : V) : randomTarget N x = randomTarget N y := by
  have hw (t : V) : degreeMass N t * (hit N t x-hit N t y) =
      degreeMass N t * (∑ z, degreeMass N z * voltage N x y z) -
      volume N * (degreeMass N t * voltage N x y t) := by
    rw [hit_diff]; ring
  have he := Finset.sum_congr (s₁ := univ) (s₂ := univ) rfl (fun t _ ↦ hw t)
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at he
  change _ = volume N * _ - volume N * _ at he
  unfold randomTarget
  congr 1
  linarith

/-- Exact normalization used by the barbell theorem: total degree times
the weighted resistance sum gives twice the double weighted hitting sum. -/
lemma double_hit_sum :
    2 * (∑ i, ∑ j, degreeMass N i * degreeMass N j * hit N j i) =
      volume N * weightSum (degreeMass N) (degreeMass N) (resistance N) := by
  let d := degreeMass N
  have hswap : (∑ i, ∑ j, d i*d j*hit N i j) = ∑ i, ∑ j, d i*d j*hit N j i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hp (i j : V) : d i*d j*hit N j i + d i*d j*hit N i j =
      volume N * (d i*d j*resistance N i j) := by
    rw [← mul_add, commute]
    ring
  unfold weightSum
  change 2*(∑ i, ∑ j, d i*d j*hit N j i) = _
  rw [two_mul, ← hswap]
  conv_lhs => lhs; rw [hswap]
  simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hp i j

/-- Formula for every start, not only after averaging over starts. -/
theorem kemeny_eq_weighted_resistance [Nontrivial V] (x : V) :
    randomTarget N x = weightedK (degreeMass N) (resistance N) := by
  let d := degreeMass N
  have h (i : V) : (∑ j, d j*hit N j i) = randomTarget N x * volume N := by
    rw [← randomTarget_independent N i x]
    unfold randomTarget
    field_simp [(volume_pos N).ne']
    rfl
  have hs : (∑ i, ∑ j, d i*d j*hit N j i) =
      volume N * (randomTarget N x * volume N) := by
    simp_rw [mul_assoc, ← Finset.mul_sum, h, ← Finset.sum_mul]
    rfl
  have he := double_hit_sum N
  change 2 * (∑ i, ∑ j, d i*d j*hit N j i) = _ at he
  rw [hs] at he
  have hm := (volume_pos N).ne'
  change randomTarget N x = (weightSum d d (resistance N)/2)/volume N
  apply (eq_div_iff hm).2
  apply (eq_div_iff (by norm_num : (2:ℝ) ≠ 0)).2
  exact mul_left_cancel₀ hm (by linarith only [he])

/-- An ordinary connected simple graph has unit conductances exactly on edges. -/
def ofGraph (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) : Network V where
  c i j := if G.Adj i j then 1 else 0
  nonneg i j := by split <;> norm_num
  symm i j := by by_cases h : G.Adj i j <;> simp [h, G.adj_comm j i]
  connected := by
    apply Cut.pathIrreducible_cut
    intro i j
    have h := (G.reachable_iff_reflTransGen i j).mp (hG i j)
    have hm : G.Adj ≤ (fun a b ↦ 0 < (if G.Adj a b then (1:ℝ) else 0)) :=
      fun a b hab ↦ by simp [hab]
    exact Relation.ReflTransGen.mono hm i j h

end KiwiLean.S0007.Electrical
#print axioms KiwiLean.S0007.Electrical.kemeny_eq_weighted_resistance
#print axioms KiwiLean.S0007.Electrical.hit_is_survival_sum

````

## KiwiLean/S0007/LayerBridges.lean
SHA-256 73b9c13c34f2233f7d4a4382d4f293493261a59344f240659fc27db0325e0959

````lean
import KiwiLean.S0007.BridgeResistance
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Order.Interval.Finset.Nat

/-! A short level-set proof of the corridor bridge count. No decomposition
into connected components of the exceptional subgraph or span-counting
hypothesis is needed. A single exceptional vertex spoils at most two cuts. -/
open Finset
noncomputable section
namespace KiwiLean.S0007.Electrical
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private lemma level_separator (G : SimpleGraph V) (ell : V → ℕ)
    (step : ∀ i j, G.Adj i j → ell j ≤ ell i+1)
    (k : ℕ) (a b s t : V)
    (ha : ∀ i, ell i=k → i=a) (hb : ∀ j, ell j=k+1 → j=b)
    (hs : ell s≤k) (ht : k<ell t) : ¬(G.deleteEdges {s(a,b)}).Reachable s t := by
  let H := G.deleteEdges {s(a,b)}
  have close (i j : V) (e : H.Adj i j) (hi : ell i≤k) : ell j≤k := by
    obtain ⟨had,he⟩ := SimpleGraph.deleteEdges_adj.mp e
    by_contra hn
    have hh := step i j had
    have hi' : i=a := ha i (by omega)
    have hj' : j=b := hb j (by omega)
    exact he (by simp [hi',hj'])
  have stay (z) (w : Relation.ReflTransGen H.Adj s z) : ell z≤k := by
    induction w with
    | refl => exact hs
    | tail _ e ih => exact close _ _ e ih
  intro hr
  exact (not_le_of_gt ht) (stay t ((H.reachable_iff_reflTransGen s t).mp hr))

/-- For an integer 1-Lipschitz labeling with endpoints at 0 and D,
assume that away from E each interior layer contains only its corridor
point. Then deleting at least D−2−2|E| distinct edges separates the
endpoints, and effective resistance is at least this large. -/
theorem layers_give_resistance (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (ell : V → ℕ) (step : ∀ i j, G.Adj i j → ell j≤ell i+1)
    (D : ℕ) (p : ℕ → V) (E : Finset V) (s t : V)
    (hs : ell s=0) (ht : ell t=D) (hp : ∀ i≤D, ell (p i)=i)
    (hcover : ∀ v∉E, 0<ell v → ell v<D → v=p (ell v)) :
    ((D-2-2*E.card : ℕ):ℝ) ≤ resistance (ofGraph G hG) s t := by
  classical
  let bad := E.image ell ∪ E.image (fun z ↦ ell z-1)
  let allCuts := Finset.Ico 1 (D-1)
  let good := allCuts \ bad
  have hbad : bad.card≤2*E.card := by
    have h := Finset.card_union_le (E.image ell) (E.image (fun z ↦ ell z-1))
    have h₁ := Finset.card_image_le (s:=E) (f:=ell)
    have h₂ := Finset.card_image_le (s:=E) (f:=fun z ↦ ell z-1)
    dsimp only [bad]; omega
  have hsize : D-2-2*E.card ≤ good.card := by
    have sub : allCuts ⊆ good ∪ bad := by
      intro k hk
      by_cases h : k∈bad
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hk,h⟩)
    have h₀ := (card_le_card sub).trans (Finset.card_union_le good bad)
    change (Finset.Ico 1 (D-1)).card ≤ _ at h₀
    rw [Nat.card_Ico] at h₀
    omega
  have bounds (k : good) : 1≤k.val ∧ k.val<D-1 :=
    Finset.mem_Ico.mp (Finset.mem_sdiff.mp k.property).1
  let a := fun k : good ↦ p k.val
  let b := fun k : good ↦ p (k.val+1)
  have he (k : good) : ell (a k)=k.val ∧ ell (b k)=k.val+1 := by
    have := bounds k
    exact ⟨hp _ (by omega),hp _ (by omega)⟩
  have hne : Function.Injective (fun k : good ↦ s(a k,b k)) := by
    intro k j hh
    rcases Sym2.eq_iff.mp hh with ⟨h,_⟩|⟨h,h'⟩
    · exact Subtype.ext ((he k).1.symm.trans ((congrArg ell h).trans (he j).1))
    · have h₁ := congrArg ell h; have h₂ := congrArg ell h'
      rw [(he k).1,(he j).2] at h₁
      rw [(he k).2,(he j).1] at h₂
      omega
  have sep (k : good) : ¬(G.deleteEdges {s(a k,b k)}).Reachable s t := by
    have hk := bounds k
    have hnot := (Finset.mem_sdiff.mp k.property).2
    apply level_separator G ell step k.val (a k) (b k) s t
    · intro z hz
      have hzE : z∉E := fun h ↦ hnot <| Finset.mem_union_left _ (Finset.mem_image.mpr ⟨z,h,hz⟩)
      simpa only [a,hz] using hcover z hzE (by omega) (by omega)
    · intro z hz
      have hzE : z∉E := fun h ↦ hnot <| Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨z,h,by omega⟩)
      simpa only [b,hz] using hcover z hzE (by omega) (by omega)
    · omega
    · omega
  have hl := separated_by_many_edges G hG s t a b hne sep
  rw [Fintype.card_coe] at hl
  exact (by exact_mod_cast hsize : ((D-2-2*E.card:ℕ):ℝ) ≤ good.card).trans hl

/-- Specialization with no labeling or bridge hypotheses: a *shortest*
cluster-to-cluster walk, and E covering all other vertices, suffice. -/
theorem resistance_of_shortest_cluster_corridor (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (A B E : Finset V) (a b s t : V)
    (w : G.Walk a b) (ha : a∈A) (hb : b∈B) (hs : s∈A) (ht : t∈B)
    (hmin : ∀ i∈A, ∀ j∈B, w.length≤G.dist i j)
    (hcover : ∀ v, v∈A ∨ v∈B ∨ v∈E ∨ ∃ i≤w.length, v=w.getVert i) :
    ((w.length-2-2*E.card:ℕ):ℝ) ≤ resistance (ofGraph G hG) s t := by
  classical
  let d := fun v ↦ A.inf' ⟨a,ha⟩ (fun u ↦ G.dist u v)
  let ell := fun v ↦ min w.length (d v)
  have exists_min (v : V) : ∃ u∈A, d v=G.dist u v :=
    Finset.exists_mem_eq_inf' ⟨a,ha⟩ (fun u ↦ G.dist u v)
  have d_le (v u : V) (hu : u∈A) : d v≤G.dist u v :=
    Finset.inf'_le (fun u ↦ G.dist u v) hu
  have levelA (v) (hv : v∈A) : ell v=0 := by
    have h := d_le v v hv
    rw [G.dist_self] at h
    dsimp only [ell]; omega
  have levelB (v) (hv : v∈B) : ell v=w.length := by
    obtain ⟨u,hu,he⟩ := exists_min v
    apply min_eq_left
    rw [he]
    exact hmin u hu v hv
  have step (i j) (had : G.Adj i j) : ell j≤ell i+1 := by
    obtain ⟨u,hu,he⟩ := exists_min i
    have htri := had.reachable.dist_triangle_right u
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr had] at htri
    have hle := d_le j u hu
    dsimp only [ell]; omega
  have path (i : ℕ) (hi : i≤w.length) : ell (w.getVert i)=i := by
    let x := w.getVert i
    have h₁ := d_le x a ha
    have hau := G.dist_le (w.take i)
    have hxb := G.dist_le (w.drop i)
    rw [SimpleGraph.Walk.take_length] at hau
    rw [SimpleGraph.Walk.drop_length] at hxb
    obtain ⟨u,hu,he⟩ := exists_min x
    have hlo := hmin u hu b hb
    have htri := hG.dist_triangle (u:=u) (v:=x) (w:=b)
    change min w.length (d x)=i
    change G.dist a x≤_ at hau
    change G.dist x b≤_ at hxb
    omega
  apply layers_give_resistance G hG ell step w.length w.getVert E s t (levelA s hs) (levelB t ht) path
  intro v hv hpos hlt
  rcases hcover v with hva|hvb|hvE|⟨i,hi,he⟩
  · have := levelA v hva; omega
  · have := levelB v hvb; omega
  · exact (hv hvE).elim
  · subst v; rw [path i hi]

#print axioms resistance_of_shortest_cluster_corridor
end KiwiLean.S0007.Electrical

````

## KiwiLean/S0007/MaximizerBestCut.lean
SHA-256 66b193d77d613afff242ad069ffe73f971f50cc3d238fba6aab25bfa13ba7e0d

````lean
import KiwiLean.S0007.ActualBestCutCells
import KiwiLean.S0007.BalancedComparator

/-! Concrete two-cell stability for a genuine global maximizer on an
arbitrary finite vertex type, not only for a supplied near-maximizer.
The comparison graph is explicitly realized on the same vertex type. -/
namespace KiwiLean.S0007
noncomputable section
open Electrical
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]

/-- Maximization ranges over all connected simple graphs on this vertex set.
The choice of starting vertex is immaterial by the connected-graph
random-target identity. -/
def IsGlobalKemenyMaximizer (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (x : V) : Prop :=
  ∀ (T : SimpleGraph V) (dT : DecidableRel T.Adj) (hT : T.Connected),
    randomTarget (@ofGraph _ _ _ T dT hT) x≤randomTarget (ofGraph G hc) x

/-- The balanced comparator, relabeled onto the original vertex set, is an
admissible competitor with the required finite-cubic lower bound. -/
theorem true_maximizer_comparison_lower (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (x : V) (hn : 18≤Fintype.card V)
    (hm : IsGlobalKemenyMaximizer G hc x) :
    (Fintype.card V:ℝ)^3/54-(Fintype.card V:ℝ)^2/3≤randomTarget (ofGraph G hc) x := by
  classical
  let n := Fintype.card V
  have hn' : 1<n := by dsimp [n]; omega
  let : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using hn')
  let e : V ≃ Fin n := Fintype.equivFin V
  obtain ⟨H,dH,hH,lower⟩ := same_order_balanced_comparator n hn
  let : DecidableRel H.Adj := dH
  let T := H.comap e
  let dT : DecidableRel T.Adj := Classical.decRel _
  let : DecidableRel T.Adj := dT
  let iso : T ≃g H := SimpleGraph.Iso.comap e H
  have ht := iso.connected_iff.mpr hH
  calc _ ≤ randomTarget (@ofGraph _ _ _ H dH hH) (e x) := lower (e x)
       _ = randomTarget (@ofGraph _ _ _ T dT ht) x := (randomTarget_graphIso T H ht hH iso x (e x)).symm
       _ ≤ _ := hm T dT ht

/-- A literal global maximizer above the explicit cutoff has two actual
opposite, large and nearly complete heavy cells on the very same certified
winning edge. The threshold is chosen canonically; no lower comparison,
abstract weights, cut partition, or stability premise is supplied. -/
theorem global_maximizer_has_two_dense_cells (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (x : V) (hn : 10^40≤Fintype.card V)
    (hm : IsGlobalKemenyMaximizer G hc x) :
    NearmaxCutCertificate G hc x (Real.sqrt (Real.sqrt (Fintype.card V))) ⌈Real.sqrt (Fintype.card V:ℝ)⌉₊ :=
  actual_nearmax_best_cut_cells G hc x (by exact_mod_cast hn)
    (true_maximizer_comparison_lower G hc x (by omega) hm)

#print axioms true_maximizer_comparison_lower
#print axioms global_maximizer_has_two_dense_cells
end
end KiwiLean.S0007

````

## KiwiLean/S0007/MaximizerTwoCorePath.lean
SHA-256 ca9bfee83669e7137f8670c04f6f027d3eeae15108fe06d0e2c55a1cb15cfcb5

````lean
import KiwiLean.S0007.MaximizerBestCut
import KiwiLean.S0007.TwoCoreGeodesic

/-! Compose the winning-edge fibers with an actual shortest walk in the
original graph. The selected labels, vertices, path and omitted set are
existential conclusions, not graph assumptions. -/
namespace KiwiLean.S0007
noncomputable section
open Finset Electrical
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]

abbrev activeCellSizes (G : SimpleGraph V) [DecidableRel G.Adj] (h : ℕ) :=
  fun i : (heavyGraph G h).ConnectedComponent ↦ (activeSize G h i:ℝ)

abbrev heavyCellWeights (G : SimpleGraph V) [DecidableRel G.Adj] (h : ℕ) :=
  pushWeight (clusterMap G h) (fun i ↦ if h≤G.degree i then (G.degree i:ℝ) else 0)

/-- Concretely indexed path data. The reverse-orientation inequalities are
included for applying the same switching theorem to the opposite end. -/
structure PhysicalCorePath (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected)
    (q : ℝ) (h : ℕ) (L : Finset (heavyGraph G h).ConnectedComponent)
    (α β : (heavyGraph G h).ConnectedComponent) {u v : V} (p : G.Walk u v) : Prop where
  left_mem : u∈clusterFiber G h α
  right_mem : v∈clusterFiber G h β
  left_active : clusterActive G h α
  right_active : clusterActive G h β
  left_card : ((clusterFiber G h α).card:ℝ)=activeCellSizes G h α
  right_card : ((clusterFiber G h β).card:ℝ)=activeCellSizes G h β
  weight_sq : ∀ i,heavyCellWeights G h i≤(activeCellSizes G h i)^2
  pair : DenseCutPair q (Fintype.card V) (activeCellSizes G h) (heavyCellWeights G h)
    (volume (ofGraph G hc)) L α β
  length_dist : p.length=G.dist u v
  minimal : ∀ i∈clusterFiber G h α,∀ j∈clusterFiber G h β,p.length≤G.dist i j
  reverse_minimal : ∀ j∈clusterFiber G h β,∀ i∈clusterFiber G h α,p.reverse.length≤G.dist j i
  count : let A := clusterFiber G h α; let B := clusterFiber G h β
    ((A∪B)∪corridorInterior p)ᶜ.card+A.card+B.card+(p.length-1)=Fintype.card V
  length_lower : 332*(Fintype.card V:ℝ)/1000≤p.length
  omitted_le : let A := clusterFiber G h α; let B := clusterFiber G h β
    (((A∪B)∪corridorInterior p)ᶜ.card:ℝ)≤655*q^2
  reverse_omitted_le : let A := clusterFiber G h α; let B := clusterFiber G h β
    (((B∪A)∪corridorInterior p.reverse)ᶜ.card:ℝ)≤655*q^2
  cross_resistance : let A := clusterFiber G h α; let B := clusterFiber G h β
    ∀ i∈A,∀ j∈B,((p.length-2-2*((A∪B)∪corridorInterior p)ᶜ.card:ℕ):ℝ)≤resistance (ofGraph G hc) i j

/-- Output also retains the concrete quotient edge for later cut-mass bounds. -/
def HasActualTwoCorePath (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected)
    (x : V) (q : ℝ) (h : ℕ) : Prop :=
  let Q := (heavyGraph G h).ConnectedComponent
  ∃ (T : SimpleGraph Q) (dT : DecidableRel T.Adj),
    letI := dT
    ∃ (e : Sym2 Q) (α β : Q) (u v : V) (p : G.Walk u v),
      T.IsTree ∧ e∈T.edgeFinset ∧ (T.edgeFinset.card:ℝ)-p.length≤123*q^2 ∧
      PhysicalCorePath G hc q h (rootSide T (clusterMap G h x) e) α β p

/-- The selected two-dense-cell certificate produces a shortest path with
at most `655*sqrt n` omitted vertices and length at least `.332*n`. -/
theorem actual_two_core_path_of_cut (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (x : V) (q : ℝ) (h : ℕ) (hq : 10^10≤q)
    (hn : (Fintype.card V:ℝ)=q^4) (hH : q^2≤h) (hH' : (h:ℝ)≤q^2+1)
    (hlower : (Fintype.card V:ℝ)^3/54-(Fintype.card V:ℝ)^2/3≤randomTarget (ofGraph G hc) x)
    (cut : NearmaxCutCertificate G hc x q h) : HasActualTwoCorePath G hc x q h := by
  classical
  let n : ℝ := Fintype.card V
  let a := activeCellSizes G h
  let W := heavyCellWeights G h
  let s := ∑ i,a i
  have qp : 0<q := by linarith only [hq]
  have hh : 0<h := by exact_mod_cast ((sq_pos_of_pos qp).trans_le hH)
  obtain ⟨T,dec,rest⟩ := cut
  let : DecidableRel T.Adj := dec
  obtain ⟨e,α,β,hTree,he,hct,hs,hsn,hk,_,hM,hMM,hall,snear,_,_,tB,_,hα,hβ,cα,cβ,pair⟩ := rest
  let A := clusterFiber G h α
  let B := clusterFiber G h β
  obtain ⟨u,hu,v,hv,p,hp,hmin,hcount,hupp,hres⟩ := two_heavy_cells_geodesic G hc h hh α β pair.distinct x
  let O := ((A∪B)∪corridorInterior p)ᶜ
  let X := cellRemainder a α β
  have uv : u≠v := by
    rintro rfl
    exact pair.distinct (((mem_clusterFiber G h).mp hu).symm.trans ((mem_clusterFiber G h).mp hv))
  have dpos : 0<p.length := by
    rw [hp]; exact Nat.pos_of_ne_zero (fun hz ↦ uv (hc.dist_eq_zero_iff.mp hz))
  have dR : 1≤(p.length:ℝ) := by exact_mod_cast dpos
  have ncount : O.card+A.card+B.card+(p.length-1)=Fintype.card V := hcount
  have cR : (O.card:ℝ)+(A.card:ℝ)+(B.card:ℝ)+((p.length:ℝ)-1)=n := by
    have H := congrArg (fun z : ℕ ↦ (z:ℝ)) ncount
    simpa only [Nat.cast_add,Nat.cast_sub (show 1≤p.length from dpos),Nat.cast_one] using H
  change (A.card:ℝ)=a α at cα
  change (B.card:ℝ)=a β at cβ
  rw [cα,cβ] at cR
  have size : a α+a β+X=s := by dsimp only [s,X,cellRemainder]; ring
  obtain ⟨td,om,dl⟩ := long_corridor_few_omissions hq hn hH hH' hs hsn hk hct snear
    pair.budget_lower hM.le hMM (hall α).1 (hall β).1 pair.remaining_nonneg pair.remaining_le size
    pair.remaining_mass pair.cross_le dR cR tB hlower hupp
  have revMin (j) (hj : j∈B) (i) (hi : i∈A) : p.reverse.length≤G.dist j i := by
    rw [SimpleGraph.Walk.length_reverse,SimpleGraph.dist_comm (G:=G) (u:=j) (v:=i)]; exact hmin i hi j hj
  have revCount := (actual_corridor_partition B A p.reverse hv hu revMin (by simpa using dpos)).2.2.2
  have revCard : ((B∪A)∪corridorInterior p.reverse)ᶜ.card=O.card := by
    rw [SimpleGraph.Walk.length_reverse] at revCount
    omega
  refine ⟨T,dec,e,α,β,u,v,p,hTree,he,td,?_⟩
  exact {
    left_mem := hu
    right_mem := hv
    left_active := hα
    right_active := hβ
    left_card := cα
    right_card := cβ
    weight_sq := fun i ↦ (hall i).2.2
    pair := pair
    length_dist := hp
    minimal := hmin
    reverse_minimal := revMin
    count := hcount
    length_lower := by linarith only [dl]
    omitted_le := om
    reverse_omitted_le := by change ((((B∪A)∪corridorInterior p.reverse)ᶜ.card):ℝ)≤_; rw [revCard]; exact om
    cross_resistance := hres }

theorem actual_nearmax_two_core_path_at_scale (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (x : V) (q : ℝ) (h : ℕ) (hq : 10^10≤q)
    (hn : (Fintype.card V:ℝ)=q^4) (hH : q^2≤h) (hH' : (h:ℝ)≤q^2+1)
    (hlower : (Fintype.card V:ℝ)^3/54-(Fintype.card V:ℝ)^2/3≤randomTarget (ofGraph G hc) x) :
    HasActualTwoCorePath G hc x q h :=
  actual_two_core_path_of_cut G hc x q h hq hn hH hH' hlower
    (actual_best_cut_cells_at_scale G hc x q h hq hn hH hH' hlower)

/-- Reusable explicit canonical scale for the cutoff and local thresholds. -/
theorem canonical_kemeny_scale {n : ℝ} (hn : 10^40≤n) :
    let q := Real.sqrt (Real.sqrt n); let h := ⌈Real.sqrt n⌉₊
    10^10≤q ∧ n=q^4 ∧ q^2≤h ∧ (h:ℝ)≤q^2+1 ∧ 0<h := by
  let r := Real.sqrt n
  let q := Real.sqrt r
  have rp : 0≤r := Real.sqrt_nonneg _
  have qp : 0≤q := Real.sqrt_nonneg _
  have r2 : r^2=n := Real.sq_sqrt (by linarith only [hn])
  have q2 : q^2=r := Real.sq_sqrt rp
  have rlower : 10^20≤r := by
    apply (sq_le_sq₀ (by norm_num) rp).mp
    calc (10^20:ℝ)^2=10^40 := by norm_num
         _≤n := hn
         _=r^2 := r2.symm
  have qlower : 10^10≤q := by
    apply (sq_le_sq₀ (by norm_num) qp).mp
    calc (10^10:ℝ)^2=10^20 := by norm_num
         _≤r := rlower
         _=q^2 := q2.symm
  have ord : n=q^4 := by calc n=r^2 := r2.symm
                              _=(q^2)^2 := congrArg (·^2) q2.symm
                              _=q^4 := by ring
  change 10^10≤q ∧ n=q^4 ∧ q^2≤⌈r⌉₊ ∧ (⌈r⌉₊:ℝ)≤q^2+1 ∧ 0<⌈r⌉₊
  refine ⟨qlower,ord,by rw [q2];exact Nat.le_ceil _,by rw [q2];exact (Nat.ceil_lt_add_one rp).le,?_⟩
  have z : 0<(⌈r⌉₊:ℝ) := (by linarith only [rlower] : 0<r).trans_le (Nat.le_ceil r)
  exact_mod_cast z

/-- A genuine global maximizer, with canonical threshold and no
assumptions about its shape, has a long path between its winning fibers. -/
theorem global_maximizer_has_two_core_path (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (x : V) (hn : 10^40≤Fintype.card V)
    (hm : IsGlobalKemenyMaximizer G hc x) :
    HasActualTwoCorePath G hc x (Real.sqrt (Real.sqrt (Fintype.card V))) ⌈Real.sqrt (Fintype.card V:ℝ)⌉₊ := by
  obtain ⟨hq,hN,hh,hh',_⟩ := canonical_kemeny_scale (show 10^40≤(Fintype.card V:ℝ) by exact_mod_cast hn)
  exact actual_nearmax_two_core_path_at_scale G hc x _ _ hq hN hh hh'
    (true_maximizer_comparison_lower G hc x (by omega) hm)

#print axioms actual_two_core_path_of_cut
#print axioms global_maximizer_has_two_core_path
end
end KiwiLean.S0007

````

## KiwiLean/S0007/NearCoreForcing.lean
SHA-256 8b47e3fa7d2219ba6a008606cb317019090d13029b65361bf10fb83dafcff084

````lean
import KiwiLean.S0007.TwoCoreGeodesic
import KiwiLean.S0007.HeavyObjective
import KiwiLean.S0007.CoreExtraction
import KiwiLean.S0007.CorridorSeal

/-! No asymptotic or resistance margin remains in the local insertion
criterion. Every two vertices within two steps of the same end whose
common-neighbour set has ≥⌈2√n⌉ members are adjacent at an extremizer.
The loose constants permit an elementary integer cutoff. -/
namespace KiwiLean.S0007
noncomputable section
open Finset Electrical
open scoped BigOperators Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma quantitative_switch_margin {q n H M W K c u v : ℝ} {D O : ℕ}
    (hq : 10^10≤q) (hn : n=q^4) (hH : q^2≤H) (hH' : H≤q^2+1)
    (hM : 0≤M) (hM' : M≤6*n^2/25) (hW : 11*n^2/100≤W)
    (hK : K≤n^3/54+n^2*H+25*n^3/(8*H))
    (hD : 332*n/1000≤D) (hO : (O:ℝ)≤655*q^2) (hk : 2*q^2≤c)
    (hu : u≤2) (hv : v≤2) :
    2*(M+2)^2<c^2*((2*((D-2-2*O:ℕ):ℝ)-u-v)*W-2*K) := by
  have qp : 0<q := by linarith
  have np : 0<n := by rw [hn]; positivity
  have hp : 0<H := (sq_pos_of_pos qp).trans_le hH
  have huge : 2000000≤q^2 := by nlinarith only [sq_nonneg (q-1),hq]
  have small : q^8≤q^10 := by
    have := mul_le_mul_of_nonneg_right (show 1≤q^2 by linarith) (show 0≤q^8 by positivity)
    nlinarith only [this]
  have rat : n^2*H≤2*q^10 := by
    have := mul_le_mul_of_nonneg_left hH' (sq_nonneg n)
    rw [hn] at this ⊢
    nlinarith only [this,small]
  have rat' : 25*n^3/(8*H)≤4*q^10 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have := mul_le_mul_of_nonneg_left hH (show 0≤q^10 by positivity)
    rw [hn];nlinarith only [this,show 0≤q^12 by positivity]
  have gap := mul_le_mul_of_nonneg_right huge (show 0≤q^10 by positivity)
  have kbd : K≤19*n^3/1000 := by
    calc _ ≤ n^3/54+6*q^10 := by linarith only [hK,rat,rat']
         _ ≤ _ := by rw [hn];nlinarith only [gap,show 0≤q^10 by positivity]
  have g : 33*n/100≤((D-2-2*O:ℕ):ℝ)-2 := by
    have castSub (i j : ℕ) : (i:ℝ)-j≤((i-j:ℕ):ℝ) := by
      by_cases hj : j ≤ i
      · rw [Nat.cast_sub hj]
      · rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero]
        exact sub_nonpos.mpr (by exact_mod_cast (show i ≤ j by omega))
    have cx := castSub D 2
    have cy := castSub (D-2) (2*O)
    push_cast at cx cy
    have z := mul_le_mul_of_nonneg_right huge (sq_nonneg q)
    have err : 1310*q^2+4≤n/1000 := by rw [hn]; nlinarith only [z,huge]
    linarith only [cx,cy,hD,hO,err,np]
  have numer : n^3/30≤(2*((D-2-2*O:ℕ):ℝ)-u-v)*W-2*K := by
    have low : 66*n/100≤2*((D-2-2*O:ℕ):ℝ)-u-v := by linarith only [g,hu,hv]
    have prod := mul_le_mul low hW (by positivity : 0≤11*n^2/100) (by linarith : 0≤2*((D-2-2*O:ℕ):ℝ)-u-v)
    nlinarith only [prod,kbd,show 0≤n^3 by positivity]
  have size : M+2≤n^2/4 := by
    have nn : 200≤n^2 := by
      rw [hn]; have h := sq_nonneg (q^2-1); have h' := sq_nonneg (q^4-1)
      nlinarith only [h,h',huge]
    linarith only [hM',nn]
  have lhs := pow_le_pow_left₀ (show 0≤M+2 by linarith) size 2
  have c2 : 4*n≤c^2 := by
    have hh := pow_le_pow_left₀ (show 0≤2*q^2 by positivity) hk 2
    rw [hn];nlinarith only [hh]
  have rhs := mul_le_mul c2 numer (by positivity : 0≤n^3/30) (sq_nonneg c)
  nlinarith only [lhs,rhs,show 0<n^4 by positivity]

/-- Every ingredient of the analytic short-edge margin is supplied
explicitly by the actual two-core path, its complement, and degree masses. -/
theorem explicit_near_core_forcing (G : SimpleGraph V) [DecidableRel G.Adj] [Nontrivial V]
    (hc : G.Connected) (A B : Finset V) {a b : V} (p : G.Walk a b)
    (ha : a∈A) (hb : b∈B) (hmin : ∀ i∈A,∀ j∈B,p.length≤G.dist i j)
    (x₀ : V) (q : ℝ) (h k : ℕ) (hh : 0<h) (hq : 10^10≤q)
    (hn : (Fintype.card V:ℝ)=q^4) (hH : q^2≤h) (hH' : (h:ℝ)≤q^2+1) (hk : 2*q^2≤k)
    (hM : volume (ofGraph G hc)≤6*(Fintype.card V:ℝ)^2/25)
    (hW : 11*(Fintype.card V:ℝ)^2/100≤massOn (degreeMass (ofGraph G hc)) B)
    (hD : 332*(Fintype.card V:ℝ)/1000≤p.length)
    (hO : (((A∪B)∪corridorInterior p)ᶜ.card:ℝ)≤655*q^2)
    (hmax : ∀ x y, randomTarget (ofGraph (G ⊔ SimpleGraph.edge x y)
      (hc.mono le_sup_left)) x₀≤randomTarget (ofGraph G hc) x₀) :
    ∀ x y : V, (∃ i∈A,G.dist i x≤2) → (∃ j∈A,G.dist j y≤2) → x≠y →
    ∀ C : Finset V,k≤C.card → (∀ z∈C,G.Adj x z ∧ G.Adj y z) → G.Adj x y := by
  intro x y hx hy hxy C hC hadj
  obtain ⟨i,hi,hix⟩ := hx
  obtain ⟨j,hj,hjy⟩ := hy
  let E := ((A∪B)∪corridorInterior p)ᶜ
  have cover (v : V) : v∈A ∨ v∈B ∨ v∈E ∨ ∃ l≤p.length,v=p.getVert l := by
    by_cases h₁ : v∈A
    · exact Or.inl h₁
    by_cases h₂ : v∈B
    · exact Or.inr (Or.inl h₂)
    by_cases h₃ : v∈E
    · exact Or.inr (Or.inr (Or.inl h₃))
    have hI : v∈corridorInterior p := by simpa [E,h₁,h₂] using h₃
    obtain ⟨l,_,hl,hv⟩ := (mem_corridorInterior p v).mp hI
    exact Or.inr (Or.inr (Or.inr ⟨l,hl.le,hv⟩))
  have qp : 0<q := by linarith
  have Cbound : 2*q^2≤(C.card:ℝ) := hk.trans (by exact_mod_cast hC)
  have nz : 0<C.card := by
    exact_mod_cast (show (0:ℝ)<C.card from lt_of_lt_of_le (by positivity) Cbound)
  apply force_corridor_edge G hc A B E C (s:=i) (t:=j) p ha hb hi hj hmin cover x₀
    (hmax x y) hxy (card_pos.mp nz) (fun z hz ↦ (hadj z hz).1) (fun z hz ↦ (hadj z hz).2)
  exact quantitative_switch_margin hq hn hH hH' (volume_pos _).le hM hW
    (arbitrary_graph_threshold_upper G hc x₀ h hh) hD hO Cbound (by exact_mod_cast hix) (by exact_mod_cast hjy)

/-- The heavy mass and volume inputs of explicit_near_core_forcing are
numerical consequences of the extracted square deficits. The 0.335n
bounds concern the two *sides*; the 0.332n bound concerns one actual cell. -/
theorem extracted_mass_caps {q n H a b A W M : ℝ} (hq : 10^10≤q) (hn : n=q^4)
    (hH : H≤q^2+1) (ha : 0≤a) (hb : 0≤b) (ha' : a≤335*n/1000) (hb' : b≤335*n/1000)
    (hM : M≤a^2+b^2+n*H) (hA : 332*n/1000≤A) (hW : A^2-W≤90*q^6) :
    M≤6*n^2/25 ∧ 11*n^2/100≤W := by
  have qp : 0<q := by linarith
  have np : 0<n := by rw [hn];positivity
  have huge : 2000000≤q^2 := by nlinarith only [sq_nonneg (q-1),hq]
  have h₁ := pow_le_pow_left₀ ha ha' 2
  have h₂ := pow_le_pow_left₀ hb hb' 2
  have h₃ := pow_le_pow_left₀ (show 0≤332*n/1000 by positivity) hA 2
  have hh := mul_le_mul_of_nonneg_left hH np.le
  have g₁ := mul_le_mul_of_nonneg_right huge (show 0≤q^4 by positivity)
  have g₂ := mul_le_mul_of_nonneg_right huge (show 0≤q^6 by positivity)
  rw [hn] at h₁ h₂ h₃ hh hM ⊢
  constructor <;> nlinarith only [hM,h₁,h₂,h₃,hh,huge,g₁,g₂,hW]

/-- At the best cut the whole volume is no greater than the two square
budgets plus the light-degree mass. Each actual selected fiber has
physical degree mass at least its heavy mass Wq. -/
theorem actual_degree_mass_caps (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (h : ℕ) (L : Finset (heavyGraph G h).ConnectedComponent) :
    let f := clusterMap G h
    let a := fun p ↦ (activeSize G h p:ℝ)
    let w := fun i ↦ if h≤G.degree i then (G.degree i:ℝ) else 0
    let W := pushWeight f w
    (∀ p,W p≤(a p)^2) →
    volume (ofGraph G hc)≤(∑p∈L,a p)^2+(∑p∈Lᶜ,a p)^2+(Fintype.card V:ℝ)*h ∧
      ∀ p,W p≤massOn (degreeMass (ofGraph G hc)) (clusterFiber G h p) := by
  classical
  let f := clusterMap G h
  let a := fun p ↦ (activeSize G h p:ℝ)
  let w := fun i ↦ if h≤G.degree i then (G.degree i:ℝ) else 0
  let W := pushWeight f w
  change (∀ p,W p≤(a p)^2) → _
  intro hsq
  let d := degreeMass (ofGraph G hc)
  let l (i : V) := if h≤G.degree i then (0:ℝ) else G.degree i
  have fd (i : V) : d i=(G.degree i:ℝ) := by
    change (∑j,if G.Adj i j then (1:ℝ) else 0)=_
    rw [← G.card_neighborFinset_eq_degree,G.neighborFinset_eq_filter];simp
  have de : d=w+l := by
    funext i;by_cases he : h≤G.degree i <;> simp [fd,w,l,he]
  have cap (i : V) : l i≤h := by
    by_cases he : h≤G.degree i
    · simp [l,he]
    · simp only [l,ite_eq_right he];exact_mod_cast (show G.degree i≤h by omega)
  have light : weightMass l≤(Fintype.card V:ℝ)*h := by
    simpa [weightMass,nsmul_eq_mul] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ ↦ cap i)
  have part (S : Finset _) : (∑p∈S,W p)≤(∑p∈S,a p)^2 :=
    (Finset.sum_le_sum (fun p _ ↦ hsq p)).trans
      (Finset.sum_sq_le_sq_sum_of_nonneg (fun p _ ↦ Nat.cast_nonneg _))
  have tot : (∑p∈L,W p)+(∑p∈Lᶜ,W p)=weightMass w := by
    rw [Finset.sum_add_sum_compl]; exact pushWeight_total f w
  constructor
  · change weightMass d≤_
    rw [de,weightMass_add]
    linarith only [part L,part Lᶜ,tot,light]
  · intro p
    change (∑i,if f i=p then w i else 0)≤∑i,onSet d (clusterFiber G h p) i
    apply Finset.sum_le_sum
    intro i _
    by_cases hp : f i=p
    · have hmem : i∈clusterFiber G h p := (mem_clusterFiber G h).2 hp
      simp only [onSet,ite_eq_left hp,ite_eq_left hmem,fd]
      by_cases he : h≤G.degree i <;> simp [w,he]
    · have hmem : i∉clusterFiber G h p := fun hi ↦ hp ((mem_clusterFiber G h).1 hi)
      simp [hp,hmem,onSet]

/-- The canonical rounded prune-and-seal step. The hforce hypothesis is
precisely the conclusion of explicit_near_core_forcing, not an additional
graph hypothesis once the two core bounds have been established. -/
theorem large_sealed_core (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (t k : ℕ) (q : ℝ) (hq : 10^10≤q) (hn : (Fintype.card V:ℝ)=q^4)
    (hA : 332*(Fintype.card V:ℝ)/1000≤A.card)
    (ht : (Fintype.card V:ℝ)/20≤t) (ht' : (t:ℝ)≤(Fintype.card V:ℝ)/20+1)
    (hk : 2*q^2≤k) (hk' : (k:ℝ)≤2*q^2+1)
    (hmiss : ((∑x∈A,(absent G A x).card:ℕ):ℝ)≤90*q^6)
    (hforce : ∀ x y : V,(∃ i∈A,G.dist i x≤2) → (∃ j∈A,G.dist j y≤2) → x≠y →
      ∀ C : Finset V,k≤C.card → (∀ z∈C,G.Adj x z ∧ G.Adj y z) → G.Adj x y) :
    let P := pruned G A t
    let S := corridorSeal G P
    (A.card:ℝ)-P.card≤1800*q^2 ∧ P⊆S ∧ G.IsClique (S : Set V) ∧
      (∀ a∈P,∀ x∈S,G.dist a x≤1) ∧ (∀ z∉S,(S.filter (G.Adj z)).card<k) := by
  classical
  let P := pruned G A t
  have hsub : P⊆A := Finset.filter_subset _ _
  have ps := Finset.card_le_card hsub
  have qp : 0<q := by linarith
  have np : 0<(Fintype.card V:ℝ) := by rw [hn];positivity
  have large : 2000000≤q^2 := by nlinarith only [sq_nonneg (q-1),hq]
  have gmul := mul_le_mul_of_nonneg_right large (sq_nonneg q)
  have slack : 2000*q^2+4≤(Fintype.card V:ℝ)/10 := by
    rw [hn];nlinarith only [gmul,large]
  have psR : (P.card:ℝ)≤A.card := by exact_mod_cast ps
  have drop : (A.card:ℝ)-P.card≤1800*q^2 := by
    have d := discarded_pruned G A t
    have dd : (t:ℝ)*((A.card-P.card:ℕ):ℝ)≤((∑x∈A,(absent G A x).card:ℕ):ℝ) := by exact_mod_cast d
    rw [Nat.cast_sub ps] at dd
    have hl := mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr psR)
    apply (mul_le_mul_iff_right₀ (show 0<(Fintype.card V:ℝ)/20 by positivity)).mp
    rw [hn] at hl ⊢
    nlinarith only [hl,dd,hmiss]
  have pbig : k+2≤P.card := by
    exact_mod_cast (show (k:ℝ)+2≤P.card by linarith only [drop,hk',slack,hA,large,np])
  have enough : k+2*t≤A.card := by
    exact_mod_cast (show (k:ℝ)+2*t≤A.card by linarith only [hk',ht',slack,hA,large,np])
  have clique : G.IsClique (P : Set V) := by
    intro x hx y hy hxy
    have px := (Finset.mem_filter.mp (show x∈pruned G A t from hx)).2
    have py := (Finset.mem_filter.mp (show y∈pruned G A t from hy)).2
    have nb := commonIn_card G A x y
    apply hforce x y ⟨x,hsub hx,by simp⟩ ⟨y,hsub hy,by simp⟩ hxy (commonIn G A x y) (by omega)
    exact fun z hz ↦ (Finset.mem_filter.mp hz).2
  have kpos : 0<k := by exact_mod_cast (show (0:ℝ)<k by nlinarith only [hk,large])
  exact ⟨drop,corridorSeal_clique_and_cap G A P k kpos pbig hsub clique hforce⟩

omit [DecidableEq V] in
/-- The selected cell's squared heavy-mass deficit pays for every ordered
missing slot of its actual induced graph (including the diagonal). -/
theorem square_defect_covers_missing_slots (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ℕ) (p : (heavyGraph G h).ConnectedComponent) :
    let C := clusterFiber G h p
    let W := pushWeight (clusterMap G h) (fun i ↦ if h≤G.degree i then (G.degree i:ℝ) else 0)
    ((∑x∈C,(absent G C x).card:ℕ):ℝ)≤(C.card:ℝ)^2-W p := by
  classical
  let C := clusterFiber G h p
  let g (i : V) := if h≤G.degree i then G.degree i else 0
  let W := pushWeight (clusterMap G h) (fun i ↦ if h≤G.degree i then (G.degree i:ℝ) else 0)
  have he : W p=((∑x∈C,g x:ℕ):ℝ) := by
    change (∑i,if clusterMap G h i=p then (if h≤G.degree i then (G.degree i:ℝ) else 0) else 0)=_
    unfold C clusterFiber
    rw [Finset.sum_filter,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h₁ : clusterMap G h i=p <;> by_cases h₂ : h≤G.degree i <;> simp [h₁,h₂,g]
  have z := missing_slots_cluster G h p
  have zr : ((∑x∈C,g x:ℕ):ℝ)+((∑x∈C,(absent G C x).card:ℕ):ℝ)≤(C.card:ℝ)^2 := by
    exact_mod_cast z
  change _≤(C.card:ℝ)^2-W p
  linarith only [zr,he]

/-- The thresholds are attained as integers, rather than a pair of
hypothetical almost-sqrt quantities. -/
theorem realized_pruned_seal (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ℕ) (α : (heavyGraph G h).ConnectedComponent) (q : ℝ)
    (hq : 10^10≤q) (hn : (Fintype.card V:ℝ)=q^4)
    (hA : 332*(Fintype.card V:ℝ)/1000≤(clusterFiber G h α).card)
    (hdefect : let A := clusterFiber G h α
      let W := pushWeight (clusterMap G h) (fun i ↦ if h≤G.degree i then (G.degree i:ℝ) else 0)
      (A.card:ℝ)^2-W α≤90*q^6)
    (force : ∀ x y : V,(∃ i∈clusterFiber G h α,G.dist i x≤2) →
      (∃ j∈clusterFiber G h α,G.dist j y≤2) → x≠y →
      ∀ C : Finset V,⌈2*q^2⌉₊≤C.card → (∀ z∈C,G.Adj x z ∧ G.Adj y z) → G.Adj x y) :
    let A := clusterFiber G h α
    let P := pruned G A ⌈(Fintype.card V:ℝ)/20⌉₊
    let S := corridorSeal G P
    (A.card:ℝ)-P.card≤1800*q^2 ∧ P⊆S ∧ G.IsClique (S : Set V) ∧
      (∀ a∈P,∀ x∈S,G.dist a x≤1) ∧ (∀ z∉S,(S.filter (G.Adj z)).card<⌈2*q^2⌉₊) := by
  exact large_sealed_core G _ _ _ q hq hn hA (Nat.le_ceil _) (Nat.ceil_lt_add_one (by positivity)).le
    (Nat.le_ceil _) (Nat.ceil_lt_add_one (by positivity)).le
    ((square_defect_covers_missing_slots G h α).trans hdefect) force

#print axioms realized_pruned_seal
#print axioms explicit_near_core_forcing
#print axioms actual_degree_mass_caps
#print axioms large_sealed_core
end
end KiwiLean.S0007

````

## KiwiLean/S0007/NetworkBounds.lean
SHA-256 61c101ea37a0e67d4d4b246234ae0fb210c639a6812032080b8ef9ef7387afdd

````lean
import KiwiLean.S0007.KemenyWalk
import Mathlib.Combinatorics.SimpleGraph.Metric

/-! Graph comparison facts used in the corridor replacement. Rayleigh
monotonicity is proved under a vertex embedding: the old connected core
need not span the new graph. The uniform distance bound is for actual
unit-conductance graphs, with no resistance inequality postulated. -/

open scoped BigOperators
open Finset KiwiLean.S0001
noncomputable section
namespace KiwiLean.S0007.Electrical

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

def energy (N : Network V) (f : V → ℝ) : ℝ :=
  (∑ i, ∑ j, N.c i j*(f i-f j)^2)/2

lemma energy_nonnegative (N : Network V) (f : V → ℝ) : 0 ≤ energy N f :=
  div_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (N.nonneg _ _) (sq_nonneg _)) (by norm_num)

lemma voltage_energy (N : Network V) (s t : V) :
    energy N (voltage N s t) = resistance N s t := by
  unfold energy
  rw [← Cut.fullL_energy N.c N.symm, voltage_pair, voltage_ground, sub_zero]
  rfl

private lemma laplacian_sub (N : Network V) (f g : V → ℝ) (i : V) :
    Cut.fullL N.c (fun j ↦ f j-g j) i = Cut.fullL N.c f i-Cut.fullL N.c g i := by
  unfold Cut.fullL
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Dual variational principle: every trial potential gives a certified
lower bound on effective resistance, attained at the unit potential. -/
theorem resistance_variational (N : Network V) (s t : V) (f : V → ℝ) :
    2*(f s-f t) - energy N f ≤ resistance N s t := by
  let v := voltage N s t
  have hn := energy_nonnegative N (fun j ↦ f j-v j)
  unfold energy at hn
  rw [← Cut.fullL_energy N.c N.symm] at hn
  simp_rw [laplacian_sub, sub_mul, mul_sub, Finset.sum_sub_distrib] at hn
  have hv : (∑ i, v i*Cut.fullL N.c v i) = resistance N s t := by
    exact (Cut.fullL_energy N.c N.symm v).trans (voltage_energy N s t)
  have hc : (∑ i, v i*Cut.fullL N.c f i) = f s-f t := voltage_pair N f s t
  have hc' : (∑ i, f i*Cut.fullL N.c v i) = f s-f t :=
    (Cut.fullL_symm_pair N.c N.symm f v).trans hc
  change _ ≤ _
  have hf : (∑ i, f i*Cut.fullL N.c f i) = energy N f := Cut.fullL_energy N.c N.symm f
  linarith only [hn,hv,hc,hc',hf]

omit [DecidableEq V] [DecidableEq W] in
private lemma nonneg_sum_embedding (e : W ↪ V) (f : V → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i, f (e i)) ≤ ∑ j, f j := by
  calc
    _ = ∑ j ∈ univ.map e, f j := by rw [Finset.sum_map]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ ↦ hf j)

/-- Rayleigh's law also for adding *new vertices* as well as arbitrary
nonnegative conductances. -/
theorem rayleigh_embedded (A : Network W) (B : Network V) (e : W ↪ V)
    (h : ∀ i j, A.c i j ≤ B.c (e i) (e j)) (s t : W) :
    resistance B (e s) (e t) ≤ resistance A s t := by
  let v := voltage B (e s) (e t)
  let F := fun i j ↦ B.c i j*(v i-v j)^2
  have hF (i j : V) : 0 ≤ F i j := mul_nonneg (B.nonneg _ _) (sq_nonneg _)
  have hE : energy A (fun i ↦ v (e i)) ≤ energy B v := by
    unfold energy
    apply div_le_div_of_nonneg_right _ (by norm_num)
    calc
      _ ≤ ∑ i, ∑ j, F (e i) (e j) := Finset.sum_le_sum fun i _ ↦
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (h i j) (sq_nonneg _)
      _ ≤ ∑ i, ∑ j, F (e i) j := Finset.sum_le_sum fun i _ ↦
          nonneg_sum_embedding e (F (e i)) (hF (e i))
      _ ≤ _ := nonneg_sum_embedding e (fun i ↦ ∑ j, F i j)
          (fun i ↦ Finset.sum_nonneg fun j _ ↦ hF i j)
  have hV := resistance_variational A s t (fun i ↦ v (e i))
  have hg : v (e t) = 0 := voltage_ground B (e s) (e t)
  rw [hg, sub_zero] at hV
  have he : energy B v = resistance B (e s) (e t) := voltage_energy B _ _
  change 2*resistance B (e s) (e t) - _ ≤ _ at hV
  linarith

/-- The current carried by a single bond when its endpoints are terminals
is at most one; the other outward currents are nonnegative. -/
lemma own_bond_drop (N : Network V) (x y : V) (hne : x ≠ y) :
    N.c x y*resistance N x y ≤ 1 := by
  let v := voltage N x y
  have hl := voltage_laplacian N x y x
  have h : (∑ j, N.c x j*(v x-v j)) = 1 := by
    simpa [Cut.fullL, v, Cut.cutDelta, hne] using hl
  have hp (j : V) : 0 ≤ N.c x j*(v x-v j) :=
    mul_nonneg (N.nonneg _ _) (sub_nonneg.mpr (voltage_le_resistance N x y j))
  have hm := Finset.single_le_sum (fun j _ ↦ hp j) (mem_univ y)
  rw [h] at hm
  have hg : v y = 0 := voltage_ground N x y
  rw [hg,sub_zero] at hm
  exact hm

lemma voltage_drop_along_walk (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (s t : V) {i j : V} (w : G.Walk i j) :
    voltage (ofGraph G hG) s t i - voltage (ofGraph G hG) s t j ≤ (w.length : ℝ) := by
  let N := ofGraph G hG
  induction w with
  | nil => simp
  | @cons a b c hab p ih =>
    have h := own_bond_drop N a b hab.ne
    have hc : N.c a b = 1 := by simp [N,ofGraph,hab]
    rw [hc,one_mul] at h
    have hv := (abs_le.mp (abs_transfer_le N a b s t)).2.trans h
    rw [reciprocity] at hv
    rw [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    change voltage N s t a-voltage N s t c ≤ _
    change voltage N s t b-voltage N s t c ≤ _ at ih
    linarith only [hv,ih]

theorem resistance_le_graph_distance (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (s t : V) :
    resistance (ofGraph G hG) s t ≤ (G.dist s t : ℝ) := by
  obtain ⟨p,hp⟩ := hG.exists_walk_length_eq_dist s t
  have hh := voltage_drop_along_walk G hG s t p
  simpa only [voltage_ground, sub_zero, hp, resistance] using hh

theorem resistance_lt_card (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (s t : V) :
    resistance (ofGraph G hG) s t < (Fintype.card V : ℝ) := by
  obtain ⟨p,hp⟩ := hG.preconnected.exists_isPath s t
  have hh := voltage_drop_along_walk G hG s t p
  rw [voltage_ground, sub_zero] at hh
  exact hh.trans_lt (by exact_mod_cast hp.length_lt)

#print axioms rayleigh_embedded
#print axioms resistance_lt_card
end KiwiLean.S0007.Electrical

````

## KiwiLean/S0007/ProjectObjective.lean
SHA-256 963393b97461052defc1885e8422c60fe9745c662ad4838b3829487ebe130f5a

````lean
import KiwiLean.S0007.CutBudget

/-! Sharp decomposition before bounding the tree cuts individually. It retains
the distinct tree-edge defects needed for the eventual shape/stability step. -/
namespace KiwiLean.S0007
noncomputable section
open Finset
variable {Q V : Type*} [Fintype Q] [DecidableEq Q] [Fintype V] [DecidableEq V]

theorem projected_weighted_bound (w l : V → ℝ) (hw : ∀ i,0≤w i) (hl : ∀ i,0≤l i)
    (f : V → Q) (D : Q → Q → ℝ) (R : V → V → ℝ) (ε n : ℝ)
    (hε : 0≤ε) (hn : 0≤n) (hd : ∀ i j,R i j-D (f i) (f j)≤ε)
    (hr : ∀ i j,R i j≤n) (hM : 0<weightMass (w+l)) :
    weightedK (w+l) R ≤ weightedNumerator (pushWeight f w) D/weightMass (w+l) +
      ε*weightMass (w+l)/2+n*weightMass l := by
  let W := weightMass w
  let L := weightMass l
  let M := weightMass (w+l)
  let A := weightedNumerator (pushWeight f w) D
  have Me : M=W+L := weightMass_add ..
  have wp : 0≤W := Finset.sum_nonneg fun i _ ↦ hw i
  have lp : 0≤L := Finset.sum_nonneg fun i _ ↦ hl i
  have old := weightSum_diff_bounded hw hd
  rw [← pushWeight_numerator f w D] at old
  change weightedNumerator w R - A ≤ ε*W^2/2 at old
  have h₁ := weightSum_bounded hw hl hr
  have h₂ := weightSum_bounded hl hw hr
  have h₃ := weightSum_bounded hl hl hr
  change weightSum w l R ≤ n*W*L at h₁
  change weightSum l w R ≤ n*L*W at h₂
  change weightSum l l R ≤ n*L*L at h₃
  have endErr := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ wp (by rw [Me]; linarith : W≤M) 2) hε
  have hnum : weightedNumerator (w+l) R≤A+ε*M^2/2+n*L*M := by
    unfold weightedNumerator at old ⊢
    simp only [weightSum_add_left,weightSum_add_right]
    rw [Me] at endErr ⊢
    nlinarith only [old,h₁,h₂,h₃,endErr,mul_nonneg hn (sq_nonneg L)]
  change weightedNumerator (w+l) R/M≤A/M+ε*M/2+n*L
  calc
    _ ≤ (A+ε*M^2/2+n*L*M)/M := div_le_div_of_nonneg_right hnum hM.le
    _ = _ := by have hm : M ≠ 0 := ne_of_gt hM; field_simp [hm]

/-- Keeping the sum over individual cross-masses is essential: a near
extremizer must have some almost maximally balanced tree edge. -/
theorem projected_cut_sum (T : SimpleGraph Q) [DecidableRel T.Adj] (hT : T.IsTree)
    (q : Q) (w l : V → ℝ) (hw : ∀ i,0≤w i) (hl : ∀ i,0≤l i) (f : V → Q)
    (R : V → V → ℝ) (ε n : ℝ) (hε : 0≤ε) (hn : 0≤n)
    (hd : ∀ i j,R i j-(T.dist (f i) (f j):ℝ)≤ε)
    (hr : ∀ i j,R i j≤n) (hM : 0<weightMass (w+l)) :
    weightedK (w+l) R ≤
      (∑ e∈T.edgeFinset,massOn (pushWeight f w) (rootSide T q e)*
        massOn (pushWeight f w) (rootSide T q e)ᶜ)/weightMass (w+l) +
      ε*weightMass (w+l)/2+n*weightMass l := by
  rw [← tree_weighted_distance T hT q]
  exact projected_weighted_bound w l hw hl f _ _ _ _ hε hn hd hr hM

#print axioms projected_cut_sum
end
end KiwiLean.S0007

````

## KiwiLean/S0007/QuotientMetric.lean
SHA-256 db808d60f0fea3256ad82fbe02d555a38230dadeed206b1456e2a447135e03f7

````lean
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! Project a connected graph onto any partition and span the projected
graph by a tree. A geodesic in the tree lifts with one additive allowance
per distinct fiber on the path (never per crossing or per original vertex). -/
open Finset
namespace KiwiLean.S0007
noncomputable section
variable {V Q : Type*}

theorem connected_project (G : SimpleGraph V) (hc : G.Connected) (f : V → Q)
    (hf : Function.Surjective f) : (G.map f).Connected := by
  let : Nonempty Q := hc.nonempty.map f
  refine ⟨?_⟩
  intro u w
  obtain ⟨x,rfl⟩ := hf u
  obtain ⟨y,rfl⟩ := hf w
  have hr := (G.reachable_iff_reflTransGen x y).mp (hc x y)
  induction hr with
  | refl => exact SimpleGraph.Reachable.rfl
  | @tail a b _ e ih =>
    by_cases h : f a=f b
    · exact h ▸ ih
    · exact ih.trans (SimpleGraph.map_adj_apply' e h).reachable

/-- Fiber diameter may be measured in the original graph; it is not
necessary to provide a tree spanning each fiber, or any particular
lifting edges. -/
theorem lift_quotient_walk (G : SimpleGraph V) (hc : G.Connected) (f : V → Q)
    (b : Q → ℕ) (hb : ∀ i j, f i=f j → G.dist i j≤b (f i))
    {u w : Q} (p : (G.map f).Walk u w) (i j : V) (hi : f i=u) (hj : f j=w) :
    G.dist i j ≤ p.length + (p.support.map b).sum := by
  induction p generalizing i with
  | nil => simpa [hi] using hb i j (hi.trans hj.symm)
  | @cons u v w e p ih =>
    obtain ⟨x,y,hxy,hx,hy⟩ := ((SimpleGraph.map_adj' f G u v).1 e).2
    have d₁ := hb i x (hi.trans hx.symm)
    have d₂ := ih y hy hj
    have t₁ := hc.dist_triangle (u:=i) (v:=x) (w:=j)
    have t₂ := hc.dist_triangle (u:=x) (v:=y) (w:=j)
    rw [SimpleGraph.dist_eq_one_iff_adj.2 hxy] at t₂
    simp only [SimpleGraph.Walk.length_cons,SimpleGraph.Walk.support_cons,List.map_cons,List.sum_cons]
    rw [hi] at d₁
    omega

/-- Existence of an actual quotient tree valid simultaneously for all
original vertex pairs, with additive error bounded by the total of
the original fiber diameters. -/
theorem quotient_spanning_tree [Fintype Q] (G : SimpleGraph V) (hc : G.Connected) (f : V → Q)
    (hf : Function.Surjective f) (b : Q → ℕ) (hb : ∀ i j, f i=f j → G.dist i j≤b (f i)) :
    ∃ T : SimpleGraph Q, T≤G.map f ∧ T.IsTree ∧
      ∀ i j, G.dist i j ≤ T.dist (f i) (f j) + ∑ q,b q := by
  classical
  obtain ⟨T,hta,ht⟩ := (connected_project G hc f hf).exists_isTree_le
  refine ⟨T,hta,ht,fun i j ↦ ?_⟩
  obtain ⟨p,hp,hp'⟩ := ht.connected.exists_path_of_dist (f i) (f j)
  have hl := lift_quotient_walk G hc f b hb (p.mapLe hta) i j rfl rfl
  rw [SimpleGraph.Walk.length_mapLe,SimpleGraph.Walk.support_mapLe_eq_support,hp'] at hl
  have hsum : (p.support.map b).sum ≤ ∑ q,b q := by
    rw [← List.sum_toFinset _ hp.support_nodup]
    apply Finset.sum_le_univ_sum_of_nonneg
    intro; exact Nat.zero_le _
  exact hl.trans (Nat.add_le_add_left hsum _)

#print axioms quotient_spanning_tree
end
end KiwiLean.S0007

````

## KiwiLean/S0007/ResistanceFormula.lean
SHA-256 5307a1903919af0c141538238478ec5bba7a66348382a711b744a8d935d8c9a9

````lean
import KiwiLean.S0007.Parameters
import KiwiLean.S0007.WeightedComparisons
import Mathlib.Algebra.BigOperators.Fin

/-!
Verification of the elementary finite sums in the exact barbell resistance
expression. Complete-clique and corridor resistance entries are modeled by
their explicit values (2/j and the series path distance).
-/
namespace KiwiLean.S0007
noncomputable section
open scoped BigOperators

/-- Clique of size m+1, with vertex 0 attached to the corridor. -/
def cliqueDegree (m : ℕ) (x : Fin (m+1)) : ℝ :=
  if x = 0 then (m:ℝ)+1 else m

def cliqueTerminalDist (m : ℕ) (x : Fin (m+1)) : ℝ :=
  if x = 0 then 0 else 2/((m:ℝ)+1)

def cliqueResistance (m : ℕ) (x y : Fin (m+1)) : ℝ :=
  if x = y then 0 else 2/((m:ℝ)+1)

theorem clique_mass (m : ℕ) :
    weightMass (cliqueDegree m) = mass ((m:ℝ)+1) := by
  unfold weightMass
  simp [cliqueDegree, Fin.sum_univ_succ, mass]
  ring

theorem clique_terminal_sum (m : ℕ) :
    (∑ i : Fin (m+1), cliqueDegree m i * cliqueTerminalDist m i) =
      fromTerminal ((m:ℝ)+1) := by
  simp [cliqueDegree, cliqueTerminalDist, Fin.sum_univ_succ, fromTerminal]
  ring

theorem clique_square_mass (m : ℕ) :
    (∑ i : Fin (m+1), cliqueDegree m i ^ 2) = ((m:ℝ)+1)^2+(m:ℝ)^3 := by
  simp [cliqueDegree, Fin.sum_univ_succ]
  ring

private theorem uniform_offdiag_numerator {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → ℝ) (c : ℝ) :
    weightedNumerator d (fun i j ↦ if i=j then 0 else c) =
      c/2*((weightMass d)^2 - ∑ i, d i^2) := by
  have he : (fun i j ↦ if i=j then (0:ℝ) else c) =
      (fun i j : V ↦ c - if i=j then c else 0) := by
    funext i j
    split <;> simp_all
  rw [he]
  have hdiag : weightSum d d (fun i j ↦ if i=j then c else 0) =
      c * ∑ i, d i^2 := by
    unfold weightSum
    simp only [Finset.mul_sum, mul_ite, mul_zero]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_eq_single i]
    · simp
      ring
    · intro b hb hbi
      simp [Ne.symm hbi]
    · simp
  have hsplit : weightSum d d (fun i j : V ↦ c - if i=j then c else 0) =
      weightSum d d (fun _ _ ↦ c) - weightSum d d (fun i j ↦ if i=j then c else 0) := by
    unfold weightSum
    simp only [mul_sub, Finset.sum_sub_distrib]
  unfold weightedNumerator
  rw [hsplit, weightSum_const, hdiag]
  ring

theorem clique_numerator (m : ℕ) :
    weightedNumerator (cliqueDegree m) (cliqueResistance m) =
      inside ((m:ℝ)+1) := by
  unfold cliqueResistance
  rw [uniform_offdiag_numerator, clique_mass, clique_square_mass]
  unfold inside
  ring

theorem sum_fin_cast (n : ℕ) :
    (∑ i : Fin n, (i.val:ℝ)) = (n:ℝ)*((n:ℝ)-1)/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.cast_zero, Fin.val_succ, Nat.cast_add, Nat.cast_one,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, zero_add]
    rw [ih]
    ring

/-- Twice the unweighted sum of all unordered distances along the corridor. -/
def pathDistanceSum (n : ℕ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, |(i.val:ℝ)-(j.val:ℝ)|

theorem path_distance_sum (n : ℕ) :
    pathDistanceSum n = (n:ℝ)*((n:ℝ)+1)*((n:ℝ)-1)/3 := by
  induction n with
  | zero => simp [pathDistanceSum]
  | succ n ih =>
    unfold pathDistanceSum at ⊢
    rw [Fin.sum_univ_succ]
    have first :
        (∑ j : Fin (n+1), |((0 : Fin (n+1)).val:ℝ)-(j.val:ℝ)|) =
          ((n:ℝ)+1)*n/2 := by
      have pos (j : Fin (n+1)) : |(j.val:ℝ)|=(j.val:ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
      simp only [Fin.val_zero, Nat.cast_zero, zero_sub, abs_neg, pos]
      rw [sum_fin_cast]
      push_cast
      ring
    rw [first]
    have rest :
        (∑ i : Fin n, ∑ j : Fin (n+1), |(i.succ.val:ℝ)-(j.val:ℝ)|) =
          (∑ i : Fin n, ((i.val:ℝ)+1)) + pathDistanceSum n := by
      have inner (i : Fin n) :
          (∑ j : Fin (n+1), |(i.succ.val:ℝ)-(j.val:ℝ)|) =
            (i.val:ℝ)+1 + ∑ j : Fin n, |(i.val:ℝ)-(j.val:ℝ)| := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_succ, Fin.val_zero, Nat.cast_add, Nat.cast_one, Nat.cast_zero,
          sub_zero, abs_of_nonneg (by positivity : 0 ≤ (i.val:ℝ)+1)]
        congr 1
        apply Finset.sum_congr rfl
        intro j hj
        congr 1
        ring
      simp_rw [inner, Finset.sum_add_distrib]
      rfl
    rw [rest, ih]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
    rw [sum_fin_cast]
    ring

/-- All internal corridor vertices have degree two. -/
theorem path_numerator (I : ℕ) :
    weightedNumerator (fun _ : Fin I ↦ 2) (fun i j ↦ |(i.val:ℝ)-(j.val:ℝ)|) =
      (2/3:ℝ)*I*(I+1)*((I:ℝ)-1) := by
  unfold weightedNumerator weightSum
  have h :
      (∑ i : Fin I, ∑ j : Fin I, (2:ℝ)*2*|(i.val:ℝ)-(j.val:ℝ)|) =
        4 * pathDistanceSum I := by
    unfold pathDistanceSum
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [h, path_distance_sum]
  ring

#print axioms clique_numerator
#print axioms path_numerator
end
end KiwiLean.S0007

````

## KiwiLean/S0007/SealedCorridorPath.lean
SHA-256 9b04cb148d5261aea3722024cfd78982e9ba005a10a7423a63fb5e6a0d6f6bbd

````lean
import KiwiLean.S0007.MaximizerTwoCorePath

/-! Passing from the selected coarse fibers to their sealed cliques only
costs two steps of path length and the two pruned seed losses. All
vertices and both paths are in the same original graph. -/
namespace KiwiLean.S0007
noncomputable section
open Finset Electrical
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The sealed endpoints and the *new* shortest path are exactly the
objects that enter the residual-edge and spanning switches. -/
structure SealedCorridorData (G : SimpleGraph V) [DecidableRel G.Adj]
    (q : ℝ) (A B : Finset V) {a b : V} (p : G.Walk a b) : Prop where
  left_mem : a∈A
  right_mem : b∈B
  left_clique : G.IsClique (A : Set V)
  right_clique : G.IsClique (B : Set V)
  endpoints_disjoint : Disjoint A B
  shortest : p.length=G.dist a b
  minimal : ∀ i∈A,∀ j∈B,p.length≤G.dist i j
  length_three : 3≤p.length
  left_large : 332*(Fintype.card V:ℝ)/1000≤A.card
  right_large : 332*(Fintype.card V:ℝ)/1000≤B.card
  left_upper : (A.card:ℝ)≤337*(Fintype.card V:ℝ)/1000
  right_upper : (B.card:ℝ)≤337*(Fintype.card V:ℝ)/1000
  omitted_le : ((((A∪corridorInterior p)∪B)ᶜ.card):ℝ)≤4260*q^2
  left_outsiders : ∀ z∉A,(A.filter (G.Adj z)).card<⌈2*q^2⌉₊
  right_outsiders : ∀ z∉B,(B.filter (G.Adj z)).card<⌈2*q^2⌉₊
  partition : ((A∪corridorInterior p)∪B)ᶜ.card+A.card+B.card+(p.length-1)=Fintype.card V

/-- Only use the two pruning-and-sealing conclusions and the old physical
path. No extremal assumption and no guessed new corridor appear here. -/
theorem splice_sealed_corridor [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) {q : ℝ} {h : ℕ} (hq : 10^10≤q) (hn : (Fintype.card V:ℝ)=q^4)
    {L : Finset (heavyGraph G h).ConnectedComponent} {α β : (heavyGraph G h).ConnectedComponent}
    {u v : V} {p : G.Walk u v} (old : PhysicalCorePath G hc q h L α β p)
    (P Q A B : Finset V) (lp : P⊆clusterFiber G h α) (rp : Q⊆clusterFiber G h β)
    (lprune : ((clusterFiber G h α).card:ℝ)-P.card≤1800*q^2)
    (rprune : ((clusterFiber G h β).card:ℝ)-Q.card≤1800*q^2)
    (lsub : P⊆A) (rsub : Q⊆B) (lc : G.IsClique (A : Set V)) (rc : G.IsClique (B : Set V))
    (lnear : ∀ i∈P,∀ j∈A,G.dist i j≤1) (rnear : ∀ i∈Q,∀ j∈B,G.dist i j≤1)
    (lout : ∀ z∉A,(A.filter (G.Adj z)).card<⌈2*q^2⌉₊)
    (rout : ∀ z∉B,(B.filter (G.Adj z)).card<⌈2*q^2⌉₊) :
    ∃ (a b : V) (w : G.Walk a b),p.length≤w.length+2 ∧ SealedCorridorData G q A B w := by
  classical
  let n : ℝ := Fintype.card V
  let C := clusterFiber G h α
  let D := clusterFiber G h β
  let E := ((C∪D)∪corridorInterior p)ᶜ
  have qp : 0<q := by linarith only [hq]
  have big : 2000000≤q^2 := by nlinarith only [sq_nonneg (q-1),hq]
  have rel : n=q^4 := hn
  have small : 1800*q^2≤9*n/10000 := by
    have H := mul_le_mul_of_nonneg_right big (sq_nonneg q)
    rw [rel];nlinarith only [H]
  have nlarge : 10000≤n := by rw [rel];nlinarith only [sq_nonneg (q^2-1),big]
  have oldA : 3329*n/10000≤(C.card:ℝ) := by change _≤((clusterFiber G h α).card:ℝ); rw [old.left_card];exact old.pair.left_size_lower
  have oldB : 3329*n/10000≤(D.card:ℝ) := by change _≤((clusterFiber G h β).card:ℝ); rw [old.right_card];exact old.pair.right_size_lower
  change (C.card:ℝ)-P.card≤1800*q^2 at lprune
  change (D.card:ℝ)-Q.card≤1800*q^2 at rprune
  have Pl : 332*n/1000≤P.card := by linarith only [oldA,lprune,small]
  have Ql : 332*n/1000≤Q.card := by linarith only [oldB,rprune,small]
  have pA : (P.card:ℝ)≤A.card := by exact_mod_cast card_le_card lsub
  have pB : (Q.card:ℝ)≤B.card := by exact_mod_cast card_le_card rsub
  obtain ⟨i,hi⟩ := card_pos.mp (show 0<P.card by exact_mod_cast (show (0:ℝ)<P.card by linarith only [Pl,nlarge]))
  obtain ⟨j,hj⟩ := card_pos.mp (show 0<Q.card by exact_mod_cast (show (0:ℝ)<Q.card by linarith only [Ql,nlarge]))
  have non : (A ×ˢ B).Nonempty := ⟨(i,j),Finset.mem_product.mpr ⟨lsub hi,rsub hj⟩⟩
  obtain ⟨z,hz,hmin⟩ := Finset.exists_min_image (A ×ˢ B) (fun z : V×V ↦ G.dist z.1 z.2) non
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hz
  obtain ⟨w,_,hw⟩ := hc.exists_path_of_dist z.1 z.2
  have mn (x) (hx : x∈A) (y) (hy : y∈B) : w.length≤G.dist x y := by
    rw [hw]; exact hmin (x,y) (Finset.mem_product.mpr ⟨hx,hy⟩)
  have l := lnear i hi z.1 ha
  have r := rnear j hj z.2 hb
  have tr₁ := hc.dist_triangle (u:=i) (v:=z.1) (w:=j)
  have tr₂ := hc.dist_triangle (u:=z.1) (v:=z.2) (w:=j)
  have pd := old.minimal i (lp hi) j (rp hj)
  rw [SimpleGraph.dist_comm (G:=G) (u:=z.2) (v:=j)] at tr₂
  have ld : p.length≤w.length+2 := by omega
  have od : 332*n/1000≤p.length := old.length_lower
  have olen : 5≤p.length := by exact_mod_cast (show (5:ℝ)≤p.length by linarith only [od,nlarge])
  have wlen : 3≤w.length := by omega
  obtain ⟨dis,_,_,nwcount⟩ := actual_corridor_partition A B w ha hb mn (by omega)
  let F := ((A∪corridorInterior w)∪B)ᶜ
  have eqF : ((A∪B)∪corridorInterior w)ᶜ=F := by dsimp only [F]; rw [union_right_comm]
  rw [eqF] at nwcount
  have oldcount : E.card+C.card+D.card+(p.length-1)=Fintype.card V := old.count
  have orr : (E.card:ℝ)+C.card+D.card+((p.length:ℝ)-1)=n := by
    have h' := congrArg (fun z : ℕ ↦ (z:ℝ)) oldcount
    simpa only [Nat.cast_add,Nat.cast_sub (show 1≤p.length by omega),Nat.cast_one] using h'
  have nrr : (F.card:ℝ)+A.card+B.card+((w.length:ℝ)-1)=n := by
    have h' := congrArg (fun z : ℕ ↦ (z:ℝ)) nwcount
    simpa only [Nat.cast_add,Nat.cast_sub (show 1≤w.length by omega),Nat.cast_one] using h'
  have ldR : (p.length:ℝ)≤w.length+2 := by exact_mod_cast ld
  have oldO : (E.card:ℝ)≤655*q^2 := old.omitted_le
  have newO : (F.card:ℝ)≤4260*q^2 := by linarith only [oldO,orr,nrr,lprune,rprune,pA,pB,ldR,big]
  have lowA := Pl.trans pA
  have lowB := Ql.trans pB
  have zp : (0:ℝ)≤F.card := Nat.cast_nonneg _
  have capA : (A.card:ℝ)≤337*n/1000 := by linarith only [nrr,zp,od,ldR,lowB,nlarge]
  have capB : (B.card:ℝ)≤337*n/1000 := by linarith only [nrr,zp,od,ldR,lowA,nlarge]
  refine ⟨z.1,z.2,w,ld,?_⟩
  exact {
    left_mem := ha
    right_mem := hb
    left_clique := lc
    right_clique := rc
    endpoints_disjoint := dis
    shortest := hw
    minimal := mn
    length_three := wlen
    left_large := lowA
    right_large := lowB
    left_upper := capA
    right_upper := capB
    omitted_le := newO
    left_outsiders := lout
    right_outsiders := rout
    partition := nwcount }

#print axioms splice_sealed_corridor
end
end KiwiLean.S0007

````

## KiwiLean/S0007/ShapeComparisons.lean
SHA-256 34e9436660c0862cb1a037075d3d792db9470e1ab7ff59b95d98abfb955e44f2

````lean
import KiwiLean.S0007.WeightedComparisons

/-!
Sharp normalization comparisons for corridor replacement and extra
attachments (S0007 shape manuscript, equations (6) and (7)).
The graph-specific resistance bounds remain explicit hypotheses.
-/
open scoped BigOperators
namespace KiwiLean.S0007
noncomputable section
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

def onSet (d : V → ℝ) (A : Finset V) (i : V) : ℝ :=
  if i ∈ A then d i else 0

def massOn (d : V → ℝ) (A : Finset V) : ℝ :=
  weightMass (onSet d A)

/-- A uniform decrease of resistance by κ across two disjoint sets costs at
least κ times the product of their degree masses in the unnormalized objective.
-/
theorem cross_loss {d : V → ℝ} {R₀ R : V → V → ℝ}
    (A B : Finset V) (κ : ℝ) (hAB : Disjoint A B)
    (hd : ∀ i, 0 ≤ d i)
    (hRay : ∀ i j, d i*d j*R i j ≤ d i*d j*R₀ i j)
    (hcross : ∀ i∈A, ∀ j∈B, R i j+κ ≤ R₀ i j)
    (hcross' : ∀ j∈B, ∀ i∈A, R j i+κ ≤ R₀ j i) :
    weightedNumerator d R ≤ weightedNumerator d R₀ - κ*massOn d A*massOn d B := by
  have point (i j : V) :
      onSet d A i * onSet d B j * κ + onSet d B i * onSet d A j * κ ≤
        d i*d j*R₀ i j-d i*d j*R i j := by
    have hij := hRay i j
    by_cases hi : i ∈ A
    · have hni : i ∉ B := fun h ↦ (Finset.disjoint_left.mp hAB) hi h
      by_cases hj : j ∈ B
      · have hk := mul_le_mul_of_nonneg_left (hcross i hi j hj) (mul_nonneg (hd i) (hd j))
        simp [onSet, hi, hni, hj]
        linarith only [hk]
      · simp [onSet, hi, hni, hj]
        linarith only [hij]
    · by_cases hi' : i ∈ B
      · by_cases hj : j ∈ A
        · have hk := mul_le_mul_of_nonneg_left (hcross' i hi' j hj) (mul_nonneg (hd i) (hd j))
          simp [onSet, hi, hi', hj]
          linarith only [hk]
        · simp [onSet, hi, hi', hj]
          linarith only [hij]
      · simp [onSet, hi, hi']
        linarith only [hij]
  have hsum : weightSum (onSet d A) (onSet d B) (fun _ _ ↦ κ) +
        weightSum (onSet d B) (onSet d A) (fun _ _ ↦ κ) ≤
        weightSum d d R₀-weightSum d d R := by
    unfold weightSum
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i hi
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun j _ ↦ point i j
  simp only [weightSum_const] at hsum
  unfold weightedNumerator massOn
  linarith only [hsum]

/-- Sharp form of manuscript equation (6), preserving an old-pair loss L.
-/
theorem added_mass_with_loss {d δ : V → ℝ} {R₀ R : V → V → ℝ} {n L : ℝ}
    (hM : 0 < weightMass d) (hδ : ∀ i, 0 ≤ δ i)
    (hd : ∀ i, 0 ≤ d i) (hK : 0 ≤ weightedK d R₀)
    (hR : ∀ i j, R i j ≤ n) (hn : 0 ≤ n)
    (hLoss : weightedNumerator d R ≤ weightedNumerator d R₀ - L) :
    weightedK (d+δ) R ≤ weightedK d R₀ + n*weightMass δ -
      L/(weightMass d+weightMass δ) := by
  let M := weightMass d
  let Ξ := weightMass δ
  let K := weightedK d R₀
  have hΞ : 0 ≤ Ξ := Finset.sum_nonneg fun i hi ↦ hδ i
  have hM' : 0 < M+Ξ := by dsimp [M]; linarith
  have cross := weightSum_bounded hd hδ hR
  have cross' := weightSum_bounded hδ hd hR
  have new := weightSum_bounded hδ hδ hR
  have hMK : weightedNumerator d R₀ = M*K := by
    dsimp [M,K,weightedK]
    field_simp [ne_of_gt hM]
  have hnum : weightedNumerator (d+δ) R ≤ M*K+n*(M*Ξ+Ξ^2/2)-L := by
    rw [hMK] at hLoss
    unfold weightedNumerator at hLoss ⊢
    simp only [weightSum_add_left, weightSum_add_right]
    change weightSum d d R / 2 ≤ M*K-L at hLoss
    linarith only [hLoss,cross,cross',new,
      show n * weightMass d * weightMass δ = n*M*Ξ by rfl,
      show n * weightMass δ * weightMass d = n*Ξ*M by rfl,
      show n * weightMass δ * weightMass δ = n*Ξ*Ξ by rfl]
  change weightedNumerator (d+δ) R / weightMass (d+δ) ≤ K+n*Ξ-L/(M+Ξ)
  rw [weightMass_add]
  change weightedNumerator (d+δ) R / (M+Ξ) ≤ _
  apply (div_le_iff₀ hM').2
  field_simp [ne_of_gt hM']
  have hK' : 0 ≤ K := hK
  have p := mul_nonneg hK' hΞ
  have q := mul_nonneg hn (sq_nonneg Ξ)
  nlinarith only [hnum,p,q]

theorem weightSum_nonneg {d e : V → ℝ} {R : V → V → ℝ}
    (hd : ∀ i, 0 ≤ d i) (he : ∀ i, 0 ≤ e i) (hR : ∀ i j, 0 ≤ R i j) :
    0 ≤ weightSum d e R := by
  unfold weightSum
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (mul_nonneg (hd i) (he j)) (hR i j)

/-- Inserting new degree mass, while increasing the old-pair numerator by L,
improves the normalized objective by at least (L−KΞ)/(M+Ξ).
For r subdivision vertices one takes Ξ=2r, L=r W₁W₂. -/
theorem subdivision_comparison {d δ : V → ℝ} {R₀ R : V → V → ℝ} {L : ℝ}
    (hM : 0 < weightMass d) (hδ : ∀ i, 0 ≤ δ i)
    (hd : ∀ i, 0 ≤ d i) (hR : ∀ i j, 0 ≤ R i j)
    (hGain : weightedNumerator d R₀ + L ≤ weightedNumerator d R) :
    (L-weightedK d R₀*weightMass δ)/(weightMass d+weightMass δ) ≤
      weightedK (d+δ) R - weightedK d R₀ := by
  let M := weightMass d
  let Ξ := weightMass δ
  let K := weightedK d R₀
  have hΞ : 0 ≤ Ξ := Finset.sum_nonneg fun i hi ↦ hδ i
  have hM' : 0 < M+Ξ := by dsimp [M]; linarith
  have cross := weightSum_nonneg hd hδ hR
  have cross' := weightSum_nonneg hδ hd hR
  have new := weightSum_nonneg hδ hδ hR
  have hMK : weightedNumerator d R₀ = M*K := by
    dsimp [M,K,weightedK]
    field_simp [ne_of_gt hM]
  have hnum : M*K+L ≤ weightedNumerator (d+δ) R := by
    rw [hMK] at hGain
    unfold weightedNumerator at hGain ⊢
    simp only [weightSum_add_left, weightSum_add_right]
    linarith only [hGain,cross,cross',new]
  change (L-K*Ξ)/(M+Ξ) ≤ weightedNumerator (d+δ) R / weightMass (d+δ) - K
  rw [weightMass_add]
  change _ ≤ weightedNumerator (d+δ) R / (M+Ξ) - K
  apply le_of_mul_le_mul_right _ hM'
  field_simp [ne_of_gt hM']
  nlinarith only [hnum]

#print axioms cross_loss
#print axioms added_mass_with_loss
#print axioms subdivision_comparison

end
end KiwiLean.S0007

````

## KiwiLean/S0007/ShortEdges.lean
SHA-256 18705749fac374ada5159c64a293009370d4b33c3d5deaf8562d2b1f996f2dc7

````lean
import KiwiLean.S0007.KemenyWalk
import Mathlib.Combinatorics.SimpleGraph.Operations

/-! The two-edge parallel bound and an exact short-edge forcing criterion
for ordinary connected simple graphs. This is the electrical heart of §2:
a missing edge with enough common neighbours and endpoint gain strictly
increases the genuine random-target constant, not just a matrix proxy. -/

open scoped BigOperators
open Finset KiwiLean.S0001
noncomputable section
namespace KiwiLean.S0007.Electrical

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma cross_energy (F : V → V → ℝ) (hf : ∀ i j, 0 ≤ F i j)
    (hs : ∀ i j, F i j = F j i) (B : Finset V) :
    2 * (∑ i ∈ Bᶜ, ∑ j ∈ B, F i j) ≤ ∑ i, ∑ j, F i j := by
  have ha : (∑ i ∈ B, ∑ j ∈ Bᶜ, F i j) ≤ ∑ i ∈ B, ∑ j, F i j :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun j _ _ ↦ hf _ _)
  have hb : (∑ i ∈ Bᶜ, ∑ j ∈ B, F i j) ≤ ∑ i ∈ Bᶜ, ∑ j, F i j :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun j _ _ ↦ hf _ _)
  have he : (∑ i ∈ B, ∑ j ∈ Bᶜ, F i j) = ∑ i ∈ Bᶜ, ∑ j ∈ B, F i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hs j i
  have split := Finset.sum_add_sum_compl B (fun i ↦ ∑ j, F i j)
  linarith

/-- Each common intermediary connected to both terminals by bonds of
conductance at least 1 supplies a parallel path of resistance at most 2. -/
theorem common_neighbor_resistance (N : Network V) (x y : V) (hxy : x ≠ y)
    (B : Finset V) (hx : x ∉ B) (hy : y ∉ B)
    (hxc : ∀ j ∈ B, 1 ≤ N.c x j) (hyc : ∀ j ∈ B, 1 ≤ N.c y j) :
    (B.card : ℝ) * resistance N x y ≤ 2 := by
  let v := voltage N x y
  let F := fun i j ↦ N.c i j*(v i-v j)^2
  have hf (i j : V) : 0 ≤ F i j := mul_nonneg (N.nonneg _ _) (sq_nonneg _)
  have hsym (i j : V) : F i j = F j i := by
    dsimp [F]; rw [N.symm i j]; ring
  have htot : (∑ i, ∑ j, F i j) = 2*resistance N x y := by
    have e := Cut.fullL_energy N.c N.symm v
    have p := voltage_pair N v x y
    change (∑ i, v i * Cut.fullL N.c v i) = (∑ i, ∑ j, F i j)/2 at e
    change (∑ i, v i * Cut.fullL N.c v i) = resistance N x y - voltage N x y y at p
    rw [voltage_ground, sub_zero] at p
    linarith
  have hb : ({x,y} : Finset V) ⊆ Bᶜ := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl|rfl <;> simpa
  have hbase :
      (∑ j ∈ B, (F x j+F y j)) ≤ ∑ i ∈ Bᶜ, ∑ j ∈ B, F i j := by
    calc
      _ = ∑ i ∈ ({x,y}:Finset V), ∑ j ∈ B, F i j := by
        simp [hxy, Finset.sum_add_distrib]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hb
        (fun i _ _ ↦ Finset.sum_nonneg fun j _ ↦ hf i j)
  have pair (j : V) (hj : j ∈ B) :
      (resistance N x y)^2 ≤ 2*(F x j + F y j) := by
    have h1 := mul_le_mul_of_nonneg_right (hxc j hj) (sq_nonneg (v x-v j))
    have h2 := mul_le_mul_of_nonneg_right (hyc j hj) (sq_nonneg (v y-v j))
    have hvx : v x = resistance N x y := rfl
    have hvy : v y = 0 := voltage_ground N x y
    dsimp only [F]
    rw [hvx] at h1
    rw [hvy] at h2
    rw [hvx,hvy]
    nlinarith only [h1,h2,sq_nonneg (resistance N x y-2*v j)]
  have he := cross_energy F hf hsym B
  rw [htot] at he
  have hs := Finset.sum_le_sum pair
  simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hs
  have hr := resistance_nonneg N x y
  by_contra! hbad
  have hp : 0 < resistance N x y := by
    by_contra! h
    have hz := le_antisymm h hr
    rw [hz] at hbad
    linarith
  nlinarith only [he, hbase, hs,
    mul_pos (sub_pos.mpr hbad) hp]

private lemma network_ext {A B : Network V} (h : A.c = B.c) : A = B := by
  cases A; cases B; congr

theorem graph_addUnit (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (x y : V) (hxy : x ≠ y) (hn : ¬ G.Adj x y) :
    ofGraph (G ⊔ SimpleGraph.edge x y) (hG.mono le_sup_left) =
      addUnit (ofGraph G hG) x y := by
  apply network_ext
  funext i j
  change (if (G ⊔ SimpleGraph.edge x y).Adj i j then (1:ℝ) else 0) =
    (if G.Adj i j then 1 else 0) + Cut.cutDelta x i * Cut.cutDelta y j +
      Cut.cutDelta y i * Cut.cutDelta x j
  have hnx : ¬ G.Adj y x := fun h ↦ hn h.symm
  by_cases ix : i = x <;> by_cases iy : i = y <;>
    by_cases jx : j = x <;> by_cases jy : j = y <;>
    simp_all [SimpleGraph.sup_adj, SimpleGraph.edge_adj, Cut.cutDelta]

/-- A quantitative sufficient condition (with no asymptotic notation)
for excluding a missing edge at a maximizer. `B` may be any common
neighbour set and is not required to be the entire common neighbourhood. -/
theorem profitable_common_neighbors [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (x y : V) (hxy : x ≠ y) (hn : ¬ G.Adj x y)
    (B : Finset V) (hb : B.Nonempty)
    (hx : ∀ j ∈ B, G.Adj x j) (hy : ∀ j ∈ B, G.Adj y j)
    (i : V)
    (hgain : let N := ofGraph G hG
      let S := fromPoint (degreeMass N) (resistance N)
      2 * (volume N + 2)^2 < (B.card:ℝ)^2 *
        (S x + S y + resistance N x y - 2*randomTarget N i)) :
    randomTarget (ofGraph G hG) i <
    randomTarget (ofGraph (G ⊔ SimpleGraph.edge x y) (hG.mono le_sup_left)) i := by
  let N := ofGraph G hG
  let M := volume N+2
  let S := fromPoint (degreeMass N) (resistance N)
  let A := S x+S y+resistance N x y-2*randomTarget N i
  let k := (B.card:ℝ)
  let r := resistance N x y
  have hr := resistance_nonneg N x y
  have hk : 0 < k := by dsimp only [k]; exact_mod_cast Finset.card_pos.mpr hb
  have hM : 0 < M := by dsimp only [M]; linarith [volume_pos N]
  have hR : k*r ≤ 2 := common_neighbor_resistance N x y hxy B
    (fun h ↦ G.irrefl (hx x h)) (fun h ↦ G.irrefl (hy y h))
    (fun j hj ↦ by simp [N,ofGraph, hx j hj])
    (fun j hj ↦ by simp [N,ofGraph, hy j hj])
  have hsquare : k^2*r^2 ≤ 4 := by
    have hp : 0 ≤ k*r := mul_nonneg hk.le hr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hR) (by linarith only [hp] : 0 ≤ 2+k*r)]
  change 2*M^2 < k^2*A at hgain
  have hnet : M^2*r^2 < 2*A := by
    apply lt_of_mul_lt_mul_left (a := k^2)
    have hmul := mul_le_mul_of_nonneg_right hsquare (sq_nonneg M)
    · nlinarith only [hmul,hgain]
    · exact sq_nonneg k
  have hpositive : 0 < A/M - M/2*r^2 := by
    apply pos_of_mul_pos_right (a := M) _ hM.le
    field_simp [hM.ne']
    linarith only [hnet]
  have he := true_add_edge_comparison N x y (volume_pos N)
  rw [← kemeny_eq_weighted_resistance (x := i), ← kemeny_eq_weighted_resistance (x := i)] at he
  change A/M-M/2*r^2 ≤ _ at he
  rw [graph_addUnit G hG x y hxy hn]
  exact sub_pos.mp (hpositive.trans_le he)

#print axioms common_neighbor_resistance
#print axioms profitable_common_neighbors
end KiwiLean.S0007.Electrical

````

## KiwiLean/S0007/SpanningSwitch.lean
SHA-256 7655865c4a55a5edc79b7bb9e36d10bbf15329f9f89375b6cf53c3ae8fd9fbbf

````lean
import KiwiLean.S0007.ExtraAttachment
import KiwiLean.S0007.ShapeComparisons

/-! The spanning-core exclusion in S0007 §4. The number of added degree
units and the two old side masses give an explicit, finite certificate
that an actual supergraph with a second attachment cannot maximize
Kemeny's constant. No resistance estimates are hypotheses. -/
open scoped BigOperators
open Finset
noncomputable section
namespace KiwiLean.S0007.Electrical

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

def leftVertices (V W : Type*) [Fintype V] [Fintype W] : Finset (V ⊕ W) :=
  Finset.univ.filter (fun x ↦ x.isLeft = true)

/-- If the extremal core already spans, the second attachment costs
one third of every old degree-weighted cross-pair. The gain from all
other new edges is bounded solely by their total degree increase.
The theorem applies at every starting vertex. -/
theorem spanning_second_attachment_not_max (A : Network V) (B : Network W)
    (p : V) (q : W) (b : V) (hbp : b ≠ p) (hunit : 1 ≤ A.c b p)
    (G : SimpleGraph (V ⊕ W)) [DecidableRel G.Adj] (hG : G.Connected)
    (hc : ∀ u v, (addUnit (unitJoin A B p q) (.inl b) (.inr q)).c u v ≤ (ofGraph G hG).c u v)
    (hbudget :
       let J := unitJoin A B p q
       let C := ofGraph G hG
       let L := leftVertices V W
       Fintype.card (V ⊕ W) * (volume C-volume J) <
         ((1/3:ℝ)*massOn (degreeMass J) L*massOn (degreeMass J) Lᶜ)/volume C)
    (s : V ⊕ W) :
    randomTarget (ofGraph G hG) s < randomTarget (unitJoin A B p q) s := by
  let : Nontrivial (V ⊕ W) :=
    ⟨⟨Sum.inl p,Sum.inr q,by simp⟩⟩
  let J := unitJoin A B p q
  let C := ofGraph G hG
  let L := leftVertices V W
  let n := (Fintype.card (V ⊕ W) : ℝ)
  let d := degreeMass J
  let D := degreeMass C
  let δ := fun i ↦ D i-d i
  have hedge (u v : V ⊕ W) : J.c u v ≤ C.c u v := by
    apply le_trans _ (hc u v)
    change J.c u v ≤ J.c u v + _*_ + _*_
    have h₁ := mul_nonneg (KiwiLean.S0001.Cut.cutDelta_nonneg (Sum.inl b : V⊕W) u)
                  (KiwiLean.S0001.Cut.cutDelta_nonneg (Sum.inr q : V⊕W) v)
    have h₂ := mul_nonneg (KiwiLean.S0001.Cut.cutDelta_nonneg (Sum.inr q : V⊕W) u)
                  (KiwiLean.S0001.Cut.cutDelta_nonneg (Sum.inl b : V⊕W) v)
    linarith
  have hδ (u : V ⊕ W) : 0 ≤ δ u := sub_nonneg.mpr (Finset.sum_le_sum fun v _ ↦ hedge u v)
  have heqd : d+δ=D := by ext u; change d u+(D u-d u)=D u; ring
  have hmass : volume J+weightMass δ = volume C := by
    change weightMass d+weightMass δ=weightMass D
    rw [← weightMass_add,heqd]
  have hcross : ∀ i∈L, ∀ j∈Lᶜ, resistance C i j + 1/3 ≤ resistance J i j := by
    rintro (i|i) hi (j|j) hj
    · simp [L,leftVertices] at hj
    · exact one_third_extra_attachment A B p q b hbp hunit C (Function.Embedding.refl _) hc i j
    · simp [L,leftVertices] at hi
    · simp [L,leftVertices] at hi
  have hcross' : ∀ j∈Lᶜ, ∀ i∈L, resistance C j i + 1/3 ≤ resistance J j i := by
    intro j hj i hi
    rw [resistance_symm C j i,resistance_symm J j i]
    exact hcross i hi j hj
  have hray (i j : V⊕W) : resistance C i j ≤ resistance J i j :=
    rayleigh_embedded J C (Function.Embedding.refl _) hedge i j
  have hold := cross_loss (d:=d) (R₀:=resistance J) (R:=resistance C) L Lᶜ (1/3)
    (disjoint_compl_right) (degreeMass_nonneg J)
    (fun i j ↦ mul_le_mul_of_nonneg_left (hray i j)
      (mul_nonneg (degreeMass_nonneg J i) (degreeMass_nonneg J j))) hcross hcross'
  have hK : 0 ≤ weightedK d (resistance J) :=
    div_nonneg (div_nonneg (weightSum_nonneg (degreeMass_nonneg J) (degreeMass_nonneg J)
      (resistance_nonneg J)) (by norm_num)) (volume_pos J).le
  have hbound := added_mass_with_loss (d:=d) (δ:=δ) (R₀:=resistance J) (R:=resistance C)
    (n:=n) (volume_pos J) hδ (degreeMass_nonneg J) hK
    (fun i j ↦ (resistance_lt_card G hG i j).le) (by dsimp only [n]; positivity) hold
  rw [heqd] at hbound
  have hnmass : weightMass d+weightMass δ = volume C := hmass
  rw [hnmass] at hbound
  have hΔ : volume C-volume J=weightMass δ := by linarith only [hmass]
  change n*(volume C-volume J) < (1/3*massOn d L*massOn d Lᶜ)/volume C at hbudget
  rw [hΔ] at hbudget
  rw [kemeny_eq_weighted_resistance, kemeny_eq_weighted_resistance]
  change weightedK D (resistance C) < weightedK d (resistance J)
  linarith only [hbudget,hbound]

#print axioms spanning_second_attachment_not_max
end KiwiLean.S0007.Electrical

````

## KiwiLean/S0007/TreeCuts.lean
SHA-256 4a68793544013a1e08c610a7bc567e519d1ca93acdf7ee3151ef85d2cdfad318

````lean
import KiwiLean.S0007.ComponentResistances
import KiwiLean.S0007.ShapeComparisons

/-! The tree-cut identity behind the sharp global bound in the S0007
asymptotic-maximum companion. Heavy cluster masses can be arbitrary real
weights: counting tree distances is the same as summing products of cut
masses over the tree's edges. -/
open scoped BigOperators
open Finset
namespace KiwiLean.S0007
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- At most two components result from deleting an edge of a connected graph.
Every vertex reaches at least one of the endpoints, even if the designated
edge was a bridge. -/
private lemma reaches_either_end (G : SimpleGraph V) (hc : G.Connected) (a b z : V) :
    let H := G.deleteEdges {s(a,b)}
    H.Reachable a z ∨ H.Reachable b z := by
  let H := G.deleteEdges {s(a,b)}
  have h := (G.reachable_iff_reflTransGen a z).1 (hc a z)
  induction h with
  | refl => exact Or.inl SimpleGraph.Reachable.rfl
  | @tail x y _ e ih =>
    by_cases hxy : s(x,y)=s(a,b)
    · rcases Sym2.eq_iff.mp hxy with ⟨_,rfl⟩|⟨_,rfl⟩
      · exact Or.inr SimpleGraph.Reachable.rfl
      · exact Or.inl SimpleGraph.Reachable.rfl
    · have h' : H.Adj x y := SimpleGraph.deleteEdges_adj.mpr ⟨e,by simpa using hxy⟩
      exact ih.imp (fun hx ↦ hx.trans h'.reachable) (fun hx ↦ hx.trans h'.reachable)

def rootSide (G : SimpleGraph V) (r : V) (e : Sym2 V) : Finset V := by
  classical
  exact univ.filter ((G.deleteEdges {e}).Reachable r)

omit [DecidableEq V] in
private lemma side_mem (G : SimpleGraph V) (r x : V) (e : Sym2 V) :
    x∈rootSide G r e ↔ (G.deleteEdges {e}).Reachable r x := by classical simp [rootSide]

private lemma separated_iff_sides (G : SimpleGraph V) (hc : G.Connected) (r i j : V) (e : Sym2 V) :
    ¬ (G.deleteEdges {e}).Reachable i j ↔
      (i∈rootSide G r e ∧ j∉rootSide G r e) ∨ (i∉rootSide G r e ∧ j∈rootSide G r e) := by
  obtain ⟨a,b⟩ := e
  let H := G.deleteEdges {s(a,b)}
  simp only [side_mem]
  change ¬H.Reachable i j ↔ (H.Reachable r i ∧ ¬H.Reachable r j) ∨
    (¬H.Reachable r i ∧ H.Reachable r j)
  have both (hi : ¬H.Reachable r i) (hj : ¬H.Reachable r j) : H.Reachable i j := by
    rcases reaches_either_end G hc a b r with h|h
    · have ai : ¬ H.Reachable a i := fun ha ↦ hi (h.symm.trans ha)
      have aj : ¬ H.Reachable a j := fun ha ↦ hj (h.symm.trans ha)
      exact ((reaches_either_end G hc a b i).resolve_left ai).symm.trans
        ((reaches_either_end G hc a b j).resolve_left aj)
    · have bi : ¬ H.Reachable b i := fun hb ↦ hi (h.symm.trans hb)
      have bj : ¬ H.Reachable b j := fun hb ↦ hj (h.symm.trans hb)
      exact ((reaches_either_end G hc a b i).resolve_right bi).symm.trans
        ((reaches_either_end G hc a b j).resolve_right bj)
  constructor
  · intro hn
    by_cases hi : H.Reachable r i <;> by_cases hj : H.Reachable r j
    · exact (hn (hi.symm.trans hj)).elim
    · exact Or.inl ⟨hi,hj⟩
    · exact Or.inr ⟨hi,hj⟩
    · exact (hn (both hi hj)).elim
  · rintro (⟨hi,hj⟩|⟨hi,hj⟩) hij
    · exact hj (hi.trans hij)
    · exact hi (hj.trans hij.symm)

def crossIndicator (L : Finset V) (i j : V) : ℝ :=
  if (i∈L ∧ j∉L) ∨ (i∉L ∧ j∈L) then 1 else 0

/-- A tree distance counts exactly the edge cuts separating its endpoints. -/
theorem tree_distance_cuts (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) (r i j : V) :
    (G.dist i j : ℝ) = ∑ e ∈ G.edgeFinset, crossIndicator (rootSide G r e) i j := by
  classical
  obtain ⟨p,hp,hlen⟩ := hT.connected.exists_path_of_dist i j
  have hpiff (e : Sym2 V) : e∈p.edges ↔ ¬ (G.deleteEdges {e}).Reachable i j := by
    refine ⟨?_,fun h ↦ p.mem_edges_of_not_reachable_deleteEdges h⟩
    intro he hr
    obtain ⟨a,b⟩ := e
    obtain ⟨q,hq⟩ := G.reachable_deleteEdges_iff_exists_walk.mp hr
    have hu := (hT.isAcyclic.subsingleton_path i j).elim q.toPath ⟨p,hp⟩
    apply hq
    apply q.edges_toPath_subset_edges
    rwa [hu]
  have hmask (e : Sym2 V) : crossIndicator (rootSide G r e) i j =
      (if e∈p.edges then (1:ℝ) else 0) := by
    unfold crossIndicator
    simp only [hpiff,separated_iff_sides G hT.connected r i j]
  have hset : G.edgeFinset.filter (fun e ↦ e∈p.edges)=p.edges.toFinset := by
    ext e
    simp only [Finset.mem_filter,List.mem_toFinset,SimpleGraph.mem_edgeFinset]
    exact ⟨And.right,fun he ↦ ⟨p.edges_subset_edgeSet he,he⟩⟩
  simp_rw [hmask]
  simp [hset,List.toFinset_card_of_nodup hp.isTrail.edges_nodup,hlen]

lemma cross_weight_sum (d : V → ℝ) (L : Finset V) :
    weightSum d d (crossIndicator L)=2*massOn d L*massOn d Lᶜ := by
  have point (i j : V) : d i*d j*crossIndicator L i j =
      onSet d L i*onSet d Lᶜ j + onSet d Lᶜ i*onSet d L j := by
    by_cases hi : i∈L <;> by_cases hj : j∈L <;>
      simp [crossIndicator,onSet,hi,hj]
  unfold weightSum
  simp_rw [point, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [← Finset.sum_mul]
  unfold massOn weightMass
  ring

/-- Weighted Wiener sum, with each unordered pair counted once,
for a general finite weighted tree metric. -/
theorem tree_weighted_distance (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    (r : V) (d : V → ℝ) :
    weightedNumerator d (fun i j ↦ (G.dist i j : ℝ)) =
      ∑ e ∈ G.edgeFinset, massOn d (rootSide G r e)*massOn d (rootSide G r e)ᶜ := by
  let F := fun e ↦ crossIndicator (rootSide G r e)
  have he (i j : V) : (G.dist i j : ℝ)=∑ e ∈ G.edgeFinset, F e i j :=
    tree_distance_cuts G hT r i j
  have hswap : weightSum d d (fun i j ↦ (G.dist i j : ℝ)) =
      ∑ e ∈ G.edgeFinset, weightSum d d (F e) := by
    simp only [weightSum,he,Finset.mul_sum]
    calc
      _ = ∑ i, ∑ e ∈ G.edgeFinset, ∑ j, d i*d j*F e i j :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = _ := Finset.sum_comm
  unfold weightedNumerator
  rw [hswap,Finset.sum_div]
  exact Finset.sum_congr rfl fun e _ ↦ by rw [show weightSum d d (F e)=_ from
    cross_weight_sum d (rootSide G r e)]; ring

#print axioms tree_weighted_distance
end
end KiwiLean.S0007

````

## KiwiLean/S0007/TwoCoreGeodesic.lean
SHA-256 528611c291b3d50fa68947b86738ddce6f9224764138506eabd912c8cddc404b

````lean
import KiwiLean.S0007.ProjectObjective
import KiwiLean.S0007.ClusterStats
import KiwiLean.S0007.LayerBridges
import KiwiLean.S0007.CorridorActualPartition

/-! Between best-cut stability and local edge forcing: recover a genuine
shortest path between the two heavy cells, rather than a quotient-tree
path. The weight projection below only demands the two-cell distance
estimate on supported pairs; every discarded endpoint is charged at the
trivial ambient-diameter rate. -/
namespace KiwiLean.S0007
noncomputable section
open Finset Electrical
open scoped BigOperators Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem weighted_two_support (w l : V→ℝ) (A : Finset V) (R : V→V→ℝ)
    (D ε n : ℝ) (hw : ∀ i,0≤w i) (hl : ∀ i,0≤l i)
    (hε : 0≤ε) (hn : 0≤n) (hr : ∀ i j,R i j≤n)
    (hd : ∀ i j,w i≠0 → w j≠0 → R i j≤D*crossIndicator A i j+ε)
    (hM : 0<weightMass (w+l)) :
    weightedK (w+l) R ≤
      D*(massOn w A*massOn w Aᶜ/weightMass (w+l))+
        ε*weightMass (w+l)/2+n*weightMass l := by
  classical
  let K (i j : V) := if w i=0 ∨ w j=0 then n else D*crossIndicator A i j
  have Kbd (i j : V) : R i j-K i j≤ε := by
    by_cases h : w i=0 ∨ w j=0
    · simp only [K,ite_eq_left h]; linarith only [hr i j,hε]
    · simp only [K,ite_eq_right h]
      linarith only [hd i j (fun h' ↦ h (Or.inl h')) (fun h' ↦ h (Or.inr h'))]
  have z (i j : V) : w i*w j*K i j = D*(w i*w j*crossIndicator A i j) := by
    by_cases hi : w i=0
    · simp [hi]
    by_cases hj : w j=0
    · simp [hj]
    simp [K,hi,hj]; ring
  have Ksum : weightedNumerator (pushWeight id w) K=D*massOn w A*massOn w Aᶜ := by
    rw [pushWeight_numerator]
    change (∑i,∑j,w i*w j*K i j)/2=_
    simp_rw [z,←Finset.mul_sum]
    change D*weightSum w w (crossIndicator A)/2=_
    rw [cross_weight_sum];ring
  have base := projected_weighted_bound w l hw hl id K R ε n hε hn Kbd hr hM
  rw [Ksum] at base
  calc _ ≤ _ := base
       _ = _ := by ring

/-- All conclusions use the same path and complementary omission set. No path,
geodesic witness, resistance bound, or coverage certificate is an input. -/
theorem two_actual_core_geodesic (G : SimpleGraph V) [DecidableRel G.Adj] [Nontrivial V]
    (hc : G.Connected) (A B : Finset V) (hA : A.Nonempty) (hB : B.Nonempty)
    (hAB : Disjoint A B) (a₀ b₀ : ℝ) (ha₀ : 0≤a₀) (hb₀ : 0≤b₀)
    (diamA : ∀ u∈A,∀ v∈A,(G.dist u v:ℝ)≤a₀)
    (diamB : ∀ u∈B,∀ v∈B,(G.dist u v:ℝ)≤b₀)
    (w l : V→ℝ) (hw : ∀ i,0≤w i) (hl : ∀ i,0≤l i)
    (he : w+l=degreeMass (ofGraph G hc)) (hsupp : ∀ i,w i≠0 → i∈A ∨ i∈B) (x : V) :
    ∃ a∈A,∃ b∈B,∃ p : G.Walk a b,
      let D := p.length
      let E := ((A∪B)∪corridorInterior p)ᶜ
      let M := volume (ofGraph G hc)
      D=G.dist a b ∧ (∀ i∈A,∀ j∈B,D≤G.dist i j) ∧
      E.card+A.card+B.card+(D-1)=Fintype.card V ∧
      randomTarget (ofGraph G hc) x ≤
        (D:ℝ)*(massOn w A*massOn w B/M)+(a₀+b₀)*M/2+(Fintype.card V:ℝ)*weightMass l ∧
      ∀ i∈A,∀ j∈B,((D-2-2*E.card:ℕ):ℝ)≤resistance (ofGraph G hc) i j := by
  classical
  have hn : (A ×ˢ B).Nonempty := hA.product hB
  obtain ⟨z,hz,hmin⟩ := Finset.exists_min_image (A ×ˢ B) (fun z : V×V ↦ G.dist z.1 z.2) hn
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hz
  obtain ⟨p,_,hp⟩ := hc.exists_path_of_dist z.1 z.2
  have shortest (i) (hi : i∈A) (j) (hj : j∈B) : p.length≤G.dist i j := by
    rw [hp]; exact hmin (i,j) (Finset.mem_product.mpr ⟨hi,hj⟩)
  have pd : 0<p.length := by
    rw [hp]; apply Nat.pos_of_ne_zero
    intro heq
    have same := hc.dist_eq_zero_iff.mp heq
    exact (Finset.disjoint_left.mp hAB ha) (same.symm ▸ hb)
  let N := ofGraph G hc
  let M := volume N
  let E := ((A∪B)∪corridorInterior p)ᶜ
  have cross (u) (hu : u∈A) (v) (hv : v∈B) :
      (G.dist u v:ℝ)≤(p.length:ℝ)+a₀+b₀ := by
    have tr₁ : (G.dist u v:ℝ)≤G.dist u z.1+(G.dist z.1 v:ℝ) :=
      by exact_mod_cast hc.dist_triangle (u:=u) (v:=z.1) (w:=v)
    have tr₂ : (G.dist z.1 v:ℝ)≤G.dist z.1 z.2+(G.dist z.2 v:ℝ) :=
      by exact_mod_cast hc.dist_triangle (u:=z.1) (v:=z.2) (w:=v)
    rw [hp]; linarith only [tr₁,tr₂,diamA _ hu _ ha,diamB _ hb _ hv]
  have bound (u v) (hu : w u≠0) (hv : w v≠0) :
      resistance N u v≤(p.length:ℝ)*crossIndicator A u v+(a₀+b₀) := by
    apply (resistance_le_graph_distance G hc u v).trans
    rcases hsupp u hu with hua|hub <;> rcases hsupp v hv with hva|hvb
    · simp [crossIndicator,hua,hva]; linarith only [diamA _ hua _ hva,hb₀]
    · have hnot : v∉A := fun ha' ↦ Finset.disjoint_left.mp hAB ha' hvb
      simp [crossIndicator,hua,hnot]; linarith only [cross u hua v hvb]
    · have hnot : u∉A := fun ha' ↦ Finset.disjoint_left.mp hAB ha' hub
      rw [SimpleGraph.dist_comm (G:=G) (u:=u) (v:=v)]; simp [crossIndicator,hnot,hva]; linarith only [cross v hva u hub]
    · have un : u∉A := fun hu' ↦ Finset.disjoint_left.mp hAB hu' hub
      have vn : v∉A := fun hv' ↦ Finset.disjoint_left.mp hAB hv' hvb
      simp [crossIndicator,un,vn]; linarith only [diamB _ hub _ hvb,ha₀]
  have side : massOn w Aᶜ=massOn w B := by
    apply congrArg weightMass
    funext v
    by_cases h : w v=0
    · simp [onSet,h]
    rcases hsupp v h with hv|hv
    · have hn := Finset.disjoint_left.mp hAB hv
      simp [onSet,hv,hn]
    · have hn : v∉A := fun h' ↦ Finset.disjoint_left.mp hAB h' hv
      simp [onSet,hv,hn]
  have hbnd := weighted_two_support w l A (resistance N) p.length (a₀+b₀) (Fintype.card V)
    hw hl (add_nonneg ha₀ hb₀) (Nat.cast_nonneg _) (fun i j ↦ (resistance_lt_card G hc i j).le)
    bound (by rw [he]; exact volume_pos N)
  have count := (actual_corridor_partition A B p ha hb shortest pd).2.2.2
  refine ⟨z.1,ha,z.2,hb,p,hp,shortest,count,?_,?_⟩
  · rw [he,side] at hbnd
    rw [kemeny_eq_weighted_resistance]; exact hbnd
  · intro i hi j hj
    apply resistance_of_shortest_cluster_corridor G hc A B E z.1 z.2 i j p ha hb hi hj shortest
    intro v
    by_cases h₁ : v∈A
    · exact Or.inl h₁
    by_cases h₂ : v∈B
    · exact Or.inr (Or.inl h₂)
    by_cases h₃ : v∈E
    · exact Or.inr (Or.inr (Or.inl h₃))
    have hI : v∈corridorInterior p := by simpa [E,h₁,h₂] using h₃
    obtain ⟨k,_,hk,hv⟩ := (mem_corridorInterior p v).mp hI
    exact Or.inr (Or.inr (Or.inr ⟨k,hk.le,hv⟩))

/-- Concrete specialization using the SAME degree clusters and weights as
actual_tree_cut_witness. Only degree mass outside the two selected cells
is lost: light mass is ≤nh and the other heavy cells give exactly
sum(W)-Wα-Wβ. Diameters are automatic, not input certificates. -/
theorem two_heavy_cells_geodesic (G : SimpleGraph V) [DecidableRel G.Adj] [Nontrivial V]
    (hc : G.Connected) (h : ℕ) (hh : 0<h)
    (α β : (heavyGraph G h).ConnectedComponent) (hne : α≠β) (x : V) :
    let A := clusterFiber G h α
    let B := clusterFiber G h β
    let f := clusterMap G h
    let w₀ := fun i ↦ if h≤G.degree i then (G.degree i:ℝ) else 0
    let W := pushWeight f w₀
    let M := volume (ofGraph G hc)
    let n : ℝ := Fintype.card V
    let H : ℝ := h
    ∃ a∈A,∃ b∈B,∃ p : G.Walk a b,
      let D := p.length
      let E := ((A∪B)∪corridorInterior p)ᶜ
      D=G.dist a b ∧ (∀ i∈A,∀ j∈B,D≤G.dist i j) ∧
      E.card+A.card+B.card+(D-1)=Fintype.card V ∧
      randomTarget (ofGraph G hc) x ≤
        (D:ℝ)*(W α*W β/M)+
        (6*(activeSize G h α:ℝ)/H+6*(activeSize G h β:ℝ)/H)*M/2+
        n*(n*H+(weightMass W-W α-W β)) ∧
      ∀ i∈A,∀ j∈B,((D-2-2*E.card:ℕ):ℝ)≤resistance (ofGraph G hc) i j := by
  classical
  let Q := (heavyGraph G h).ConnectedComponent
  let A := clusterFiber G h α
  let B := clusterFiber G h β
  let f : V→Q := clusterMap G h
  let d := degreeMass (ofGraph G hc)
  let d₀ (i : V) := if h≤G.degree i then (G.degree i:ℝ) else 0
  let d₁ (i : V) := if h≤G.degree i then (0:ℝ) else G.degree i
  let W := pushWeight f d₀
  let w (i : V) := if f i=α ∨ f i=β then d₀ i else 0
  let l (i : V) := d i-w i
  let n : ℝ := Fintype.card V
  have npos : 0≤n := Nat.cast_nonneg _
  have Hpos : 0<(h:ℝ) := by exact_mod_cast hh
  have fd (i : V) : d i=(G.degree i:ℝ) := by
    change (∑j,if G.Adj i j then (1:ℝ) else 0)=_
    rw [← G.card_neighborFinset_eq_degree,G.neighborFinset_eq_filter]; simp
  have decom (i : V) : d i=d₀ i+d₁ i := by
    rw [fd]; by_cases z : h≤G.degree i <;> simp [d₀,d₁,z]
  have dp (i : V) : 0≤d i := degreeMass_nonneg _ _
  have wp (i : V) : 0≤w i := by dsimp [w,d₀]; split_ifs <;> positivity
  have lp (i : V) : 0≤l i := by
    dsimp [l,w,d₀]; rw [fd];split_ifs <;> simp
  have main : w+l=d := by funext i; change w i+(d i-w i)=d i; ring
  have mkA (i : V) : i∈A ↔ f i=α := mem_clusterFiber G h
  have mkB (i : V) : i∈B ↔ f i=β := mem_clusterFiber G h
  have active (i : V) (hhw : w i≠0) : i∈A ∨ i∈B := by
    by_contra! h'
    have h₁ : f i≠α := fun he ↦ h'.1 ((mkA i).mpr he)
    have h₂ : f i≠β := fun he ↦ h'.2 ((mkB i).mpr he)
    exact hhw (by simp [w,h₁,h₂])
  have nonempty (q : Q) : (clusterFiber G h q).Nonempty := by
    obtain ⟨v,hv⟩ := q.exists_rep
    exact ⟨v,(mem_clusterFiber G h).2 hv⟩
  have dis : Disjoint A B := Finset.disjoint_left.mpr fun i hi hi' ↦
    hne (((mkA i).mp hi).symm.trans ((mkB i).mp hi'))
  have ma : massOn w A=W α := by
    unfold massOn weightMass onSet W pushWeight
    apply Finset.sum_congr rfl
    intro i _
    by_cases h' : f i=α <;> simp [mkA,w,h']
  have mb : massOn w B=W β := by
    unfold massOn weightMass onSet W pushWeight
    apply Finset.sum_congr rfl
    intro i _
    by_cases h' : f i=β <;> simp [mkB,w,h']
  have split : onSet w A+onSet w B=w := by
    funext i
    by_cases ha : f i=α
    · simp [onSet,mkA,mkB,ha,hne]
    by_cases hb : f i=β
    · simp [onSet,mkA,mkB,hb,Ne.symm hne]
    simp [onSet,mkA,mkB,ha,hb,w]
  have wsum : weightMass w=W α+W β := by
    calc _ = weightMass (onSet w A)+weightMass (onSet w B) := by rw [←weightMass_add,split]
         _ = _ := congrArg₂ (·+·) ma mb
  have cap (i : V) : d₁ i≤h := by
    by_cases e : h≤G.degree i
    · simp [d₁,e]
    · have lo : G.degree i≤h := by omega
      dsimp [d₁];rw [ite_eq_right e];exact_mod_cast lo
  have light : weightMass d₁≤n*h := by
    simpa [weightMass,n,nsmul_eq_mul] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ ↦ cap i)
  have oldsum : weightMass d=weightMass d₀+weightMass d₁ := by
    rw [←weightMass_add]; exact congrArg weightMass (funext decom)
  have ls : weightMass l≤n*h+(weightMass W-W α-W β) := by
    have old := weightMass_add w l
    rw [main,wsum,oldsum] at old
    have wt : weightMass W=weightMass d₀ := pushWeight_total f d₀
    linarith only [old,wt,light]
  have diam (q : Q) (i) (hi : i∈clusterFiber G h q) (j) (hj : j∈clusterFiber G h q) :
      (G.dist i j:ℝ)≤6*(activeSize G h q:ℝ)/h := by
    have hi' := (mem_clusterFiber G h).mp hi
    have hj' := (mem_clusterFiber G h).mp hj
    have ds := fiber_diameter_allowance G h hh i j (hi'.trans hj'.symm)
    rw [hi'] at ds
    apply (le_div_iff₀ Hpos).mpr
    exact_mod_cast (Nat.le_div_iff_mul_le hh).mp ds
  obtain ⟨a,ha,b,hb,p,hp,hmin,hcount,hu,hr⟩ := two_actual_core_geodesic G hc A B
    (nonempty α) (nonempty β) dis _ _ (by positivity) (by positivity) (diam α) (diam β)
    w l wp lp main active x
  refine ⟨a,ha,b,hb,p,hp,hmin,hcount,?_,hr⟩
  rw [ma,mb] at hu
  exact hu.trans (add_le_add_right (mul_le_mul_of_nonneg_left ls npos) _)

/-- Scalar specialization of the preceding *actual* partition and distance
estimate. No separate supplied lower bound on D, or upper bound on omitted
vertices, is used. cap is the winning cut cross mass and m is the discarded
heavy mass, bounded by the square of the discarded active size X. -/
theorem long_corridor_few_omissions {q n H s k t K M cap A B X D O m : ℝ}
    (hq : 10^10≤q) (hn : n=q^4) (hH : q^2≤H) (hH' : H≤q^2+1)
    (_hs : 0≤s) (hsn : s≤n) (hk : 0≤k) (ht : t+1=n-s+k)
    (hsnear : |s-2*n/3|≤13*q^3)
    (hB : n^2/20≤s^2/8) (hma : 0≤M) (hmM : M≤n^2)
    (_hA : 0≤A) (_hB' : 0≤B) (hX : 0≤X) (hX' : X≤530*q^2)
    (hsize : A+B+X=s) (hrm : m≤X^2) (hcap : cap≤s^2/8)
    (hD : 1≤D) (hc : O+A+B+(D-1)=n)
    (htB : t*(s^2/8)≤n^3/54+q^10/8)
    (hlower : n^3/54-n^2/3≤K)
    (hupper : K≤D*cap+(6*A/H+6*B/H)*M/2+n*(n*H+m)) :
    t-D≤123*q^2 ∧ O≤655*q^2 ∧ (332/1000:ℝ)*n≤D := by
  have qpos : 0<q := by linarith
  have npos : 0<n := by rw [hn]; positivity
  have hp : 0<H := (sq_pos_of_pos qpos).trans_le hH
  have one : 1≤q^2 := by nlinarith only [sq_nonneg (q-1),hq]
  have huge : 280901≤q^2 := by nlinarith only [sq_nonneg (q-1),hq]
  have ab : A+B≤n := by linarith only [hsize,hX,hsn]
  have am : (A+B)*M≤n*n^2 := mul_le_mul ab hmM hma npos.le
  have scale : q^12≤q^10*H := by
    have := mul_le_mul_of_nonneg_left hH (show 0≤q^10 by positivity)
    nlinarith only [this]
  have diam : (6*A/H+6*B/H)*M/2≤3*q^10 := by
    rw [show (6*A/H+6*B/H)*M/2=3*((A+B)*M)/H by ring]
    apply (div_le_iff₀ hp).mpr
    rw [hn] at am
    nlinarith only [am,scale]
  have lgt : n*(n*H)≤q^10+q^8 := by
    have := mul_le_mul_of_nonneg_left hH' (sq_nonneg n)
    rw [hn] at this ⊢
    nlinarith only [this]
  have rem : n*m≤280900*q^8 := by
    have sq := pow_le_pow_left₀ hX hX' 2
    have aux := mul_le_mul_of_nonneg_left (hrm.trans sq) npos.le
    rw [hn] at aux ⊢
    nlinarith only [aux]
  have small : 280901*q^8≤q^10 := by
    have := mul_le_mul_of_nonneg_right huge (show 0≤q^8 by positivity)
    nlinarith only [this]
  have small' : q^8≤q^10 := by
    have := mul_le_mul_of_nonneg_right one (show 0≤q^8 by positivity)
    nlinarith only [this]
  have err : (6*A/H+6*B/H)*M/2+n*(n*H+m)≤5*q^10 := by
    nlinarith only [diam,lgt,rem,small]
  have kbd : K≤D*(s^2/8)+5*q^10 := by
    have := mul_le_mul_of_nonneg_left hcap (show 0≤D by linarith)
    linarith only [this,hupper,err]
  have lower_d : (t-D)*(s^2/8) ≤ q^10/8+q^10/3+5*q^10 := by
    have cz : n^2≤q^10 := by rw [hn]; nlinarith only [small']
    nlinarith only [htB,hlower,kbd,cz]
  have posB : 0<s^2/8 := lt_of_lt_of_le (by positivity) hB
  have gap : t-D≤123*q^2 := by
    by_contra! hgap
    have lhs := mul_lt_mul_of_pos_right hgap posB
    have rhs := mul_le_mul_of_nonneg_left hB (show 0≤123*q^2 by positivity)
    rw [hn] at rhs
    nlinarith only [lower_d,lhs,rhs,show 0<q^10 by positivity]
  have omitted : O≤655*q^2 := by linarith only [gap,ht,hc,hsize,hX',hk,one]
  have q23 : q^2≤q^3 := by
    have := mul_le_mul_of_nonneg_right (show 1≤q by linarith) (sq_nonneg q)
    nlinarith only [this]
  have nsmall : 137*q^3≤n/1000 := by
    have := mul_le_mul_of_nonneg_right (show 137000≤q by linarith) (show 0≤q^3 by positivity)
    rw [hn]; nlinarith only [this]
  refine ⟨gap,omitted,?_⟩
  have hs' := (abs_le.mp hsnear).2
  linarith only [hs',gap,ht,hk,one,q23,nsmall,npos]

#print axioms two_actual_core_geodesic
#print axioms two_heavy_cells_geodesic
#print axioms long_corridor_few_omissions
end
end KiwiLean.S0007

````
