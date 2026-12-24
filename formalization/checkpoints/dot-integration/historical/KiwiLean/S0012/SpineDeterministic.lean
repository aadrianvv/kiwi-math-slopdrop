import KiwiLean.S0012.AffinityTV
import KiwiLean.S0012.Generation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-! Batched deterministic small-tail and affinity bounds; single shared import closure for strict replay. -/

/-! The small-martingale-weight estimate used in strict dimension drop.
A distributional smoothing inequality gives an exponential bound at each
exponentially shrinking scale; no regularity of the distribution is assumed. -/
namespace KiwiLean.S0012
open Filter
open scoped Topology
noncomputable section

/-- Iteration of the small-tail contraction at the geometric scale. -/
theorem small_tail_iterate (F : ℝ→ℝ) (mono : Monotone F) (m p x₀ : ℝ)
    (hm : 1<m) (hp : 0≤p) (hp1 : p<1) (hx : 0<x₀)
    (hF : ∀ x, 0≤F x) (hsmall : F x₀≤1/2)
    (rec : ∀ x>0, F x≤p*F (m*x)+(1-p)*F (m*x)^2) :
    ∀ n : ℕ, F (x₀/(m^n)) ≤ ((1+p)/2)^n := by
  have mpos : 0<m := zero_lt_one.trans hm
  have qpos : 0≤(1+p)/2 := by linarith
  intro n
  induction n with
  | zero => simp; linarith
  | succ n ih =>
    have he : m*(x₀/m^(n+1))=x₀/m^n := by field_simp [pow_succ, mpos.ne']; ring
    have hb : F (x₀/m^n)≤1/2 := (mono (div_le_self hx.le (one_le_pow₀ hm.le))).trans hsmall
    have hsq : F (x₀/m^n)^2 ≤ (1/2)*F (x₀/m^n) := by nlinarith [mul_nonneg (hF (x₀/m^n)) (sub_nonneg.mpr hb)]
    calc
      _ ≤ p*F (m*(x₀/m^(n+1)))+(1-p)*F (m*(x₀/m^(n+1)))^2 := rec _ (div_pos hx (pow_pos mpos _))
      _ ≤ p*F (x₀/m^n)+(1-p)*((1/2)*F (x₀/m^n)) := by rw [he]; gcongr; linarith
      _ = ((1+p)/2)*F (x₀/m^n) := by ring
      _ ≤ ((1+p)/2)*((1+p)/2)^n := mul_le_mul_of_nonneg_left ih qpos
      _ = ((1+p)/2)^(n+1) := by rw [pow_succ,mul_comm]

/-- From a distributional recurrence and right continuity at zero, derive
an exponential decay at every exponentially shrinking sequence. -/
theorem small_tail_exp (F : ℝ→ℝ) (mono : Monotone F) (m p a x₀ : ℝ)
    (hm : 1<m) (hp : 0≤p) (hp1 : p<1) (ha : 0<a)
    (hF : ∀ x, 0≤F x) (hx : 0<x₀) (hsmall : F x₀≤1/2)
    (rec : ∀ x>0, F x≤p*F (m*x)+(1-p)*F (m*x)^2) :
    ∃ c>0, ∀ᶠ n : ℕ in atTop, F (Real.exp (-a*(n:ℝ))) ≤ Real.exp (-c*(n:ℝ)) := by
  let q := (1+p)/2
  have qpos : 0<q := by dsimp [q]; linarith
  have qlt : q<1 := by dsimp [q]; linarith
  have mpos : 0<m := zero_lt_one.trans hm
  have lm : 0<Real.log m := Real.log_pos hm
  have lq : Real.log q<0 := Real.log_neg qpos qlt
  let c := -Real.log q*a/(4*Real.log m)
  have cp : 0<c := div_pos (mul_pos (neg_pos.mpr lq) ha) (mul_pos (by norm_num) lm)
  refine ⟨c,cp,?_⟩
  have an : Tendsto (fun n : ℕ => a*(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop ha
  have B : ∀ᶠ n : ℕ in atTop, max (4*Real.log m) (-2*Real.log x₀) ≤ a*(n:ℝ) :=
    an.eventually (eventually_ge_atTop _)
  filter_upwards [B] with n hn
  let t := a*(n:ℝ)/(2*Real.log m)
  let k := ⌊t⌋₊
  have ht : 0≤t := by dsimp [t]; positivity
  have k_le : (k:ℝ)≤t := Nat.floor_le ht
  have k_gt : t < (k:ℝ)+1 := Nat.lt_floor_add_one t
  have klower : a*(n:ℝ)/(4*Real.log m) ≤ (k:ℝ) := by
    have ht2 : 2≤t := (le_div_iff₀ (by positivity)).mpr (by linarith [le_max_left (4*Real.log m) (-2*Real.log x₀) |>.trans hn])
    have hhalf : a*(n:ℝ)/(4*Real.log m)=t/2 := by dsimp [t]; ring
    rw [hhalf]; linarith
  have exn : Real.exp (-a*(n:ℝ))≤x₀/m^k := by
    have hlog : -a*(n:ℝ)≤Real.log x₀-(k:ℝ)*Real.log m := by
      have H := mul_le_mul_of_nonneg_right k_le lm.le
      have E : t*Real.log m = a*(n:ℝ)/2 := by dsimp [t]; field_simp
      rw [E] at H
      linarith [le_max_right (4*Real.log m) (-2*Real.log x₀) |>.trans hn]
    calc
      _ ≤ Real.exp (Real.log x₀-(k:ℝ)*Real.log m) := Real.exp_le_exp.mpr hlog
      _ = _ := by rw [Real.exp_sub,Real.exp_log hx,Real.exp_nat_mul,Real.exp_log mpos]
  calc
    F (Real.exp (-a*(n:ℝ))) ≤ F (x₀/m^k) := mono exn
    _ ≤ q^k := small_tail_iterate F mono m p x₀ hm hp hp1 hx hF hsmall rec k
    _ = Real.exp ((k:ℝ)*Real.log q) := by rw [Real.exp_nat_mul,Real.exp_log qpos]
    _ ≤ Real.exp (-c*(n:ℝ)) := by
      apply Real.exp_le_exp.mpr
      have H := mul_le_mul_of_nonpos_right klower lq.le
      convert H using 1 <;> dsimp [c] <;> ring

#print axioms small_tail_iterate
#print axioms small_tail_exp
end
end KiwiLean.S0012



/-! Deterministic charge bound for the backwards stationary GW spine.
The convolution expansion of an autoregressive sequence can visit a large
weight only when one of the inputs pays a logarithmic charge. -/
namespace KiwiLean.S0012
open Set Filter
open scoped BigOperators Topology Classical
noncomputable section

/-- The number of future offsets charged by an input of size x. -/
def charge (b A x : ℝ) : ℕ := if A<x then ⌈Real.log (x/A)/Real.log b⌉₊ else 0

theorem charge_offset {b A x : ℝ} (hb : 1<b) (hA : 0<A) (i : ℕ)
    (h : A*b^i<x) : i<charge b A x := by
  have bpos : 0<b:=zero_lt_one.trans hb
  have Ax : A<x := (le_mul_of_one_le_right hA.le (one_le_pow₀ hb.le)).trans_lt h
  have hm : b^i<x/A := (lt_div_iff₀ hA).mpr (by rwa [mul_comm])
  have hl := Real.strictMonoOn_log (by positivity : 0<b^i) (div_pos (hA.trans Ax) hA) hm
  rw [Real.log_pow] at hl
  have hdiv : (i:ℝ)<Real.log (x/A)/Real.log b := (lt_div_iff₀ (Real.log_pos hb)).mpr hl
  unfold charge
  simp only [Ax,ite_true]
  exact (Nat.lt_ceil).mpr hdiv

theorem charge_le_log {b A x : ℝ} (hb : 1<b) (hA : 0<A) (h : A<x) :
    (charge b A x : ℝ) ≤ 1+Real.log (x/A)/Real.log b := by
  simp only [charge,h,ite_true]
  have tpos : 0≤Real.log (x/A)/Real.log b := div_nonneg (Real.log_nonneg ((one_le_div hA).mpr h.le)) (Real.log_pos hb).le
  exact (Nat.ceil_lt_add_one tpos).le.trans_eq (add_comm _ _)

/-- The deterministic input-charge estimate, independent of stationarity or
probability. `x` denotes the initial state and successive scaled innovations. -/
theorem spine_large_charge (x : ℕ→ℝ) (W : ℕ→ℝ) (m b R : ℝ)
    (hm : 1<m) (hb : 1<b) (hbm : b<m) (hR : 0<R)
    (_hx : ∀ j,0≤x j) (hW : ∀ i, W i=∑ j∈Finset.range (i+1), x j/m^(i-j))
    (i : ℕ) (hi : R<W i) :
    ∃ j≤i, i-j<charge b ((1-b/m)*R) (x j) := by
  let r := b/m
  let A := (1-r)*R
  have mp : 0<m := zero_lt_one.trans hm
  have rp : 0<r := div_pos (zero_lt_one.trans hb) mp
  have rl : r<1 := (div_lt_one mp).mpr hbm
  have Ap : 0<A:=mul_pos (sub_pos.mpr rl) hR
  by_contra H
  push Not at H
  have Hx (j : ℕ) (hj : j≤i) : x j≤A*b^(i-j) := by
    by_contra! h
    exact (H j hj).not_gt (charge_offset hb Ap _ h)
  have sum_bound : W i ≤ A*∑ h∈Finset.range (i+1), r^h := by
    rw [hW i,Finset.mul_sum]
    calc
      _ ≤ ∑ j∈Finset.range (i+1), (A*b^(i-j))/m^(i-j) := by
        apply Finset.sum_le_sum
        intro j hj
        exact div_le_div_of_nonneg_right (Hx j (by simpa using hj)) (by positivity)
      _ = ∑ j∈Finset.range (i+1), A*r^(i-j) := by
        apply Finset.sum_congr rfl
        intro j _
        dsimp [r]; rw [div_pow]; ring
      _ = _ := by
        simpa using Finset.sum_range_reflect (fun h => A*r^h) (i+1)
  have hs : ∑ h∈Finset.range (i+1), r^h ≤ 1/(1-r) := by
    have H := (summable_geometric_of_lt_one rp.le rl).sum_le_tsum (Finset.range (i+1)) (fun _ _ => by positivity)
    rw [tsum_geometric_of_lt_one rp.le rl] at H
    simpa [one_div] using H
  have eqR : A*(1/(1-r))=R := by dsimp [A]; field_simp [show 1-r≠0 by linarith]
  exact hi.not_ge (sum_bound.trans ((mul_le_mul_of_nonneg_left hs Ap.le).trans_eq eqR))

#print axioms charge_offset
#print axioms charge_le_log
#print axioms spine_large_charge
end
end KiwiLean.S0012



/-! Count large backwards-spine states by the total logarithmic charges of
independent inputs. -/
namespace KiwiLean.S0012
open scoped Classical BigOperators
noncomputable section

/-- A deterministic covering by charge intervals. -/
theorem charged_count (W : ℕ→ℝ) (J : ℕ→ℕ) (R : ℝ) (n : ℕ)
    (h : ∀ i<n, R<W i → ∃ j≤i, i-j<J j) :
    ((Finset.range n).filter fun i => R<W i).card ≤ ∑ j∈Finset.range n, J j := by
  let C (j : ℕ) := (Finset.range n).filter fun i => j≤i ∧ i-j<J j
  have sub : (Finset.range n).filter (fun i => R<W i) ⊆ (Finset.range n).biUnion C := by
    intro i hi
    obtain ⟨hn,hW⟩:=Finset.mem_filter.mp hi
    have hin := Finset.mem_range.mp hn
    obtain ⟨j,hji,hJ⟩ := h i hin hW
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr (hji.trans_lt hin),Finset.mem_filter.mpr ⟨hn,hji,hJ⟩⟩
  have cardC (j : ℕ) : (C j).card≤J j := by
    rw [← Finset.card_range (J j)]
    apply Finset.card_le_card_of_injOn (fun i : ℕ => i-j)
    · intro i hi
      have H := (Finset.mem_filter.mp hi).2.2
      exact Finset.mem_range.mpr H
    · intro a ha b hb he
      have ha' := (Finset.mem_filter.mp ha).2.1
      have hb' := (Finset.mem_filter.mp hb).2.1
      omega
  exact (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => cardC j))

/-- Explicit count bound for the actual autoregressive expansion. -/
theorem spine_charge_total (x W : ℕ→ℝ) (m b R : ℝ) (hm : 1<m) (hb : 1<b)
    (hbm : b<m) (hR : 0<R) (hx : ∀ j,0≤x j)
    (hW : ∀ i, W i=∑ j∈Finset.range (i+1), x j/m^(i-j)) (n : ℕ) :
    ((Finset.range n).filter fun i => R<W i).card ≤ ∑ j∈Finset.range n, charge b ((1-b/m)*R) (x j) := by
  apply charged_count
  intro i _ hi
  exact spine_large_charge x W m b R hm hb hbm hR hx hW i hi

#print axioms charged_count
#print axioms spine_charge_total
end
end KiwiLean.S0012



/-! Multiplicative flow products on literal finite legal Ulam paths.
This deterministic module does not presume stationarity of either flow. -/
namespace KiwiLean.S0012
open scoped Classical BigOperators
noncomputable section

abbrev SplitRule := Address → ℕ → ℝ

def shifted (p : SplitRule) (i : ℕ) : SplitRule := fun v j => p (i::v) j

def pathMass (p : SplitRule) : Address → ℝ
  | [] => 1
  | i::v => p [] i * pathMass (shifted p i) v

@[simp] theorem pathMass_nil (p : SplitRule) : pathMass p [] = 1 := rfl
@[simp] theorem pathMass_cons (p : SplitRule) (i : ℕ) (v : Address) :
    pathMass p (i::v)=p [] i*pathMass (shifted p i) v := rfl

theorem pathMass_append_one (p : SplitRule) (v : Address) (i : ℕ) :
    pathMass p (v++[i])=pathMass p v*p v i := by
  induction v generalizing p with
  | nil => simp [shifted]
  | cons j v ih => simp [ih,shifted,mul_assoc]

theorem pathMass_nonneg (p : SplitRule) (hp : ∀ v i,0≤p v i) (v : Address) : 0≤pathMass p v := by
  induction v generalizing p with
  | nil => simp
  | cons i v ih => exact mul_nonneg (hp [] i) (ih (shifted p i) fun u j => hp (i::u) j)

theorem pathMass_mul (p q : SplitRule) (v : Address) :
    pathMass (fun u i => p u i*q u i) v = pathMass p v*pathMass q v := by
  induction v generalizing p q with
  | nil => simp
  | cons i v ih =>
    change p [] i*q [] i*pathMass (fun u j => shifted p i u j*shifted q i u j) v= _
    rw [ih,pathMass_cons,pathMass_cons]
    ring

theorem pathMass_affinity (p q : SplitRule) (hp : ∀ v i,0≤p v i) (hq : ∀ v i,0≤q v i) (v : Address) :
    pathMass (fun u i => Real.sqrt (p u i*q u i)) v = Real.sqrt (pathMass p v*pathMass q v) := by
  induction v generalizing p q with
  | nil => simp
  | cons i v ih =>
    change Real.sqrt (p [] i*q [] i)*pathMass (fun u j => Real.sqrt (shifted p i u j*shifted q i u j)) v = _
    rw [ih (shifted p i) (shifted q i) (fun u j => hp (i::u) j) (fun u j => hq (i::u) j),pathMass_cons,pathMass_cons]
    rw [← Real.sqrt_mul (mul_nonneg (hp [] i) (hq [] i))]
    congr 1; ring

/-- For nonnegative subprobability splits, total depth mass is at most 1.
The sum uses the exact legal finite generation, not all addresses. -/
theorem pathMass_sum_le_one (T : Tree) (p : SplitRule) (hp : ∀ v i,0≤p v i)
    (hs : ∀ v, ∑ i∈Finset.range (T v), p v i≤1) (n : ℕ) :
    ∑ v∈level T n,pathMass p v≤1 := by
  induction n generalizing T p with
  | zero => simp [level]
  | succ n ih =>
    rw [level_succ_root,Finset.sum_biUnion]
    · calc
        _ = ∑ i∈Finset.range (T []), p [] i*∑ v∈level (below T [i]) n,pathMass (shifted p i) v := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_image (fun _ _ _ _ h => List.cons.inj h |>.2),Finset.mul_sum]
          simp only [pathMass_cons]
        _ ≤ ∑ i∈Finset.range (T []),p [] i := by
          apply Finset.sum_le_sum
          intro i _
          have H := ih (below T [i]) (shifted p i) (fun u j => hp (i::u) j) (fun u => hs (i::u))
          simpa using mul_le_mul_of_nonneg_left H (hp [] i)
        _ ≤ 1 := hs []
    · intro i _ j _ hne
      apply Finset.disjoint_left.mpr
      intro v hi hj
      obtain ⟨a,_,ha⟩:=Finset.mem_image.mp hi
      obtain ⟨b,_,hb⟩:=Finset.mem_image.mp hj
      exact hne (List.cons.inj (ha.trans hb.symm)).1

/-- The actual number of marked nonterminal vertices of a path. -/
def defectCount (D : Address→Prop) : Address→ℕ
  | [] => 0
  | i::v => (if D [] then 1 else 0)+defectCount (fun u => D (i::u)) v

theorem pathMass_defect_bound (S : Address→ℝ) (D : Address→Prop) (ρ : ℝ)
    (hρ : 0≤ρ) (hS : ∀ v,0≤S v ∧ S v≤1) (hD : ∀ v,D v→S v≤ρ) (v : Address) :
    pathMass (fun u _ => S u) v ≤ ρ^(defectCount D v) := by
  induction v generalizing S D with
  | nil => simp [defectCount]
  | cons i v ih =>
    change S []*pathMass (fun u _ => S (i::u)) v≤ρ^((if D [] then 1 else 0)+defectCount (fun u=>D (i::u)) v)
    have I := ih (fun u => S (i::u)) (fun u => D (i::u)) (fun u => hS _) (fun u => hD _)
    rw [pow_add]
    apply mul_le_mul _ I (pathMass_nonneg _ (fun u _ => (hS (i::u)).1) _) (by positivity)
    by_cases h : D []
    · simpa [h] using hD [] h
    · simpa [h] using (hS []).2

#print axioms pathMass_affinity
#print axioms pathMass_sum_le_one
#print axioms pathMass_defect_bound
end
end KiwiLean.S0012



/-! From separated local probability splits to exponential global
Hellinger affinity, with an explicit low-defect exceptional path term. -/
namespace KiwiLean.S0012
open scoped Classical BigOperators
noncomputable section

/-- Agreement on every legal child suffices on an actual legal path. -/
theorem pathMass_congr_legal (T : Tree) (p q : SplitRule)
    (h : ∀ v i, i<T v→p v i=q v i) (v : Address) (hv : Legal T v) : pathMass p v=pathMass q v := by
  induction v generalizing T p q with
  | nil => simp
  | cons i v ih =>
    rw [pathMass_cons,pathMass_cons,h [] i hv.1]
    rw [ih (below T [i]) (shifted p i) (shifted q i) (fun u j hu => h (i::u) j hu) hv.2]

def localAffinity (T : Tree) (m u : SplitRule) (v : Address) : ℝ :=
  hellinger (Finset.range (T v)) (m v) (u v)

def normalizedAffinity (T : Tree) (m u : SplitRule) (v : Address) (i : ℕ) : ℝ :=
  if 0<localAffinity T m u v then Real.sqrt (m v i*u v i)/localAffinity T m u v else 0

private theorem normalized_nonneg (T : Tree) (m u : SplitRule) (v : Address) (i : ℕ) :
    0≤normalizedAffinity T m u v i := by unfold normalizedAffinity; split <;> positivity

private theorem normalized_sum_le (T : Tree) (m u : SplitRule) (v : Address) :
    ∑ i∈Finset.range (T v), normalizedAffinity T m u v i≤1 := by
  by_cases h : 0<localAffinity T m u v
  · simp only [normalizedAffinity,h,ite_true,← Finset.sum_div]
    change localAffinity T m u v/localAffinity T m u v≤1
    rw [div_self h.ne']
  · simp [normalizedAffinity,h]

private theorem normalized_exact (T : Tree) (m u : SplitRule) (v : Address) (i : ℕ) (hi : i<T v) :
    Real.sqrt (m v i*u v i) = normalizedAffinity T m u v i * localAffinity T m u v := by
  by_cases h : 0<localAffinity T m u v
  · simp only [normalizedAffinity,h,ite_true]; field_simp
  · have H : Real.sqrt (m v i*u v i)≤localAffinity T m u v := Finset.single_le_sum (f:=fun i => Real.sqrt (m v i*u v i))
      (fun _ _ => Real.sqrt_nonneg _) (Finset.mem_range.mpr hi)
    have hz : Real.sqrt (m v i*u v i)=0 := le_antisymm (H.trans (le_of_not_gt h)) (Real.sqrt_nonneg _)
    simp [normalizedAffinity,h,hz]

/-- Actual depth affinity is bounded by the exponential in the required
number of local defects plus the square root of the low-defect reference
mass. This is the deterministic decomposition used after the reverse-spine
avoidance estimate. -/
theorem path_affinity_defect_bound (T : Tree) (m u : SplitRule)
    (hm : ∀ v i,0≤m v i) (hu : ∀ v i,0≤u v i)
    (hms : ∀ v,∑ i∈Finset.range (T v),m v i≤1) (hus : ∀ v,∑ i∈Finset.range (T v),u v i≤1)
    (D : Address→Prop) (ρ : ℝ) (hρ : 0≤ρ) (hr : ρ≤1)
    (hdefect : ∀ v,D v→localAffinity T m u v≤ρ) (n k : ℕ) :
    hellinger (level T n) (pathMass m) (pathMass u) ≤
      ρ^k+Real.sqrt (∑ v∈(level T n).filter (fun v => defectCount D v<k), pathMass u v) := by
  let S := localAffinity T m u
  let q := normalizedAffinity T m u
  let G := (level T n).filter fun v => k≤defectCount D v
  let B := (level T n).filter fun v => ¬k≤defectCount D v
  have hS (v : Address) : 0≤S v ∧ S v≤1 := by
    refine ⟨hellinger_nonneg _ _ _,?_⟩
    have H := hellinger_le_mass (Finset.range (T v)) (m v) (u v) (fun i _ => hm v i) (fun i _ => hu v i)
    have hmul : (∑ i∈Finset.range (T v),m v i)*(∑ i∈Finset.range (T v),u v i) ≤ 1 :=
      mul_le_one₀ (hms v) (Finset.sum_nonneg fun i _ => hu v i) (hus v)
    exact H.trans (by simpa using Real.sqrt_le_sqrt hmul)
  have exactPath (v : Address) (hv : Legal T v) :
      Real.sqrt (pathMass m v*pathMass u v)= pathMass q v*pathMass (fun w _ => S w) v := by
    rw [← pathMass_affinity m u hm hu,← pathMass_mul]
    exact pathMass_congr_legal T _ _ (normalized_exact T m u) v hv
  have hg (v : Address) (hv : v∈G) : Real.sqrt (pathMass m v*pathMass u v)≤ρ^k*pathMass q v := by
    have hl := (mem_level T n v).mp (Finset.mem_filter.mp hv).1
    rw [exactPath v hl.2,mul_comm (ρ^k) (pathMass q v)]
    apply mul_le_mul_of_nonneg_left _ (pathMass_nonneg q (normalized_nonneg T m u) v)
    have H := pathMass_defect_bound S D ρ hρ hS hdefect v
    refine H.trans ?_
    have hk : k≤defectCount D v := (Finset.mem_filter.mp hv).2
    calc
      ρ^(defectCount D v) = ρ^(k+(defectCount D v-k)) := by rw [Nat.add_sub_of_le hk]
      _ = ρ^k*ρ^(defectCount D v-k) := pow_add _ _ _
      _ ≤ ρ^k := mul_le_of_le_one_right (pow_nonneg hρ k) (pow_le_one₀ hρ hr)
  have gsum : hellinger G (pathMass m) (pathMass u)≤ρ^k := by
    unfold hellinger
    calc
      _ ≤ ∑ v∈G,ρ^k*pathMass q v := Finset.sum_le_sum hg
      _ = ρ^k*∑ v∈G,pathMass q v := (Finset.mul_sum _ _ _).symm
      _ ≤ ρ^k*∑ v∈level T n,pathMass q v := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hρ _)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun v _ _ => pathMass_nonneg q (normalized_nonneg T m u) v)
      _ ≤ ρ^k := by
        simpa using mul_le_mul_of_nonneg_left (pathMass_sum_le_one T q (normalized_nonneg T m u) (normalized_sum_le T m u) n) (pow_nonneg hρ k)
  have bsum : hellinger B (pathMass m) (pathMass u)≤Real.sqrt (∑ v∈B,pathMass u v) := by
    have H := hellinger_le_mass B (pathMass m) (pathMass u)
      (fun v _ => pathMass_nonneg m hm v) (fun v _ => pathMass_nonneg u hu v)
    apply H.trans; apply Real.sqrt_le_sqrt
    have hM : ∑ v∈B,pathMass m v≤1 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun v _ _ => pathMass_nonneg m hm v)).trans (pathMass_sum_le_one T m hm hms n)
    exact mul_le_of_le_one_left (Finset.sum_nonneg fun v _ => pathMass_nonneg u hu v) hM
  have es : hellinger (level T n) (pathMass m) (pathMass u)=hellinger G (pathMass m) (pathMass u)+hellinger B (pathMass m) (pathMass u) := by
    unfold hellinger G B
    rw [Finset.sum_filter_add_sum_filter_not]
  rw [es]
  exact add_le_add gsum (by simpa [B,not_le] using bsum)

#print axioms path_affinity_defect_bound
end
end KiwiLean.S0012

