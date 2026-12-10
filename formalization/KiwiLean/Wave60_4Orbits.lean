module

public import KiwiLean.Wave60_4
public import Mathlib.Tactic.Positivity
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

/-! Wave 60.4: complete classification of starting values for an even divisor. -/
namespace KiwiLean.Wave60_4Orbits

open Function Filter
open KiwiLean.Wave60_4

private theorem t_div_pow (d x j : ℕ) : T d x / 2^j = T d (x/2^j) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,
      ih,T_half]

private theorem f_cap {d x j : ℕ} (hx : x < 2^j) : F d x ≤ 2^j := by
  have he : T d x / 2^j = 0 := by
    rw [t_div_pow, Nat.div_eq_of_lt hx]
    simp [T]
  have lt : T d x < 2^j := by
    simpa [he] using (Nat.div_lt_iff_lt_mul (x:=T d x) (y:=1)
      (by positivity : 0 < 2^j)).mp (by omega)
  unfold F
  omega

private theorem f_floor {d x j : ℕ} (hd : 2 ≤ d) (lo : 2^j ≤ x)
    (hi : x < 2^(j+1)) : 2^j < F d x := by
  have hp : 0 < 2^j := by positivity
  have h1 : 1 ≤ x/2^j := (Nat.le_div_iff_mul_le hp).mpr (by simpa using lo)
  have h2 : x/2^j < 2 := (Nat.div_lt_iff_lt_mul hp).mpr (by
    simpa [pow_succ,Nat.mul_comm] using hi)
  have hdiv : x/2^j = 1 := by omega
  have he : T d x / 2^j = 1 := by
    rw [t_div_pow,hdiv]
    simp [T,Nat.div_eq_of_lt (by omega : 1<d)]
  have ll : 2^j ≤ T d x := by
    simpa using (Nat.le_div_iff_mul_le hp).mp (by omega : 1 ≤ T d x/2^j)
  unfold F
  omega

private theorem f_inj {d} (he : Even d) : Injective (F d) := by
  intro x y h
  apply T_injective_even he
  unfold F at h
  omega

private theorem orbit_ne_zero {d x n : ℕ} (hn : 0 < n) : (F d)^[n] x ≠ 0 := by
  cases n with
  | zero => omega
  | succ n => rw [iterate_succ_apply']; simp [F]

/-- Every dyadic boundary lies on the zero orbit. -/
theorem zero_hits_power {d : ℕ} (he : Even d) (j : ℕ) : ∃ n, (F d)^[n] 0 = 2^j := by
  have E : ∃ n, 2^j ≤ (F d)^[n] 0 :=
    (Filter.tendsto_atTop.1 (even_zero_orbit_diverges he) (2^j)).exists
  have H := Nat.find_spec E
  cases hn : Nat.find E with
  | zero =>
    rw [hn] at H
    simpa using (not_le_of_gt (by positivity : 0 < 2^j)) H
  | succ n =>
    have hn' : n < Nat.find E := by omega
    have low := Nat.find_min E hn'
    have upper := f_cap (d:=d) (x:=(F d)^[n] 0) (j:=j) (by omega)
    rw [hn,iterate_succ_apply'] at H
    exact ⟨n+1, by rw [iterate_succ_apply']; omega⟩

private theorem joins_zero {d x n m : ℕ} (he : Even d)
    (h : (F d)^[n] x = (F d)^[m] 0) : ∃ j, x = (F d)^[j] 0 := by
  by_cases hn : n ≤ m
  · have hm : m = n+(m-n) := by omega
    rw [hm,iterate_add_apply] at h
    exact ⟨m-n, (f_inj he).iterate n h⟩
  · have hns : n = m+(n-m) := by omega
    rw [hns,iterate_add_apply] at h
    have hz : (F d)^[n-m] x = 0 := (f_inj he).iterate m h
    exact (orbit_ne_zero (show 0<n-m by omega) hz).elim

private theorem bounded_off_zero {d x j : ℕ} (he : Even d) (hx : x < 2^j)
    (hn : ¬∃ n, x = (F d)^[n] 0) : ∀ n, (F d)^[n] x < 2^j := by
  intro n
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [iterate_succ_apply']
    have HB := f_cap (d:=d) ih
    by_contra ng
    have eq : F d ((F d)^[n] x) = 2^j := by omega
    obtain ⟨m,hm⟩ := zero_hits_power he j
    apply hn
    apply joins_zero he (n:=n+1) (m:=m)
    rwa [iterate_succ_apply',hm]

/-- The nonzero seeds on the zero orbit diverge; every other seed is periodic
from its very first value. Apart from the zero orbit there are no transient
tails for positive even divisors. -/
theorem classify_even_seed {d x : ℕ} (he : Even d) :
    ((∃ j, x = (F d)^[j] 0) ∧ Tendsto (fun n => (F d)^[n] x) atTop atTop) ∨
    ((¬∃ j, x = (F d)^[j] 0) ∧ ∃ p > 0, (F d)^[p] x = x) := by
  by_cases hx : ∃ j, x = (F d)^[j] 0
  · left
    refine ⟨hx,?_⟩
    obtain ⟨j,rfl⟩ := hx
    apply Injective.nat_tendsto_atTop
    intro m n e
    change (F d)^[m] ((F d)^[j] 0) = (F d)^[n] ((F d)^[j] 0) at e
    rw [← iterate_add_apply,← iterate_add_apply] at e
    have h := (even_zero_orbit_injective he) e
    omega
  · right
    refine ⟨hx,?_⟩
    let j := x.log2+1
    have hb := bounded_off_zero he (Nat.lt_log2_self (n:=x)) hx
    have hni : ¬Injective (fun n => (F d)^[n] x) := by
      intro hi
      have ht := Filter.tendsto_atTop.1 hi.nat_tendsto_atTop (2^j)
      obtain ⟨n,hn⟩ := ht.exists
      exact (not_le_of_gt (hb n)) hn
    obtain ⟨a,b,e,ne⟩ := not_injective_iff.mp hni
    wlog hab : a < b generalizing a b
    · exact this b a e.symm (Ne.symm ne) (by omega)
    have hsum : b = a+(b-a) := by omega
    rw [hsum,iterate_add_apply] at e
    exact ⟨b-a,by omega,((f_inj he).iterate a e).symm⟩

/-- Within a block no step stays below its lower boundary or jumps past the
next power. There is a unique exit vertex, and it is on the zero orbit. -/
theorem dyadic_block_unique_exit {d : ℕ} (hd : 2 ≤ d) (he : Even d) (j : ℕ) :
    (∀ x, 2^j ≤ x → x < 2^(j+1) → 2^j < F d x ∧ F d x ≤ 2^(j+1)) ∧
    ∃! x, (2^j ≤ x ∧ x < 2^(j+1)) ∧ F d x = 2^(j+1) ∧ ∃ n, x = (F d)^[n] 0 := by
  refine ⟨fun _ h1 h2 => ⟨f_floor hd h1 h2,f_cap h2⟩,?_⟩
  obtain ⟨m,hm⟩ := zero_hits_power he (j+1)
  cases m with
  | zero =>
    have hp : 0 < (2:ℕ)^(j+1) := by positivity
    simp at hm
    omega
  | succ m =>
    rw [iterate_succ_apply'] at hm
    have upper : (F d)^[m] 0 < 2^(j+1) := by
      by_contra! h
      -- A higher block cannot send a vertex to this boundary.
      have fge : 2^(j+1) < F d ((F d)^[m] 0) := by
        let a := (F d)^[m] 0
        have ha : a ≠ 0 := Nat.ne_of_gt ((by positivity : 0 < 2^(j+1)).trans_le h)
        have hle : j+1 ≤ a.log2 := (Nat.le_log2 ha).2 h
        have hp : 2^(j+1) ≤ 2^a.log2 := Nat.pow_le_pow_right (by decide) hle
        exact hp.trans_lt (f_floor hd (Nat.log2_self_le ha) Nat.lt_log2_self)
      omega
    have lower : 2^j ≤ (F d)^[m] 0 := by
      by_contra! h
      have fu := f_cap (d:=d) h
      rw [hm,pow_succ] at fu
      have : 0 < (2:ℕ)^j := by positivity
      omega
    exact ⟨(F d)^[m] 0,⟨⟨lower,upper⟩,hm, m,rfl⟩,fun y hy => f_inj he (hy.2.1.trans hm.symm)⟩

#print axioms classify_even_seed
#print axioms dyadic_block_unique_exit


/-- The number of trailing zero digits; only positive arguments are used. -/
def lowExp (x : ℕ) : ℕ :=
  if 0 < x ∧ x % 2 = 0 then lowExp (x/2) + 1 else 0
termination_by x

private lemma low_even {x : ℕ} (h : 0 < x ∧ x%2=0) :
    lowExp x = lowExp (x/2)+1 := by rw [lowExp,ite_eq_left h]

private lemma low_odd {x : ℕ} (h : x%2=1) : lowExp x = 0 := by
  rw [lowExp, ite_eq_right (by omega)]

private theorem low_residue {x : ℕ} (h : 0 < x) :
    x % 2^(lowExp x+1) = 2^lowExp x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases h0 : x%2=0
    · have h2 : 0 < x/2 := by omega
      have ih := ih (x/2) (by omega) h2
      have hnx : x = 2*(x/2) := by omega
      calc
        x % 2^(lowExp x+1) = (2*(x/2)) % (2*2^(lowExp (x/2)+1)) := by
          rw [low_even ⟨h,h0⟩,pow_succ']
          exact congrArg (fun z : ℕ => z % (2*2^(lowExp (x/2)+1))) hnx
        _ = 2*(x/2 % 2^(lowExp (x/2)+1)) := Nat.mul_mod_mul_left _ _ _
        _ = 2^lowExp x := by rw [ih,low_even ⟨h,h0⟩,pow_succ']
    · have h1 : x%2=1 := by omega
      simpa [low_odd h1] using h1

private theorem residue_order_unique {x k : ℕ} (hx : 0 < x)
    (h : x % 2^(k+1) = 2^k) : lowExp x = k := by
  have inv {a b : ℕ} (ha : x % 2^(a+1) = 2^a)
      (hb : x % 2^(b+1) = 2^b) : ¬ a<b := by
    intro lt
    have H := Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 2 (show a+1≤b+1 by omega))
    rw [hb, Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (show a+1≤b by omega)), ha] at H
    exact (by positivity : 0 < (2:ℕ)^a).ne' H.symm
  have hl := low_residue hx
  have h1 := inv hl h
  have h2 := inv h hl
  omega

private theorem xor_pred_eq {x : ℕ} (h : 0 < x) :
    x ^^^ (x-1) = 2^(lowExp x+1)-1 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    have parity : (x ^^^ (x-1)) % 2 = 1 := by
      rw [Nat.xor_mod_two_eq]
      omega
    by_cases h0 : x%2=0
    · have hx : 0 < x/2 := by omega
      have ih := ih (x/2) (by omega) hx
      have div : (x ^^^ (x-1))/2 = 2^(lowExp (x/2)+1)-1 := by
        rw [Nat.xor_div_two,show (x-1)/2=x/2-1 by omega]
        exact ih
      rw [low_even ⟨h,h0⟩,pow_succ]
      have hp : 0 < (2:ℕ)^(lowExp (x/2)+1) := by positivity
      omega
    · have div : (x ^^^ (x-1))/2 = 0 := by
        rw [Nat.xor_div_two,show (x-1)/2=x/2 by omega,Nat.xor_self]
      rw [low_odd (by omega)]
      norm_num
      omega

private theorem first_pos_residue {x r k : ℕ} (hm : (x+r) % 2^(k+1) = 0)
    (hr : r % 2^(k+1) = 2^k) : x % 2^(k+1) = 2^k := by
  let p := 2^(k+1)
  let a := 2^k
  let y := x % p + a
  have ep : p = 2*a := by dsimp [p,a]; rw [pow_succ']
  have ap : 0 < a := by dsimp [a]; positivity
  have lt0 := Nat.mod_lt x (show 0 < p by omega)
  have hy : 0 < y := by dsimp [y]; omega
  have hy' : y < 2*p := by dsimp [y]; omega
  have hm' : y%p=0 := by
    change (x%p+a)%p=0
    rw [← show r%p=a from hr, ← Nat.add_mod]
    exact hm
  have hp : p ≤ y := Nat.le_of_dvd hy (Nat.dvd_iff_mod_eq_zero.mpr hm')
  rw [Nat.mod_eq_sub_mod hp, Nat.mod_eq_of_lt (by omega : y-p<p)] at hm'
  change x%p=a
  dsimp only [y] at hm'
  omega

private lemma fixed_iff_quot {d x : ℕ} (hx : 0 < x) :
    F d x = x ↔ x/d = 2^(lowExp x+1)-1 := by
  have he : x ^^^ (x-1) = 2^(lowExp x+1)-1 := xor_pred_eq hx
  constructor
  · intro h
    have q : x ^^^ (x/d) = x-1 := by unfold F T at h; omega
    have t := congrArg (fun z : ℕ => x ^^^ z) q
    rwa [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,he] at t
  · intro h
    have eq1 : x/d = x ^^^ (x-1) := h.trans he.symm
    unfold F T
    rw [eq1,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
    omega

/-- The exact fixed-point parameter measured backwards from the relevant
dyadic multiple. `lowExp` is the exponent of two dividing positive r. -/
def fixedParam (d r : ℕ) : ℕ := d * 2^(lowExp r+1)-r

theorem fixed_parameter (d : ℕ) (hd : 0 < d) {r : ℕ} (hr : 0 < r) (hrd : r ≤ d) :
    F d (fixedParam d r) = fixedParam d r := by
  let k := lowExp r
  let x := fixedParam d r
  have hp : 2 ≤ 2^(k+1) := by
    rw [pow_succ]
    have : 0 < (2:ℕ)^k := by positivity
    omega
  have hdp : d*2 ≤ d*2^(k+1) := Nat.mul_le_mul_left _ hp
  have hx : 0 < x := by unfold x fixedParam; change 0<d*2^(k+1)-r; omega
  have sum : x+r = d*2^(k+1) := by
    change (d*2^(k+1)-r)+r = d*2^(k+1)
    omega
  have hm : (x+r) % 2^(k+1) = 0 := by rw [sum,Nat.mul_mod_left]
  have hkx : lowExp x = k :=
    residue_order_unique hx (first_pos_residue hm (low_residue hr))
  change F d x = x
  rw [fixed_iff_quot hx,hkx]
  have L : (2^(k+1)-1)*d ≤ x := by
    rw [Nat.sub_mul,one_mul,mul_comm (2^(k+1)) d]
    omega
  have U : x < 2^(k+1)*d := by
    rw [Nat.mul_comm]
    omega
  apply Nat.le_antisymm
  · have := (Nat.div_lt_iff_lt_mul hd).mpr U
    omega
  · exact (Nat.le_div_iff_mul_le hd).mpr L

private lemma fixed_positive {d x : ℕ} (h : F d x = x) : 0<x := by
  cases x with
  | zero => simp [F,T] at h
  | succ x => exact Nat.succ_pos x

theorem all_fixed_parameter (d : ℕ) (hd : 0 < d) {x : ℕ} (h : F d x = x) :
    ∃ r : ℕ, 0 < r ∧ r ≤ d ∧ fixedParam d r = x := by
  have hx : 0<x := fixed_positive h
  let k := lowExp x
  have q : x/d = 2^(k+1)-1 := (fixed_iff_quot hx).mp h
  have hp : 0 < (2:ℕ)^(k+1) := by positivity
  have U : x < 2^(k+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (by omega)
  have L : (2^(k+1)-1)*d ≤ x := (Nat.le_div_iff_mul_le hd).mp (by omega)
  rw [Nat.sub_mul,one_mul,mul_comm (2^(k+1)) d] at L
  rw [mul_comm (2^(k+1)) d] at U
  let r := d*2^(k+1)-x
  have hr : 0 < r := by unfold r; omega
  have hrd : r ≤ d := by unfold r; omega
  have sum : r+x=d*2^(k+1) := by unfold r; omega
  have hm : (r+x) % 2^(k+1) = 0 := by rw [sum,Nat.mul_mod_left]
  have hkr : lowExp r = k :=
    residue_order_unique hr (first_pos_residue hm (low_residue hx))
  refine ⟨r,hr,hrd,?_⟩
  unfold fixedParam
  rw [hkr]
  omega

theorem fixed_count (d : ℕ) (hd : 0 < d) :
    Nat.card {x : ℕ // F d x = x} = d := by
  let p (i : Fin d) : {x : ℕ // F d x = x} :=
    ⟨fixedParam d (i.val+1),fixed_parameter d hd (Nat.succ_pos _) i.isLt⟩
  have hinj : Injective p := by
    intro i j h
    have he : fixedParam d (i.val+1) = fixedParam d (j.val+1) := congrArg Subtype.val h
    let a := fixedParam d (i.val+1)
    have hs (r : ℕ) (h0 : 0<r) (h1 : r≤d) (h2 : fixedParam d r = a) :
        a+r=d*2^(lowExp r+1) := by
      rw [← h2,fixedParam]
      have pow : 2 ≤ (2:ℕ)^(lowExp r+1) := by
        rw [pow_succ]
        have : 0 < (2:ℕ)^lowExp r := by positivity
        omega
      have := Nat.mul_le_mul_left d pow
      omega
    have ha := hs (i.val+1) (by omega) i.isLt rfl
    have hb := hs (j.val+1) (by omega) j.isLt he.symm
    have pos : 0<a := fixed_positive (fixed_parameter d hd (Nat.succ_pos i.val) i.isLt)
    have aa : (a+(i.val+1)) % 2^(lowExp (i.val+1)+1) = 0 := by rw [ha,Nat.mul_mod_left]
    have bb : (a+(j.val+1)) % 2^(lowExp (j.val+1)+1) = 0 := by rw [hb,Nat.mul_mod_left]
    have ka := residue_order_unique pos (first_pos_residue aa (low_residue (Nat.succ_pos i.val)))
    have kb := residue_order_unique pos (first_pos_residue bb (low_residue (Nat.succ_pos j.val)))
    rw [← ka] at ha
    rw [← kb] at hb
    exact Fin.ext (by omega)
  have hsurj : Surjective p := by
    intro x
    obtain ⟨r,hr,hrd,he⟩ := all_fixed_parameter d hd x.property
    refine ⟨⟨r-1,by omega⟩,Subtype.ext ?_⟩
    change fixedParam d (r-1+1) = x.val
    rwa [show r-1+1=r by omega]
  rw [← Nat.card_congr (Equiv.ofBijective p ⟨hinj,hsurj⟩)]
  simp

#print axioms fixed_parameter
#print axioms all_fixed_parameter
#print axioms fixed_count


/-- Starting at a block minimum, the orbit stays in that block until it hits
the next power of two, with no cycle or earlier exit. -/
theorem dyadic_path {d : ℕ} (hd : 2 ≤ d) (he : Even d) (j : ℕ) :
    ∃ steps > 0, (F d)^[steps] (2^j) = 2^(j+1) ∧
      ∀ i < steps, 2^j ≤ (F d)^[i] (2^j) ∧ (F d)^[i] (2^j) < 2^(j+1) := by
  obtain ⟨m,hm⟩ := zero_hits_power he j
  have div : Tendsto (fun n => (F d)^[n] (2^j)) atTop atTop := by
    rcases classify_even_seed (x:=2^j) he with h|h
    · exact h.2
    · exact (h.1 ⟨m,hm.symm⟩).elim
  have H : ∃ n, 2^(j+1) ≤ (F d)^[n] (2^j) :=
    ((tendsto_atTop.1 div) (2^(j+1))).exists
  have t := Nat.find_spec H
  have s (n : ℕ) (hn : n < Nat.find H) : (F d)^[n] (2^j) < 2^(j+1) :=
    Nat.lt_of_not_ge (Nat.find_min H hn)
  have hp : (2:ℕ)^j < 2^(j+1) := by
    rw [pow_succ]
    have : 0 < (2:ℕ)^j := by positivity
    omega
  have e : 0 < Nat.find H := by
    by_contra! h
    have q : Nat.find H = 0 := by omega
    rw [q,iterate_zero,id_eq] at t
    omega
  have critical : (F d)^[Nat.find H] (2^j) = 2^(j+1) := by
    have pred : Nat.find H-1 < Nat.find H := by omega
    have u := f_cap (d:=d) (s _ pred)
    have e' : Nat.find H = Nat.find H-1+1 := by omega
    refine le_antisymm ?_ t
    conv_lhs => rw [e',iterate_succ_apply']
    exact u
  refine ⟨Nat.find H,e,critical,?_⟩
  intro i hi
  refine ⟨?_,s i hi⟩
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iterate_succ_apply']
    exact (f_floor hd (ih (by omega)) (s i (by omega))).le

#print axioms dyadic_path


private lemma repeats_at_multiples {d x p : ℕ} (period : (F d)^[p] x = x) (m : ℕ) :
    (F d)^[p*m] x = x := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ,iterate_add_apply,period,ih]

private def orbitBound (d x : ℕ) : ℕ → ℕ
  | 0 => 0
  | q+1 => max (orbitBound d x q) ((F d)^[q] x)

/-- Every periodic orbit is bounded. An explicit bound depends only on its
first period, rather than on a test over a long finite prefix. -/
theorem periodic_bounded {d x p : ℕ} (hp : 0 < p) (h : (F d)^[p] x = x) :
    ∃ B : ℕ, ∀ n, (F d)^[n] x ≤ B := by
  have bell (q m : ℕ) (hm : m < q) : (F d)^[m] x ≤ orbitBound d x q := by
    induction q with
    | zero => omega
    | succ q ih =>
      rw [orbitBound]
      by_cases qt : m < q
      · exact (ih qt).trans (le_max_left _ _)
      · have : m=q := by omega
        subst m
        exact le_max_right _ _
  refine ⟨orbitBound d x p, fun n => ?_⟩
  have E : (F d)^[n] x = (F d)^[n%p] x := by
    conv_lhs => rw [← Nat.mod_add_div n p,iterate_add_apply,repeats_at_multiples h]
  rw [E]
  exact bell _ _ (Nat.mod_lt n hp)

/-- The only unbounded even-divisor orbits are tails of the zero orbit. -/
theorem unbounded_iff_zero_tail {d x : ℕ} (he : Even d) :
    (¬ ∃ B : ℕ, ∀ n, (F d)^[n] x ≤ B) ↔ ∃ j, x = (F d)^[j] 0 := by
  rcases classify_even_seed (x:=x) he with h|h
  · refine ⟨fun _ => h.1,fun _ ⟨B,hB⟩ => ?_⟩
    obtain ⟨n,hn⟩ := ((tendsto_atTop.1 h.2) (B+1)).exists
    exact (by have := hB n; omega : False)
  · obtain ⟨p,hp,e⟩ := h.2
    exact ⟨fun hbad => (hbad (periodic_bounded hp e)).elim,
      fun hhit => (h.1 hhit).elim⟩

#print axioms periodic_bounded
#print axioms unbounded_iff_zero_tail

end KiwiLean.Wave60_4Orbits
