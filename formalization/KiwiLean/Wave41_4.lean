module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Nodup
public import Mathlib.Tactic.Tauto
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Logic.Relation

@[expose] public section

/-! Wave 41.4: Stankova confluence from the finite five-dot local certificate.
The adjacent Wave41_4Certificate module checks the finite premise in Lean. -/
namespace KiwiLean.Wave41_4

open Relation

variable {I R : Type*} [LinearOrder I] [LinearOrder R]

def swap (p : I → R) (i j : I) (x : I) : R :=
  if x = i then p j else if x = j then p i else p x

/-- A witnessed 213-to-123 move, with a bottom-right-cell test. -/
def Move (allowed : I → R → Prop) (p q : I → R) : Prop :=
  ∃ i j k, i < j ∧ j < k ∧ p j < p i ∧ p i < p k ∧ allowed k (p j) ∧ q = swap p i j

def extend (S : Finset I) (p : I → R) (q : S → R) (x : I) : R :=
  if hx : x ∈ S then q ⟨x,hx⟩ else p x

omit [LinearOrder R] in
theorem extend_swap (S : Finset I) (p : I → R) (q : S → R) (i j : S) :
    extend S p (swap q i j) = swap (extend S p q) i.val j.val := by
  funext x
  by_cases hi : x = i.val
  · subst x
    simp [extend, swap, i.property, j.property]
  by_cases hj : x = j.val
  · subst x
    have hji : j ≠ i := fun h => hi (congrArg Subtype.val h)
    simp [extend, swap, hi, hji, i.property, j.property]
  by_cases hx : x ∈ S
  · have ni : (⟨x,hx⟩ : S) ≠ i := fun h => hi (congrArg Subtype.val h)
    have nj : (⟨x,hx⟩ : S) ≠ j := fun h => hj (congrArg Subtype.val h)
    simp [extend, swap, hx, hi, hj, ni, nj]
  · simp [extend, swap, hx, hi, hj]

/-- Any restricted move lifts while keeping outside entries fixed. -/
theorem lift_move (S : Finset I) (allowed : I → R → Prop) (p : I → R)
    {q r : S → R} (h : Move (fun i => allowed i.val) q r) :
    Move allowed (extend S p q) (extend S p r) := by
  obtain ⟨i,j,k,hij,hjk,hji,hik,ha,rfl⟩ := h
  refine ⟨i.val,j.val,k.val,hij,hjk,?_,?_,?_,extend_swap S p q i j⟩
  · simpa [extend, i.property, j.property] using hji
  · simpa [extend, i.property, k.property] using hik
  · simpa [extend, j.property] using ha

theorem lift_chain (S : Finset I) (allowed : I → R → Prop) (p : I → R)
    {q r : S → R} (h : ReflTransGen (Move (fun i => allowed i.val)) q r) :
    ReflTransGen (Move allowed) (extend S p q) (extend S p r) :=
  h.lift (extend S p) (fun _ _ h' => lift_move S allowed p h')

omit [LinearOrder R] in
theorem extend_original (S : Finset I) (p : I → R) :
    extend S p (fun i : S => p i.val) = p := by
  funext x
  by_cases hx : x ∈ S <;> simp [extend, hx]

/-- Viewing values in a restricted row set as their original labels preserves moves. -/
theorem lift_rows (S : Finset R) (allowed : I → R → Prop) {p q : I → S}
    (h : Move (fun i r => allowed i r.val) p q) :
    Move allowed (fun i => (p i).val) (fun i => (q i).val) := by
  obtain ⟨i,j,k,hij,hjk,hji,hik,ha,rfl⟩ := h
  refine ⟨i,j,k,hij,hjk,hji,hik,ha,?_⟩
  funext x
  unfold swap
  split_ifs <;> rfl

/-- Steps with disjoint witnessing triples commute, so the six-column case
needs no finite search once the witness sets are compressed. -/
theorem disjoint_steps_join (allowed : I → R → Prop) (p : I → R)
    {i j k v w x : I} (d : Disjoint ({i,j,k} : Finset I) ({v,w,x} : Finset I))
    (h₁ : i<j ∧ j<k ∧ p j<p i ∧ p i<p k ∧ allowed k (p j))
    (h₂ : v<w ∧ w<x ∧ p w<p v ∧ p v<p x ∧ allowed x (p w)) :
    Join (ReflTransGen (Move allowed)) (swap p i j) (swap p v w) := by
  have dj := Finset.disjoint_left.mp d
  have outside₁ (y : I) (hy : y ∈ ({v,w,x} : Finset I)) : swap p i j y = p y := by
    have ni : y ≠ i := fun e => dj (by simp [e]) hy
    have nj : y ≠ j := fun e => dj (by simp [e]) hy
    simp [swap, ni, nj]
  have outside₂ (y : I) (hy : y ∈ ({i,j,k} : Finset I)) : swap p v w y = p y := by
    have nv : y ≠ v := fun e => dj hy (by simp [e])
    have nw : y ≠ w := fun e => dj hy (by simp [e])
    simp [swap, nv, nw]
  have hv := outside₁ v (by simp)
  have hw := outside₁ w (by simp)
  have hx := outside₁ x (by simp)
  have hi := outside₂ i (by simp)
  have hj := outside₂ j (by simp)
  have hk := outside₂ k (by simp)
  have he : swap (swap p i j) v w = swap (swap p v w) i j := by
    funext y
    change (if y = v then swap p i j w else if y = w then swap p i j v else swap p i j y) =
      (if y = i then swap p v w j else if y = j then swap p v w i else swap p v w y)
    by_cases h : y ∈ ({i,j,k} : Finset I)
    · have nv : y ≠ v := fun e => dj h (by simp [e])
      have nw : y ≠ w := fun e => dj h (by simp [e])
      simp only [ite_eq_right nv, ite_eq_right nw]
      by_cases h₁' : y = i
      · rw [ite_eq_left h₁', hj]
        simp [swap,h₁']
      · by_cases h₂' : y = j
        · rw [ite_eq_right h₁', ite_eq_left h₂', hi]
          simp [swap,h₂',h₁.1.ne.symm]
        · rw [ite_eq_right h₁', ite_eq_right h₂', outside₂ y h]
          simp [swap,h₁',h₂']
    · have ni : y ≠ i := fun e => h (by simp [e])
      have nj : y ≠ j := fun e => h (by simp [e])
      simp only [ite_eq_right ni, ite_eq_right nj]
      by_cases h₁' : y = v
      · rw [ite_eq_left h₁', hw]
        simp [swap,h₁']
      · by_cases h₂' : y = w
        · rw [ite_eq_right h₁', ite_eq_left h₂', hv]
          simp [swap,h₂',h₂.1.ne.symm]
        · simp [swap, ni, nj, h₁', h₂']
  refine ⟨swap (swap p i j) v w, .single ⟨v,w,x,h₂.1,h₂.2.1,?_,?_,?_,rfl⟩,
    .single ⟨i,j,k,h₁.1,h₁.2.1,?_,?_,?_,he⟩⟩
  · simpa only [hw,hv] using h₂.2.2.1
  · simpa only [hv,hx] using h₂.2.2.2.1
  · simpa only [hw] using h₂.2.2.2.2
  · simpa only [hj,hi] using h₁.2.2.1
  · simpa only [hi,hk] using h₁.2.2.2.1
  · simpa only [hj] using h₁.2.2.2.2

/-- Disjoint witnesses commute. Otherwise retain both witnesses on at most five
columns; any join of those restricted moves lifts to the full fork. -/
theorem fork_restrict_lift
    (allowed : I → R → Prop) (p q r : I → R)
    (hq : Move allowed p q) (hr : Move allowed p r) :
    Join (ReflTransGen (Move allowed)) q r ∨
    ∃ (S : Finset I) (q' r' : S → S.image p), S.card ≤ 5 ∧
      let p' : S → S.image p := fun i => ⟨p i.val, Finset.mem_image_of_mem p i.property⟩
      let allows : S → S.image p → Prop := fun i v => allowed i.val v.val
      Move allows p' q' ∧ Move allows p' r' ∧
      (Join (ReflTransGen (Move allows)) q' r' → Join (ReflTransGen (Move allowed)) q r) := by
  obtain ⟨i,j,k,hij,hjk,hji,hik,ha,rfl⟩ := hq
  obtain ⟨i₂,j₂,k₂,hij₂,hjk₂,hji₂,hik₂,ha₂,rfl⟩ := hr
  by_cases hd : Disjoint ({i,j,k} : Finset I) ({i₂,j₂,k₂} : Finset I)
  · exact Or.inl (disjoint_steps_join allowed p hd ⟨hij,hjk,hji,hik,ha⟩
      ⟨hij₂,hjk₂,hji₂,hik₂,ha₂⟩)
  apply Or.inr
  let S : Finset I := {i,j,k,i₂,j₂,k₂}
  let i' : S := ⟨i, by simp [S]⟩
  let j' : S := ⟨j, by simp [S]⟩
  let k' : S := ⟨k, by simp [S]⟩
  let i₂' : S := ⟨i₂, by simp [S]⟩
  let j₂' : S := ⟨j₂, by simp [S]⟩
  let k₂' : S := ⟨k₂, by simp [S]⟩
  let p' : S → S.image p := fun x => ⟨p x.val, Finset.mem_image_of_mem p x.property⟩
  have hc : S.card ≤ 6 := by
    calc
      _ = [i,j,k,i₂,j₂,k₂].toFinset.card := by simp [S]
      _ ≤ _ := List.toFinset_card_le [i,j,k,i₂,j₂,k₂]
  have hc' : S.card ≤ 5 := by
    by_contra! hbig
    apply hd
    have hc6 : S.card = 6 := by omega
    let l : List I := [i,j,k] ++ [i₂,j₂,k₂]
    have hcard : (l.toFinset).card = l.length := by simpa [S,l] using hc6
    have hl : l.Nodup := (Multiset.toFinset_card_eq_card_iff_nodup (m := (l : Multiset I))).mp hcard
    have hdis : List.Disjoint [i,j,k] [i₂,j₂,k₂] := hl.disjoint
    refine Finset.disjoint_left.mpr fun x hx hx' => hdis (a := x) ?_ ?_
    · simpa only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] using hx
    · simpa only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] using hx'
  refine ⟨S,swap p' i' j',swap p' i₂' j₂',hc',
    ⟨i',j',k',hij,hjk,hji,hik,ha,rfl⟩,
    ⟨i₂',j₂',k₂',hij₂,hjk₂,hji₂,hik₂,ha₂,rfl⟩,?_⟩
  rintro ⟨z,hq,hr⟩
  let allowed' (i : S) (v : R) := allowed i.val v
  have swapval (a b : S) : (fun x => (swap p' a b x).val) =
      swap (fun x : S => p x.val) a b := by
    funext x
    unfold swap
    split_ifs <;> rfl
  refine ⟨extend S p (fun x => (z x).val), ?_, ?_⟩
  · have hl := lift_chain S allowed p
      (hq.lift (fun f x => (f x).val) (fun _ _ h => lift_rows (S.image p) allowed' h))
    rw [swapval, extend_swap, extend_original] at hl
    exact hl
  · have hl := lift_chain S allowed p
      (hr.lift (fun f x => (f x).val) (fun _ _ h => lift_rows (S.image p) allowed' h))
    rw [swapval, extend_swap, extend_original] at hl
    exact hl

/-- The order on the rows and columns, and nothing about their numeric labels,
determines the move relation. -/
theorem move_reindex {I' R' : Type*} [LinearOrder I'] [LinearOrder R']
    (ce : I ≃o I') (re : R ≃o R') {allowed : I → R → Prop}
    {p q : I → R} (h : Move allowed p q) :
    Move (fun i r => allowed (ce.symm i) (re.symm r))
      (fun i => re (p (ce.symm i))) (fun i => re (q (ce.symm i))) := by
  obtain ⟨i,j,k,hij,hjk,hji,hik,ha,rfl⟩ := h
  refine ⟨ce i,ce j,ce k,ce.strictMono hij,ce.strictMono hjk,?_,?_,?_,?_⟩
  · simpa using re.strictMono hji
  · simpa using re.strictMono hik
  · simpa using ha
  · funext x
    have e₁ : ce.symm x = i ↔ x = ce i := by
      constructor
      · intro h
        simpa using congrArg ce h
      · intro h
        simp [h]
    have e₂ : ce.symm x = j ↔ x = ce j := by
      constructor
      · intro h
        simpa using congrArg ce h
      · intro h
        simp [h]
    by_cases h₁ : x = ce i <;> by_cases h₂ : x = ce j <;> simp [swap,e₁,e₂,h₁,h₂,hij.ne.symm]

/-- The order conditions on allowed cells of a Young diagram. -/
def Young (allowed : I → R → Prop) : Prop :=
  ∀ ⦃i j x y⦄, i ≤ j → x ≤ y → allowed j x → allowed i y

def OnBoard (allowed : I → R → Prop) (p : I → R) : Prop :=
  ∀ i, allowed i (p i)

def WithFloors {n : ℕ} (f : Fin n → Fin n) (i x : Fin n) : Prop := f i ≤ x

/-- Precisely the statement tested by the external local-fork replay. -/
def SmallCertificate : Prop :=
  ∀ (n : ℕ), n ≤ 5 → ∀ (f : Fin n → Fin n), Monotone f →
    ∀ p q r : Fin n → Fin n, Function.Injective p → OnBoard (WithFloors f) p →
      Move (WithFloors f) p q → Move (WithFloors f) p r →
      Join (ReflTransGen (Move (WithFloors f))) q r

/-- On a finite Young board with a transversal, every column has a lowest allowed row. -/
theorem exists_floors {n : ℕ} {a : Fin n → Fin n → Prop} (hy : Young a)
    {p : Fin n → Fin n} (hp : OnBoard a p) :
    ∃ f : Fin n → Fin n, Monotone f ∧ a = WithFloors f := by
  classical
  let rows (i : Fin n) := Finset.univ.filter (a i)
  have he (i : Fin n) : (rows i).Nonempty :=
    ⟨p i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp i⟩⟩
  let f (i : Fin n) := (rows i).min' (he i)
  have hf (i : Fin n) : a i (f i) :=
    (Finset.mem_filter.mp (Finset.min'_mem _ (he i))).2
  have min_le (i x : Fin n) (hx : a i x) : f i ≤ x :=
    Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
  refine ⟨f, fun i j hij => min_le i (f j) (hy hij le_rfl (hf j)), ?_⟩
  funext i x
  exact propext ⟨min_le i x, fun hx => hy le_rfl hx (hf i)⟩

/-- Move chains are transported by any pair of row and column order isomorphisms. -/
theorem chain_reindex {I' R' : Type*} [LinearOrder I'] [LinearOrder R']
    (ce : I ≃o I') (re : R ≃o R') {allowed : I → R → Prop}
    {p q : I → R} (h : ReflTransGen (Move allowed) p q) :
    ReflTransGen (Move (fun i r => allowed (ce.symm i) (re.symm r)))
      (fun i => re (p (ce.symm i))) (fun i => re (q (ce.symm i))) :=
  h.lift (fun s i => re (s (ce.symm i))) (fun _ _ h' => move_reindex ce re h')

/-- The proof-bearing bridge from the replay's 0-based square board to a
finite restriction in arbitrary ordered row and column labels. -/
theorem finite_board_fork (cert : SmallCertificate) {n : ℕ} (hn : n ≤ 5)
    (ce : I ≃o Fin n) (re : R ≃o Fin n) {a : I → R → Prop}
    (hy : Young a) {p q r : I → R} (hp : Function.Injective p) (hpa : OnBoard a p)
    (hq : Move a p q) (hr : Move a p r) : Join (ReflTransGen (Move a)) q r := by
  let b (i x : Fin n) := a (ce.symm i) (re.symm x)
  let compress (s : I → R) (i : Fin n) := re (s (ce.symm i))
  have hby : Young b := fun _ _ _ _ h₁ h₂ h₃ => hy (ce.symm.monotone h₁) (re.symm.monotone h₂) h₃
  have hpb : OnBoard b (compress p) := by
    intro i
    simpa [compress,b] using hpa (ce.symm i)
  obtain ⟨f,hf,he⟩ := exists_floors hby hpb
  have hq' : Move b (compress p) (compress q) := move_reindex ce re hq
  have hr' : Move b (compress p) (compress r) := move_reindex ce re hr
  have hp' : Function.Injective (compress p) := re.injective.comp (hp.comp ce.symm.injective)
  have joined : Join (ReflTransGen (Move b)) (compress q) (compress r) := by
    rw [he] at hpb hq' hr' ⊢
    exact cert n hn f hf _ _ _ hp' hpb hq' hr'
  obtain ⟨z,hqz,hrz⟩ := joined
  refine ⟨fun i => re.symm (z (ce i)), ?_, ?_⟩
  · simpa [compress,b] using chain_reindex ce.symm re.symm hqz
  · simpa [compress,b] using chain_reindex ce.symm re.symm hrz

theorem local_confluence (cert : SmallCertificate) {a : I → R → Prop}
    (hy : Young a) {p q r : I → R} (hp : Function.Injective p) (hpa : OnBoard a p)
    (hq : Move a p q) (hr : Move a p r) : Join (ReflTransGen (Move a)) q r := by
  rcases fork_restrict_lift a p q r hq hr with hj | ⟨S,q',r',hc,hq',hr',lift⟩
  · exact hj
  apply lift
  let c := (S.orderIsoOfFin rfl).symm
  let d := ((S.image p).orderIsoOfFin (Finset.card_image_of_injective S hp)).symm
  apply finite_board_fork cert hc c d _ _ _ hq' hr'
  · intro i j x y hij hxy ha
    exact hy hij hxy ha
  · intro x y heq
    exact Subtype.ext (hp (congrArg Subtype.val heq))
  · intro i
    exact hpa i.val

theorem preserves_transversal {a : I → R → Prop} (hy : Young a)
    {p q : I → R} (hp : Function.Injective p) (hpa : OnBoard a p) (h : Move a p q) :
    Function.Injective q ∧ OnBoard a q := by
  obtain ⟨i,j,k,hij,hjk,hji,_,hallowed,rfl⟩ := h
  constructor
  · have eq : swap p i j = p ∘ Equiv.swap i j := by
      funext x
      simp only [swap, Function.comp_apply, Equiv.swap_apply_def]
      split_ifs <;> rfl
    rw [eq]
    exact hp.comp (Equiv.swap i j).injective
  · intro x
    unfold swap
    split_ifs with h₁ h₂
    · subst x
      exact hy (hij.le.trans hjk.le) le_rfl hallowed
    · subst x
      exact hy hjk.le hji.le hallowed
    · exact hpa x

section Termination

open Finset

def measure {n : ℕ} (p : Fin n → ℕ) : ℕ :=
  ∑ i, (n - i.val) * p i

theorem measure_decreases {n : ℕ} {allowed : Fin n → ℕ → Prop} {p q : Fin n → ℕ}
    (h : Move allowed p q) : measure q < measure p := by
  obtain ⟨i,j,k,hij,_,hji,_,_,rfl⟩ := h
  have hn : i ≠ j := hij.ne
  let W (a : Fin n) := n - a.val
  let A := (univ.erase i).erase j
  have decomp (f : Fin n → ℕ) :
      (∑ a, f a) = (∑ a ∈ A, f a) + f j + f i := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hn.symm, Finset.mem_univ _⟩),
      Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have heq : (∑ a ∈ A, W a * swap p i j a) = ∑ a ∈ A, W a * p a := by
    apply Finset.sum_congr rfl
    intro a ha
    simp [swap,(Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1,(Finset.mem_erase.mp ha).1]
  unfold measure
  change (∑ a, W a * swap p i j a) < ∑ a, W a * p a
  rw [decomp, decomp, heq]
  simp [swap, hn.symm]
  have hw : W j < W i := by
    have hi := i.isLt
    have hj := j.isLt
    have hij' : i.val < j.val := hij
    dsimp [W]
    omega
  have hi' : (W j : ℤ) < (W i : ℤ) := by exact_mod_cast hw
  have hp' : (p j : ℤ) < (p i : ℤ) := by exact_mod_cast hji
  have hpos : 0 < ((W i : ℤ)-(W j : ℤ))*((p i : ℤ)-(p j : ℤ)) :=
    mul_pos (sub_pos.mpr hi') (sub_pos.mpr hp')
  have key : (W j : ℤ)*(p i : ℤ)+(W i : ℤ)*(p j : ℤ) <
      (W j : ℤ)*(p j : ℤ)+(W i : ℤ)*(p i : ℤ) := by linarith
  have key' : W j*p i + W i*p j < W j*p j + W i*p i := by exact_mod_cast key
  omega

/-- There are no infinite sequences of forward rewrites. -/
theorem terminating {n : ℕ} (a : Fin n → ℕ → Prop) :
    WellFounded (fun p q => Move a q p) :=
  Subrelation.wf (fun h => measure_decreases h) (InvImage.wf measure Nat.lt_wfRel.wf)

def Terminal {n : ℕ} (a : Fin n → ℕ → Prop) (p : Fin n → ℕ) : Prop :=
  ∀ q, ¬ Move a p q

theorem terminal_exists {n : ℕ} (a : Fin n → ℕ → Prop) (p : Fin n → ℕ) :
    ∃ q, ReflTransGen (Move a) p q ∧ Terminal a q := by
  have aux : ∀ m : ℕ, ∀ p : Fin n → ℕ, measure p = m →
      ∃ q, ReflTransGen (Move a) p q ∧ Terminal a q := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro p hm
      by_cases h : Terminal a p
      · exact ⟨p, .refl, h⟩
      · unfold Terminal at h
        push Not at h
        obtain ⟨q,hq⟩ := h
        have hlt : measure q < m := hm ▸ measure_decreases hq
        obtain ⟨z,hqz,hzt⟩ := ih _ hlt q rfl
        exact ⟨z, hqz.head hq, hzt⟩
  exact aux _ p rfl

/-- Newman-style terminal uniqueness specialized to the exact finite replay
premise. The premise is external; no finite search is asserted as an axiom. -/
theorem terminal_unique_of_small_certificate (cert : SmallCertificate) {n : ℕ}
    {a : Fin n → ℕ → Prop} (hy : Young a) {p : Fin n → ℕ}
    (hp : Function.Injective p) (hpa : OnBoard a p) :
    ∃! z, ReflTransGen (Move a) p z ∧ Terminal a z := by
  have aux : ∀ m : ℕ, ∀ p : Fin n → ℕ, measure p = m →
      Function.Injective p → OnBoard a p →
      ∃! z, ReflTransGen (Move a) p z ∧ Terminal a z := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro p hm hp ha
      by_cases ht : Terminal a p
      · refine ⟨p,⟨.refl, ht⟩,?_⟩
        intro z hz
        rcases hz.1.cases_head with eq | ⟨q,hpq,_⟩
        · exact eq.symm
        · exact (ht q hpq).elim
      · obtain ⟨z₀,hz₀,ht₀⟩ := terminal_exists a p
        refine ⟨z₀,⟨hz₀,ht₀⟩,?_⟩
        intro z hz
        rcases hz₀.cases_head with h₀ | ⟨q,hpq,hqz₀⟩
        · exact (ht (h₀ ▸ ht₀)).elim
        rcases hz.1.cases_head with h₁ | ⟨r,hpr,hrz⟩
        · exact (ht (h₁ ▸ hz.2)).elim
        obtain ⟨w,hqw,hrw⟩ := local_confluence cert hy hp ha hpq hpr
        obtain ⟨s,hws,hs⟩ := terminal_exists a w
        obtain ⟨hiq,haq⟩ := preserves_transversal hy hp ha hpq
        obtain ⟨hir,har⟩ := preserves_transversal hy hp ha hpr
        have hq_lt : measure q < m := hm ▸ measure_decreases hpq
        have hr_lt : measure r < m := hm ▸ measure_decreases hpr
        obtain ⟨u,_,hu⟩ := ih _ hq_lt q rfl hiq haq
        obtain ⟨v,_,hv⟩ := ih _ hr_lt r rfl hir har
        exact (hv z ⟨hrz,hz.2⟩).trans
          ((hv s ⟨hrw.trans hws,hs⟩).symm.trans
            ((hu s ⟨hqw.trans hws,hs⟩).trans (hu z₀ ⟨hqz₀,ht₀⟩).symm))
  exact aux _ p rfl hp hpa

end Termination

#print axioms fork_restrict_lift
#print axioms measure_decreases
#print axioms terminating
#print axioms terminal_unique_of_small_certificate

end KiwiLean.Wave41_4
