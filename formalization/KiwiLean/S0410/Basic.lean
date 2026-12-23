module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Nat.Bitwise

@[expose] public section

namespace KiwiLean.S0410

open scoped BigOperators

def Exp (n q : ℕ) := {a : Fin n → ℕ // (∑ i, a i) = q}

instance (n q : ℕ) : Finite (Exp n q) := by
  classical
    let f (a : Exp n q) (j : Fin n) : Fin (q+1) :=
      ⟨a.val j, by
        have bound : a.val j ≤ ∑ i, a.val i :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        rw [a.property] at bound
        omega⟩
    exact Finite.of_injective f (fun _ _ h => Subtype.ext (funext (fun j =>
      congrArg Fin.val (congrFun h j))))

noncomputable instance (n q : ℕ) : Fintype (Exp n q) := Fintype.ofFinite _

def totalDegree {n : ℕ} (a : Fin n → ℕ) : ℕ := ∑ i, a i

def Divides {n : ℕ} (a b : Fin n → ℕ) : Prop := ∀ i, a i ≤ b i

noncomputable def divisorProfile {n : ℕ} (F : Finset (Fin n → ℕ)) (q : ℕ) : ℕ := by
  classical
    exact (Finset.univ.filter (fun b : Exp n q => ∃ a ∈ F, Divides b.val a)).card

def PureO {n : ℕ} (h : ℕ → ℕ) : Prop :=
  ∃ (d : ℕ) (F : Finset (Fin n → ℕ)), F.Nonempty ∧ (∀ a ∈ F, totalDegree a = d) ∧
    ∀ q, divisorProfile F q = h q

structure Triple where
  x : ℕ
  y : ℕ
  z : ℕ
  deriving DecidableEq

namespace Triple

def degree (a : Triple) : ℕ := a.x + a.y + a.z

def leq (a b : Triple) : Bool :=
  decide (a.x ≤ b.x ∧ a.y ≤ b.y ∧ a.z ≤ b.z)

def toFun (a : Triple) : Fin 3 → ℕ := ![a.x, a.y, a.z]

theorem toFun_degree (a : Triple) : totalDegree a.toFun = a.degree := by
  simp [totalDegree, toFun, Fin.sum_univ_three, Triple.degree, add_assoc]

theorem toFun_injective : Function.Injective toFun := by
  rintro ⟨x,y,z⟩ ⟨x',y',z'⟩ h
  have hx := congrFun h 0
  have hy := congrFun h 1
  have hz := congrFun h 2
  simp [toFun] at hx hy hz
  cases hx; cases hy; cases hz; rfl

def ofFun (a : Fin 3 → ℕ) : Triple := ⟨a 0, a 1, a 2⟩

theorem toFun_ofFun (a : Fin 3 → ℕ) : toFun (ofFun a) = a := by
  funext i
  fin_cases i <;> rfl

theorem ofFun_toFun (a : Triple) : ofFun (toFun a) = a := by
  rcases a with ⟨x,y,z⟩
  rfl

theorem ofFun_injective : Function.Injective ofFun := by
  intro a b h
  have h' := congrArg toFun h
  rwa [toFun_ofFun, toFun_ofFun] at h'

theorem ofFun_degree (a : Fin 3 → ℕ) : (ofFun a).degree = totalDegree a := by
  simp [ofFun, totalDegree, Triple.degree, Fin.sum_univ_three, add_assoc]

theorem degree_le_of_leq {a b : Triple} (h : a.leq b = true) : a.degree ≤ b.degree := by
  simp only [leq, decide_eq_true_eq] at h
  unfold Triple.degree
  omega

theorem divides_toFun_iff {a b : Triple} : Divides a.toFun b.toFun ↔ a.leq b = true := by
  constructor
  · intro h
    simp only [leq, decide_eq_true_eq]
    exact ⟨h 0, h 1, h 2⟩
  · intro h i
    have h' : a.x ≤ b.x ∧ a.y ≤ b.y ∧ a.z ≤ b.z := by simpa [leq] using h
    fin_cases i <;> simp [toFun] <;> omega

end Triple

def triples (d : ℕ) : List Triple :=
  (List.range (d+1)).flatMap (fun a =>
    (List.range (d-a+1)).map (fun b => ⟨a,b,d-a-b⟩))

theorem mem_triples {d : ℕ} {b : Triple} : b ∈ triples d ↔ b.degree = d := by
  simp only [triples, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨a,ha,c,hc,rfl⟩
    simp [Triple.degree]
    omega
  · intro h
    rcases b with ⟨x,y,z⟩
    have hx : x < d+1 := by simp [Triple.degree] at h; omega
    have hy : y < d-x+1 := by simp [Triple.degree] at h; omega
    refine ⟨x,hx,y,hy,?_⟩
    have hz : d-x-y = z := by simp [Triple.degree] at h; omega
    cases hz
    rfl

theorem nodup_triples (d : ℕ) : (triples d).Nodup := by
  rw [triples, List.nodup_flatMap]
  constructor
  · intro a ha
    apply List.Nodup.map (fun _ _ h => congrArg Triple.y h) List.nodup_range
  · apply List.Pairwise.imp (fun {a b} hab => ?_) List.nodup_range
    rw [Function.onFun, List.disjoint_left]
    intro t ht₁ ht₂
    simp only [List.mem_map, List.mem_range] at ht₁ ht₂
    rcases ht₁ with ⟨u, hu, rfl⟩
    rcases ht₂ with ⟨v, hv, heq⟩
    have hx := congrArg Triple.x heq
    simp at hx
    omega

def maskFrom (a : Triple) : List Triple → ℕ
  | [] => 0
  | b :: bs => Nat.bit (b.leq a) (maskFrom a bs)

def unionMasks (F : List Triple) (bs : List Triple) : ℕ :=
  match F with
  | [] => 0
  | a :: F' => maskFrom a bs ||| unionMasks F' bs

def popcount (w n : ℕ) : ℕ := (List.range w).countP (fun i => n.testBit i)

def listProfile (F : List Triple) (q : ℕ) : ℕ :=
  popcount (triples q).length (unionMasks F (triples q))

def quartetProfile (a b c d : Triple) (q : ℕ) : ℕ :=
  listProfile [a,b,c,d] q

theorem popcount_bit (w : ℕ) (b : Bool) (n : ℕ) :
    popcount (w+1) (Nat.bit b n) = b.toNat + popcount w n := by
  have hbit (i : ℕ) : (Nat.bit b n).testBit (i+1) = n.testBit i :=
    Nat.testBit_bit_succ i b n
  simp [popcount, List.range_succ_eq_map, List.countP_cons, List.countP_map,
    Function.comp_def, hbit]
  cases b <;> simp [add_comm]

theorem unionMasks_nil (F : List Triple) : unionMasks F [] = 0 := by
  induction F <;> simp [unionMasks, maskFrom, *]

theorem unionMasks_cons (F : List Triple) (b : Triple) (bs : List Triple) :
    unionMasks F (b :: bs) =
      Nat.bit (F.any (fun a => b.leq a)) (unionMasks F bs) := by
  induction F with
  | nil => rfl
  | cons a F ih =>
      simp only [unionMasks, maskFrom, ih, Nat.lor_bit, List.any_cons]

theorem popcount_unionMasks (F bs : List Triple) :
    popcount bs.length (unionMasks F bs) =
      bs.countP (fun b => F.any (fun a => b.leq a)) := by
  induction bs generalizing F with
  | nil => simp [popcount, unionMasks_nil]
  | cons b bs ih =>
      simp only [List.length_cons]
      rw [unionMasks_cons, popcount_bit, ih]
      cases h : F.any (fun a => b.leq a) <;>
        simp [h, add_comm]

theorem listProfile_eq_countP (F : List Triple) (q : ℕ) :
    listProfile F q = (triples q).countP (fun b => F.any (fun a => b.leq a)) := by
  exact popcount_unionMasks F (triples q)

theorem listProfile_eq_filter_length (F : List Triple) (q : ℕ) :
    listProfile F q = ((triples q).filter (fun b => F.any (fun a => b.leq a))).length := by
  rw [listProfile_eq_countP, List.countP_eq_length_filter]

theorem divisorProfile_map_toFun (F : List Triple) (q : ℕ) :
    divisorProfile (F.map Triple.toFun).toFinset q = listProfile F q := by
  classical
    rw [listProfile_eq_filter_length,
      ← List.toFinset_card_of_nodup ((nodup_triples q).filter _)]
    unfold divisorProfile
    apply Finset.card_bij (fun b _ => Triple.ofFun b.val)
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      rw [List.mem_toFinset, List.mem_filter]
      constructor
      · rw [mem_triples, Triple.ofFun_degree]
        exact b.property
      · rw [List.any_eq_true]
        rcases hb with ⟨a, ha, hdiv⟩
        rw [List.mem_toFinset, List.mem_map] at ha
        rcases ha with ⟨t, ht, rfl⟩
        refine ⟨t, ht, ?_⟩
        rw [← Triple.divides_toFun_iff]
        rwa [Triple.toFun_ofFun]
    · intro a ha b hb h
      apply Subtype.ext
      exact Triple.ofFun_injective h
    · intro b hb
      rw [List.mem_toFinset, List.mem_filter] at hb
      have hbdeg : b.degree = q := mem_triples.mp hb.1
      let e : Exp 3 q := ⟨b.toFun, by
        change totalDegree b.toFun = q
        rw [Triple.toFun_degree]
        exact hbdeg⟩
      refine ⟨e, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [List.any_eq_true] at hb
        rcases hb.2 with ⟨t, ht, hleq⟩
        refine ⟨t.toFun, ?_, ?_⟩
        · rw [List.mem_toFinset, List.mem_map]
          exact ⟨t, ht, rfl⟩
        · exact Triple.divides_toFun_iff.mpr hleq
      · exact Triple.ofFun_toFun b

theorem listProfile_eq_zero_of_degree_lt (F : List Triple) (q : ℕ)
    (h : ∀ a ∈ F, a.degree < q) : listProfile F q = 0 := by
  rw [listProfile_eq_countP, List.countP_eq_zero]
  intro b hb
  simp only [List.any_eq_true, not_exists]
  intro a ha
  rcases ha with ⟨ha, hle⟩
  have hbdeg := mem_triples.mp hb
  have hlt := h a ha
  have hle' := Triple.degree_le_of_leq hle
  omega

end KiwiLean.S0410
