module

public import KiwiLean.Wave16_2Transitive
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic

/-! Block arguments for the bulk overlap regime of three prefix reversals. -/

@[expose] public section
namespace KiwiLean.Wave16_2

open Equiv Set MulAction
open scoped Pointwise

/-- A partition respected by every permutation in the subgroup. -/
def InvariantPartition {X : Type*} (G : Subgroup (Perm X)) (r : Setoid X) : Prop :=
  ∀ g ∈ G, ∀ x y, r.r x y → r.r (g x) (g y)

private theorem partition_apply_iff {X : Type*} {G : Subgroup (Perm X)} {r : Setoid X}
    (hr : InvariantPartition G r) {g : Perm X} (hg : g ∈ G) (x y : X) :
    r.r (g x) (g y) ↔ r.r x y := by
  refine ⟨fun h => ?_, hr g hg x y⟩
  simpa using hr g⁻¹ (G.inv_mem hg) (g x) (g y) h

private def part {X : Type*} (r : Setoid X) (x : X) : Set X := {y | r.r x y}

private theorem part_image {X : Type*} {G : Subgroup (Perm X)} {r : Setoid X}
    (hr : InvariantPartition G r) {g : Perm X} (hg : g ∈ G) (x : X) :
    g '' part r x = part r (g x) := by
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact hr g hg x z hz
  · intro hy
    refine ⟨g⁻¹ y, (partition_apply_iff hr hg x (g⁻¹ y)).mp ?_, by simp⟩
    change r.r (g x) y at hy
    simpa using hy

private theorem part_eq_of_rel {X : Type*} (r : Setoid X) {x y : X} (h : r.r x y) :
    part r x = part r y := by
  ext z
  exact ⟨fun hz => r.trans (r.symm h) hz, fun hz => r.trans h hz⟩

private theorem part_block {X : Type*} {G : Subgroup (Perm X)} {r : Setoid X}
    (hr : InvariantPartition G r) (x : X) : IsBlock G (part r x) := by
  rw [isBlock_iff_smul_eq_smul_of_nonempty]
  intro g h hi
  have hg : g • part r x = part r (g • x) := part_image hr g.property x
  have hh : h • part r x = part r (h • x) := part_image hr h.property x
  rw [hg,hh] at hi ⊢
  obtain ⟨y,hy,hyp⟩ := hi
  exact part_eq_of_rel r (r.trans hy (r.symm hyp))

/-- Ruling out every nontrivial invariant equivalence relation proves primitivity. -/
theorem preprimitive_of_partition_rigidity {X : Type*} (G : Subgroup (Perm X))
    (ht : IsPretransitive G X)
    (H : ∀ r : Setoid X, InvariantPartition G r →
      (∀ x y, r.r x y → x = y) ∨ (∀ x y, r.r x y)) : IsPreprimitive G X := by
  refine { toIsPretransitive := ht, isTrivialBlock_of_isBlock := ?_ }
  intro B hB
  rcases B.eq_empty_or_nonempty with rfl | ⟨b,hb⟩
  · exact Or.inl subsingleton_empty
  let r : Setoid X := {
    r := fun x y => ∃ g : G, x ∈ g • B ∧ y ∈ g • B
    iseqv := {
      refl := fun x => by
        obtain ⟨g,hg⟩ := ht.exists_smul_eq b x
        have hmem : x ∈ g • B := hg ▸ Set.smul_mem_smul_set hb
        exact ⟨g,hmem,hmem⟩
      symm := fun ⟨g,hx,hy⟩ => ⟨g,hy,hx⟩
      trans := fun ⟨g,hx,hy⟩ ⟨h,hy',hz⟩ => by
        have he := (isBlock_iff_smul_eq_smul_of_nonempty.mp hB) ⟨_,hy,hy'⟩
        exact ⟨g,hx,he.symm ▸ hz⟩
    }
  }
  have hr : InvariantPartition G r := by
    rintro g hg x y ⟨p,hx,hy⟩
    refine ⟨(⟨g,hg⟩ : G) * p, ?_, ?_⟩
    · rw [mul_smul]
      exact Set.smul_mem_smul_set hx
    · rw [mul_smul]
      exact Set.smul_mem_smul_set hy
  rcases H r hr with hd | hall
  · exact Or.inl fun x hx y hy => hd x y ⟨1,(one_smul G B).symm ▸ hx,(one_smul G B).symm ▸ hy⟩
  · right
    ext x
    obtain ⟨g,hb',hx⟩ := hall b x
    have h : g • B = B := hB.smul_eq_of_nonempty ⟨_,hb',hb⟩
    simpa [h] using hx

/-- A set is saturated when it contains every class it meets. -/
def PartitionSaturated {X : Type*} (r : Setoid X) (S : Set X) : Prop :=
  ∀ x ∈ S, ∀ y, r.r x y → y ∈ S

private theorem saturated_diff {X : Type*} {r : Setoid X} {S T : Set X}
    (hS : PartitionSaturated r S) (hT : PartitionSaturated r T) :
    PartitionSaturated r (S \ T) := by
  intro x hx y hxy
  exact ⟨hS x hx.1 y hxy, fun hy => hx.2 (hT y hy x (r.symm hxy))⟩

private theorem saturated_image {X : Type*} {G : Subgroup (Perm X)} {r : Setoid X}
    (hr : InvariantPartition G r) {g : Perm X} (hg : g ∈ G) {S : Set X}
    (hS : PartitionSaturated r S) : PartitionSaturated r (g '' S) := by
  rintro _ ⟨a,ha,rfl⟩ y hxy
  refine ⟨g⁻¹ y, hS a ha _ ((partition_apply_iff hr hg a (g⁻¹ y)).mp ?_), by simp⟩
  simpa using hxy

private theorem discrete_of_saturated_small {X : Type*} [Fintype X]
    {G : Subgroup (Perm X)} (ht : IsPretransitive G X) {r : Setoid X}
    (hr : InvariantPartition G r) {S : Set X} (hS : PartitionSaturated r S)
    (hs : S.Nonempty) (hc : S.ncard ≤ 2) (hodd : 2 ∣ Nat.card X → False) :
    ∀ x y, r.r x y → x = y := by
  obtain ⟨u,hu⟩ := hs
  have hsub : part r u ⊆ S := fun y hy => hS u hu y hy
  have hpart : (part r u).Subsingleton := by
    by_contra h
    have hg := Set.ncard_le_ncard hsub
    have hl : 1 < (part r u).ncard := lt_of_not_ge fun he => h (Set.ncard_le_one_iff_subsingleton.mp he)
    have he : (part r u).ncard = 2 := by omega
    apply hodd
    have := (part_block hr u).ncard_dvd_card ⟨u,r.refl u⟩
    rwa [he] at this
  intro x y hxy
  obtain ⟨g,hg⟩ := ht.exists_smul_eq x u
  have h1 : r.r u (g • y) := by
    rw [← hg]
    exact hr g g.property x y hxy
  have h2 : g • y = u := hpart h1 (r.refl u)
  exact (MulAction.injective g) (hg.trans h2.symm)


private theorem backward_product_val {n m : ℕ} (hm : m ≤ n) (x : Fin n) :
    (((rev n n * rev n m)⁻¹) x).val =
      if n-m ≤ x.val then x.val-(n-m) else n-1-x.val := by
  let P := rev n n * rev n m
  change (P⁻¹ x).val = _
  have h := forward_product_val hm (P⁻¹ x)
  change (P (P⁻¹ x)).val = _ at h
  rw [show P (P⁻¹ x) = x from P.apply_symm_apply x] at h
  by_cases hd : (P⁻¹ x).val < m
  · rw [ite_eq_left hd] at h
    rw [ite_eq_left (show n-m ≤ x.val by omega)]
    omega
  · rw [ite_eq_right hd] at h
    rw [ite_eq_right (show ¬ n-m ≤ x.val by omega)]
    have hb := (P⁻¹ x).isLt
    omega

/-- Lei–Zhao–Zhu–Wu's overlap commutator written with zero-indexed positions
and right-to-left permutation composition. -/
theorem bulk_comm_val {n m k : ℕ} (hm : m < n) (hk : k < m) (hbulk : n ≤ m+k)
    (x : Fin n) :
    (comm n m k x).val =
      if x.val < (n-m)+(n-k) then (x.val+2*(n-m)) % ((n-m)+(n-k)) else x.val := by
  have h := x.isLt
  have hmod : x.val < (n-m)+(n-k) →
      (x.val+2*(n-m))%((n-m)+(n-k)) =
        if x.val+2*(n-m)<(n-m)+(n-k) then x.val+2*(n-m)
        else x.val+2*(n-m)-((n-m)+(n-k)) := by
    intro hx
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega : (n-m)+(n-k)≤x.val+2*(n-m))]
      exact Nat.mod_eq_of_lt (by omega)
  let P := rev n n * rev n m
  let Q := rev n n * rev n k
  have hp (i : Fin n) :
    (P i).val = if i.val < m then i.val+(n-m) else n-1-i.val :=
    forward_product_val hm.le i
  have hq (i : Fin n) :
    (Q i).val = if i.val < k then i.val+(n-k) else n-1-i.val :=
    forward_product_val (hk.trans hm).le i
  have hp' (i : Fin n) :
    (P⁻¹ i).val = if n-m ≤ i.val then i.val-(n-m) else n-1-i.val :=
    backward_product_val hm.le i
  have hq' (i : Fin n) :
    (Q⁻¹ i).val = if n-k ≤ i.val then i.val-(n-k) else n-1-i.val :=
    backward_product_val (hk.trans hm).le i
  change (P (Q (P⁻¹ (Q⁻¹ x)))).val = _
  by_cases hx : x.val < (n-m)+(n-k)
  · rw [ite_eq_left hx, hmod hx]
    simp only [hp,hq,hp',hq']
    split_ifs <;> omega
  · rw [ite_eq_right hx]
    simp only [hp,hq,hp',hq']
    split_ifs <;> omega


private theorem shift_pow_val {n s d : ℕ} (g : Perm (Fin n))
    (hg : ∀ x : Fin n, (g x).val = if x.val < s then (x.val+d)%s else x.val)
    (e : ℕ) (x : Fin n) :
    ((g^e) x).val = if x.val < s then (x.val+d*e)%s else x.val := by
  induction e with
  | zero =>
    by_cases hx : x.val < s
    · simp [hx, Nat.mod_eq_of_lt hx]
    · simp [hx]
  | succ e ih =>
    rw [pow_succ', Perm.mul_apply, hg, ih]
    by_cases hx : x.val < s
    · simp only [ite_eq_left hx, ite_eq_left (Nat.mod_lt _ (by omega : 0 < s)),
        Nat.mod_add_mod, Nat.mul_succ, Nat.add_assoc]
    · simp [hx]

private theorem coprime_exists_mul_mod_one {a s : ℕ} (h : Nat.Coprime a s)
    (hs : 1 < s) : ∃ e : ℕ, (a*e)%s = 1 := by
  let e := ((a:ZMod s)⁻¹).val
  refine ⟨e, ?_⟩
  have hval := congrArg ZMod.val (ZMod.mul_val_inv h)
  rw [← Nat.cast_mul, ZMod.val_natCast, show (1:ZMod s) = ((1:ℕ):ZMod s) by simp,
    ZMod.val_natCast_of_lt hs] at hval
  exact hval

/-- The bulk commutator generates the cyclic unit shift when the overlap
support has odd size. -/
theorem exists_bulk_shift_one {n m k : ℕ} (hm : m < n) (hk : k < m) (hbulk : n ≤ m+k)
    (hcop : Nat.Coprime (n-m) (n-k)) (hodd : Odd ((n-m)+(n-k))) :
    ∃ U ∈ group n m k, ∀ x : Fin n,
      (U x).val = if x.val < (n-m)+(n-k) then (x.val+1)%((n-m)+(n-k)) else x.val := by
  let s := (n-m)+(n-k)
  have hcs : Nat.Coprime (n-m) s := by
    simpa only [s, add_comm (n-m), Nat.coprime_add_self_right] using hcop
  have hs : 1 < s := by dsimp [s]; omega
  obtain ⟨e,he⟩ := coprime_exists_mul_mod_one (hodd.coprime_two_left.mul_left hcs) hs
  refine ⟨(comm n m k)^e, (group n m k).pow_mem (comm_mem n m k) e, fun x => ?_⟩
  rw [shift_pow_val (comm n m k) (bulk_comm_val hm hk hbulk) e x]
  change (if x.val < s then (x.val+2*(n-m)*e)%s else x.val) = _
  rw [← Nat.add_mod_mod x.val, he]

/-- On an even-sized bulk support with coprime gaps, the same argument
gives the two-track cyclic shift by two. -/
theorem exists_bulk_shift_two {n m k : ℕ} (hm : m < n) (hk : k < m) (hbulk : n ≤ m+k)
    (hcop : Nat.Coprime (n-m) (n-k)) (heven : Even ((n-m)+(n-k))) :
    ∃ U ∈ group n m k, ∀ x : Fin n,
      (U x).val = if x.val < (n-m)+(n-k) then (x.val+2)%((n-m)+(n-k)) else x.val := by
  let s := (n-m)+(n-k)
  obtain ⟨l,hl⟩ := heven
  have hl2 : s = 2*l := by change s = l+l at hl; omega
  have hcs : Nat.Coprime (n-m) s := by
    simpa only [s, add_comm (n-m), Nat.coprime_add_self_right] using hcop
  have hcl := hcs.of_dvd_right (show l ∣ s from ⟨2,by omega⟩)
  have hl1 : 1 < l := by dsimp [s] at hl2; omega
  obtain ⟨e,he⟩ := coprime_exists_mul_mod_one hcl hl1
  refine ⟨(comm n m k)^e, (group n m k).pow_mem (comm_mem n m k) e, fun x => ?_⟩
  rw [shift_pow_val (comm n m k) (bulk_comm_val hm hk hbulk) e x]
  change (if x.val < s then (x.val+2*(n-m)*e)%s else x.val) = _
  have hw : (2*(n-m)*e)%s = 2 := by
    rw [hl2, Nat.mul_assoc, Nat.mul_mod_mul_left, he, Nat.mul_one]
  rw [← Nat.add_mod_mod x.val, hw]

#print axioms bulk_comm_val
#print axioms exists_bulk_shift_one


private def initialSegment {n : ℕ} (s : ℕ) : Set (Fin n) := {x | x.val < s}

private theorem prefix_diff_forward {n a s : ℕ} {P : Perm (Fin n)} (has : a ≤ s) (hs : s ≤ n)
    (hP : ∀ x : Fin n, (P x).val = if x.val < n-a then x.val+a else n-1-x.val) :
    initialSegment s \ (P '' initialSegment s) = initialSegment (min a (n-s)) := by
  ext z
  have hzn := z.isLt
  change (z.val < s ∧ z ∉ P '' initialSegment s) ↔ z.val < min a (n-s)
  constructor
  · rintro ⟨hz, hnot⟩
    by_contra! h
    apply hnot
    by_cases ha : a ≤ z.val
    · let y : Fin n := ⟨z.val-a, by omega⟩
      refine ⟨y, show y.val < s by dsimp [y]; omega, Fin.ext ?_⟩
      rw [hP, ite_eq_left (show y.val < n-a by dsimp [y]; omega)]
      dsimp [y]
      omega
    · let y : Fin n := ⟨n-1-z.val, by omega⟩
      refine ⟨y, show y.val < s by dsimp [y]; omega, Fin.ext ?_⟩
      rw [hP, ite_eq_right (show ¬y.val < n-a by dsimp [y]; omega)]
      dsimp [y]
      omega
  · intro hz
    have hza : z.val < a := (Nat.lt_min.mp hz).1
    have hzt : z.val < n-s := (Nat.lt_min.mp hz).2
    refine ⟨by omega, ?_⟩
    rintro ⟨y,hy,he⟩
    change y.val < s at hy
    have hh := congrArg Fin.val he
    rw [hP] at hh
    split_ifs at hh <;> omega

private theorem prefix_diff_shift {n s d h : ℕ} {U : Perm (Fin n)}
    (hd : d ≤ h) (hs : h+d ≤ s)
    (hU : ∀ x : Fin n, (U x).val = if x.val < s then (x.val+d)%s else x.val) :
    initialSegment h \ (U '' initialSegment h) = initialSegment d := by
  ext z
  have hzn := z.isLt
  change (z.val < h ∧ z ∉ U '' initialSegment h) ↔ z.val < d
  constructor
  · rintro ⟨hz,hnot⟩
    by_contra! hnotd
    apply hnot
    let y : Fin n := ⟨z.val-d, by omega⟩
    refine ⟨y, show y.val < h by dsimp [y]; omega, Fin.ext ?_⟩
    rw [hU, ite_eq_left (show y.val < s by dsimp [y]; omega),
      Nat.mod_eq_of_lt (show y.val+d < s by dsimp [y]; omega)]
    dsimp [y]
    omega
  · intro hz
    refine ⟨by omega, ?_⟩
    rintro ⟨y,hy,he⟩
    change y.val < h at hy
    have hh := congrArg Fin.val he
    rw [hU, ite_eq_left (show y.val < s by omega),
      Nat.mod_eq_of_lt (show y.val+d < s by omega)] at hh
    omega

private theorem exists_shift_pow {n s d : ℕ} {U : Perm (Fin n)}
    (hU : ∀ x : Fin n, (U x).val = if x.val < s then (x.val+d)%s else x.val)
    {x y : Fin n} (hx : x ∈ initialSegment s) (hy : y ∈ initialSegment s) (hd : d ∣ s+y.val-x.val) :
    ∃ e : ℕ, (U^e) x = y := by
  change x.val < s at hx
  change y.val < s at hy
  obtain ⟨e,he⟩ := hd
  refine ⟨e, Fin.ext ?_⟩
  rw [shift_pow_val U hU, ite_eq_left hx, ← he,
    show x.val+(s+y.val-x.val) = s+y.val by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hy]

private theorem shift_pow_fixes_tail {n s d : ℕ} {U : Perm (Fin n)}
    (hU : ∀ x : Fin n, (U x).val = if x.val < s then (x.val+d)%s else x.val)
    (e : ℕ) {x : Fin n} (hx : x ∉ initialSegment s) : (U^e) x = x := by
  change ¬ x.val < s at hx
  exact Fin.ext (by rw [shift_pow_val U hU, ite_eq_right hx])

private theorem invariant_union_eq_univ {X : Type*} {P Q : Perm X}
    (ht : IsPretransitive (Subgroup.closure ({P,Q} : Set (Perm X))) X)
    {C : Set X} (hC : C.Nonempty) (hP : P '' C = C) (hQ : Q '' C = C) :
    C = univ := by
  have hle : Subgroup.closure ({P,Q} : Set (Perm X)) ≤ stabilizer (Perm X) C := by
    apply (Subgroup.closure_le _).mpr
    intro g hg
    rcases (by simpa only [mem_insert_iff, mem_singleton_iff] using hg : g=P ∨ g=Q) with rfl|rfl
    · exact hP
    · exact hQ
  obtain ⟨x,hx⟩ := hC
  apply eq_univ_of_forall
  intro y
  obtain ⟨g,hg⟩ := ht.exists_smul_eq x y
  have hi : (g.val : Perm X) '' C = C := hle g.property
  rw [← hi]
  exact ⟨x,hx,hg⟩

private theorem all_rel_of_part_univ {X : Type*} (r : Setoid X) {x : X}
    (hC : part r x = univ) : ∀ a b, r.r a b := by
  have hall (z : X) : r.r x z := by
    change z ∈ part r x
    rw [hC]
    trivial
  exact fun a b => r.trans (r.symm (hall a)) (hall b)

private theorem discrete_of_saturated_singleton {X : Type*} {G : Subgroup (Perm X)}
    (ht : IsPretransitive G X) {r : Setoid X} (hr : InvariantPartition G r) {u : X}
    (hs : PartitionSaturated r {u}) : ∀ x y, r.r x y → x = y := by
  intro x y hxy
  obtain ⟨g,hg⟩ := ht.exists_smul_eq x u
  have hy : g • y = u := by
    apply mem_singleton_iff.mp
    refine hs u (mem_singleton _) _ ?_
    rw [← hg]
    exact hr g g.property x y hxy
  exact (MulAction.injective g) (hg.trans hy.symm)

/-- The one-track block argument in the bulk. -/
theorem bulk_primitive_odd_support {n m k : ℕ} (hm : m < n) (hk : k < m)
    (hbulk : n < m+k) (hcop : Nat.Coprime (n-m) (n-k)) (hsOdd : Odd ((n-m)+(n-k))) :
    IsPreprimitive (group n m k) (Fin n) := by
  let G := group n m k
  let a := n-m
  let s := (n-m)+(n-k)
  let P := rev n n * rev n m
  let Q := rev n n * rev n k
  let z₀ : Fin n := ⟨0,by omega⟩
  let h := min a (n-s)
  have ha : 1 ≤ a := by dsimp [a]; omega
  have hs : s < n := by dsimp [s]; omega
  have hh : 1 ≤ h := by dsimp [h]; omega
  have hhs : h+1 ≤ s := by dsimp [h,a,s]; omega
  have ht := bulk_pretransitive hm (hk.trans hm) hbulk.le hcop
  have htK : IsPretransitive (Subgroup.closure ({P,Q} : Set (Perm (Fin n)))) (Fin n) :=
    bulk_pair_pretransitive hm (hk.trans hm) hbulk.le hcop
  obtain ⟨U,hg,hU⟩ := exists_bulk_shift_one hm hk hbulk.le hcop hsOdd
  have hp : P ∈ G := G.mul_mem (revN_mem n m k) (revM_mem n m k)
  have hq : Q ∈ G := G.mul_mem (revN_mem n m k) (revK_mem n m k)
  have hp0 : P z₀ ∈ initialSegment s := by
    change ((rev n n * rev n m) z₀).val < s
    rw [forward_product_val hm.le, ite_eq_left (show z₀.val < m by dsimp [z₀]; omega)]
    dsimp [s,z₀]
    omega
  have hq0 : Q z₀ ∈ initialSegment s := by
    change ((rev n n * rev n k) z₀).val < s
    rw [forward_product_val (hk.trans hm).le]
    by_cases hk0 : 0 < k
    · rw [ite_eq_left (show z₀.val < k from hk0)]
      dsimp [s,z₀]
      omega
    · omega
  apply preprimitive_of_partition_rigidity G ht
  intro r hr
  by_cases hall : ∀ x y, r.r x y
  · exact Or.inr hall
  · left
    have hSat : PartitionSaturated r (initialSegment s) := by
      intro x hx y hxy
      by_contra hy
      apply hall
      have hin (z : Fin n) (hz : z ∈ initialSegment s) : r.r y z := by
        obtain ⟨e,he⟩ := exists_shift_pow hU hx hz (one_dvd _)
        have hr' := hr (U^e) (G.pow_mem hg e) y x (r.symm hxy)
        rw [shift_pow_fixes_tail hU e hy, he] at hr'
        exact hr'
      have hz₀ : z₀ ∈ initialSegment s := by change 0 < s; dsimp [s]; omega
      have hPr : r.r (P y) y := r.trans (hr P hp y z₀ (hin z₀ hz₀)) (r.symm (hin _ hp0))
      have hQr : r.r (Q y) y := r.trans (hr Q hq y z₀ (hin z₀ hz₀)) (r.symm (hin _ hq0))
      apply all_rel_of_part_univ r
      exact invariant_union_eq_univ htK ⟨y,r.refl y⟩
        ((part_image hr hp y).trans (part_eq_of_rel r hPr))
        ((part_image hr hq y).trans (part_eq_of_rel r hQr))
    have he : initialSegment s \ (P '' initialSegment s) = initialSegment h := by
      apply prefix_diff_forward (show a ≤ s by dsimp [a,s]; omega) hs.le
      intro x
      change ((rev n n * rev n m) x).val = _
      simpa only [a, show n-(n-m)=m by omega] using forward_product_val hm.le x
    have hmid : PartitionSaturated r (initialSegment h) := by
      rw [← he]
      exact saturated_diff hSat (saturated_image hr hp hSat)
    have hcut := saturated_diff hmid (saturated_image hr hg hmid)
    rw [prefix_diff_shift hh hhs hU, show (initialSegment 1 : Set (Fin n)) = {z₀} by
      ext x
      change x.val < 1 ↔ x = z₀
      exact ⟨fun hx => Fin.ext (by dsimp [z₀]; omega), fun hx => by subst x; dsimp [z₀]; omega⟩] at hcut
    exact discrete_of_saturated_singleton ht hr hcut

#print axioms bulk_primitive_odd_support


private theorem rel_track_of_tail {n s : ℕ} {G : Subgroup (Perm (Fin n))} {r : Setoid (Fin n)}
    (hr : InvariantPartition G r) {U : Perm (Fin n)} (hg : U ∈ G)
    (hU : ∀ x : Fin n, (U x).val = if x.val < s then (x.val+2)%s else x.val)
    (hs : Even s) {x y z : Fin n} (hx : x ∈ initialSegment s) (hy : y ∉ initialSegment s)
    (hz : z ∈ initialSegment s) (hpar : x.val%2 = z.val%2) (hxy : r.r y x) :
    r.r y z := by
  have hh : 2 ∣ s+z.val-x.val := by
    change x.val < s at hx
    obtain ⟨l,hl⟩ := hs
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  obtain ⟨e,he⟩ := exists_shift_pow hU hx hz hh
  have h := hr (U^e) (G.pow_mem hg e) y x hxy
  rwa [shift_pow_fixes_tail hU e hy, he] at h

private theorem disjoint_parts_if_not_rel {X : Type*} (r : Setoid X) {x y : X}
    (h : ¬ r.r x y) : Disjoint (part r x) (part r y) := by
  refine Set.disjoint_left.mpr fun z hx hy => ?_
  exact h (r.trans hx (r.symm hy))

/-- The actual two-track bulk block argument for odd total size and odd gaps. -/
theorem bulk_primitive_two_tracks {n m k : ℕ} (hk2 : 2 ≤ k) (hm : m < n) (hk : k < m)
    (htail : (n-m)+(n-k)+3 ≤ n) (hcop : Nat.Coprime (n-m) (n-k))
    (ha3 : 3 ≤ n-m) (haOdd : Odd (n-m)) (hbOdd : Odd (n-k)) (hnOdd : Odd n) :
    IsPreprimitive (group n m k) (Fin n) := by
  let G := group n m k
  let a := n-m
  let b := n-k
  let s := a+b
  let h := min a (n-s)
  have hbulk : n ≤ m+k := by omega
  have hs : s+3 ≤ n := htail
  have haOdd' : a%2 = 1 := Nat.odd_iff.mp haOdd
  have hbOdd' : b%2 = 1 := Nat.odd_iff.mp hbOdd
  have hsEven : Even s := haOdd.add_odd hbOdd
  have hnOdd' : n%2 = 1 := Nat.odd_iff.mp hnOdd
  have hab : a < b := by dsimp [a,b]; omega
  have ha : 3 ≤ a := ha3
  have ham : a<m := by dsimp [a,b,s] at *; omega
  have hh : 2 ≤ h := by dsimp [h]; omega
  have hhs : h+2 ≤ s := by dsimp [h,s]; omega
  let z₀ : Fin n := ⟨0,by omega⟩
  let z₁ : Fin n := ⟨1,by omega⟩
  have hz₀ : z₀ ∈ initialSegment s := by change 0<s; dsimp [s]; omega
  have hz₁ : z₁ ∈ initialSegment s := by change 1<s; dsimp [s]; omega
  let P := rev n n * rev n m
  let Q := rev n n * rev n k
  have hp : P ∈ G := G.mul_mem (revN_mem n m k) (revM_mem n m k)
  have hq : Q ∈ G := G.mul_mem (revN_mem n m k) (revK_mem n m k)
  have hP (x : Fin n) : (P x).val = if x.val < m then x.val+a else n-1-x.val :=
    forward_product_val hm.le x
  have hQ (x : Fin n) : (Q x).val = if x.val < k then x.val+b else n-1-x.val :=
    forward_product_val (hk.trans hm).le x
  have hp₀ : (P z₀).val = a := by rw [hP, ite_eq_left (show z₀.val<m by dsimp [z₀]; omega)]; dsimp [z₀]; omega
  have hp₁ : (P z₁).val = a+1 := by
    rw [hP, ite_eq_left (show z₁.val<m by dsimp [z₁]; omega)]
    dsimp [z₁]
    omega
  have hq₀ : (Q z₀).val = b := by rw [hQ, ite_eq_left (show z₀.val<k by dsimp [z₀]; omega)]; dsimp [z₀]; omega
  have hq₁ : (Q z₁).val = b+1 := by
    rw [hQ, ite_eq_left (show z₁.val<k by dsimp [z₁]; omega)]
    dsimp [z₁]
    omega
  have hpp₀ : (P (P z₀)).val = 2*a := by
    rw [hP, hp₀, ite_eq_left ham]
    omega
  have ht := bulk_pretransitive hm (hk.trans hm) hbulk hcop
  have htK : IsPretransitive (Subgroup.closure ({P,Q} : Set (Perm (Fin n)))) (Fin n) :=
    bulk_pair_pretransitive hm (hk.trans hm) hbulk hcop
  obtain ⟨U,hUmem,hU⟩ := exists_bulk_shift_two hm hk hbulk hcop hsEven
  apply preprimitive_of_partition_rigidity G ht
  intro r hr
  by_cases hall : ∀ x y, r.r x y
  · exact Or.inr hall
  · left
    have relTrack {x y z : Fin n} (hx : x ∈ initialSegment s) (hy : y ∉ initialSegment s)
        (hz : z ∈ initialSegment s) (hpar : x.val%2 = z.val%2) (hxy : r.r y x) :
        r.r y z := rel_track_of_tail hr hUmem hU hsEven hx hy hz hpar hxy
    have allEven (hE : ∀ z ∈ initialSegment s, z.val%2 = 0 → r.r z₀ z) : ∀ x y, r.r x y := by
      let C := part r z₀
      let D := part r (P z₀)
      let w : Fin n := ⟨s+1-a,by omega⟩
      have hw : w ∈ initialSegment s := by change s+1-a < s; omega
      have hwEven : w.val%2 = 0 := by change (s+1-a)%2=0; omega
      have hPw : (P w).val = s+1 := by
        have hwm : w.val < m := by
          change s+1-a < m
          dsimp [a,b,s] at *
          omega
        rw [hP, ite_eq_left hwm]
        dsimp [w]
        omega
      have hOddClass (z) (hz : z ∈ initialSegment s) (hzo : z.val%2=1) : r.r (P z₀) z := by
        have hf : r.r (P z₀) (P w) := hr P hp _ _ (hE w hw hwEven)
        have hPx : P z₀ ∈ initialSegment s := by change (P z₀).val<s; omega
        have hPy : P w ∉ initialSegment s := by change ¬(P w).val<s; omega
        have hpar : (P z₀).val%2 = z.val%2 := by omega
        exact r.trans hf (relTrack hPx hPy hz hpar (r.symm hf))
      have hPC : P '' C = D := part_image hr hp z₀
      have hPD : P '' D = C := by
        rw [show D = part r (P z₀) from rfl, part_image hr hp]
        apply (part_eq_of_rel r _).symm
        apply hE
        · change (P (P z₀)).val < s; omega
        · omega
      have hQC : Q '' C = D := by
        rw [show C = part r z₀ from rfl, part_image hr hq]
        apply (part_eq_of_rel r _).symm
        apply hOddClass
        · change (Q z₀).val<s; omega
        · omega
      have hQD : Q '' D = C := by
        have hD1 : D = part r z₁ := part_eq_of_rel r (hOddClass z₁ hz₁ rfl)
        rw [hD1, part_image hr hq]
        apply (part_eq_of_rel r _).symm
        apply hE
        · change (Q z₁).val<s; omega
        · omega
      have hUnion : C ∪ D = univ := invariant_union_eq_univ htK
        ⟨z₀, Or.inl (r.refl z₀)⟩ (by rw [image_union,hPC,hPD,union_comm])
        (by rw [image_union,hQC,hQD,union_comm])
      by_cases he : r.r z₀ (P z₀)
      · apply all_rel_of_part_univ r (x:=z₀)
        have heq : C = D := part_eq_of_rel r he
        rw [← heq, union_self] at hUnion
        exact hUnion
      · have hdis : Disjoint C D := disjoint_parts_if_not_rel r he
        have hDC : D.ncard = C.ncard := by
          rw [← hPC, Set.ncard_image_of_injective _ P.injective]
        have hc : n = C.ncard+D.ncard := by
          rw [← Set.ncard_union_eq hdis, hUnion, Set.ncard_univ, Nat.card_eq_fintype_card,
            Fintype.card_fin]
        rw [hDC] at hc
        omega
    have hSat : PartitionSaturated r (initialSegment s) := by
      intro x hx y hxy
      by_contra hy
      apply hall
      by_cases hxpar : x.val%2=0
      · apply allEven
        intro z hz hze
        exact r.trans (r.symm (relTrack hx hy hz₀ (by simpa [z₀]) (r.symm hxy)))
          (relTrack hx hy hz (hxpar.trans hze.symm) (r.symm hxy))
      · have hxpar' : x.val%2=1 := by omega
        let w : Fin n := ⟨s-a,by omega⟩
        have hw : w ∈ initialSegment s := by change s-a<s; omega
        have hwOdd : w.val%2 = 1 := by change (s-a)%2=1; omega
        have hPw : (P w).val = s := by
          have hwm : w.val < m := by
            change s-a<m
            dsimp [a,b,s] at *
            omega
          rw [hP, ite_eq_left hwm]
          dsimp [w]
          omega
        have hwRel : r.r z₁ w := r.trans
          (r.symm (relTrack hx hy hz₁ (by simpa [z₁] using hxpar') (r.symm hxy)))
          (relTrack hx hy hw (hxpar'.trans hwOdd.symm) (r.symm hxy))
        have hrel := hr P hp z₁ w hwRel
        have hPx : P z₁ ∈ initialSegment s := by change (P z₁).val<s; omega
        have hPy : P w ∉ initialSegment s := by change ¬(P w).val<s; omega
        have hPxe : (P z₁).val%2 = 0 := by omega
        apply allEven
        intro z hz hze
        exact r.trans (r.symm (relTrack hPx hPy hz₀ (by simpa [z₀] using hPxe) (r.symm hrel)))
          (relTrack hPx hPy hz (hPxe.trans hze.symm) (r.symm hrel))
    have he : initialSegment s \ (P '' initialSegment s) = initialSegment h := by
      apply prefix_diff_forward (show a≤s by omega) (show s≤n by omega)
      intro x
      simpa only [a, show n-(n-m)=m by omega] using hP x
    have hmid : PartitionSaturated r (initialSegment h) := by
      rw [← he]
      exact saturated_diff hSat (saturated_image hr hp hSat)
    have hcut := saturated_diff hmid (saturated_image hr hUmem hmid)
    rw [prefix_diff_shift hh hhs hU] at hcut
    have hx2 : (initialSegment 2 : Set (Fin n)) = {z₀,z₁} := by
      ext x
      change x.val<2 ↔ x=z₀ ∨ x=z₁
      constructor
      · intro hx
        have hval : x.val=0 ∨ x.val=1 := by omega
        exact hval.elim (fun hx => Or.inl (Fin.ext hx)) (fun hx => Or.inr (Fin.ext hx))
      · rintro (rfl|rfl) <;> simp [z₀,z₁]
    have hn2 : ¬ 2 ∣ Nat.card (Fin n) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fin]
      omega
    apply discrete_of_saturated_small ht hr hcut ⟨z₀,by change 0<2; decide⟩ _ hn2
    rw [hx2, Set.ncard_pair (show z₀ ≠ z₁ by intro he; have hh:=congrArg Fin.val he; simp [z₀,z₁] at hh)]

#print axioms bulk_primitive_two_tracks


private theorem moving_iff_in_initialSegment {n s : ℕ} (hs : 1 < s) {U : Perm (Fin n)}
    (hU : ∀ x : Fin n, (U x).val = if x.val<s then (x.val+1)%s else x.val)
    (x : Fin n) : U x ≠ x ↔ x.val < s := by
  constructor
  · intro h
    by_contra hn
    apply h
    exact Fin.ext (by rw [hU, ite_eq_right hn])
  · intro hx he
    have hh := congrArg Fin.val he
    rw [hU, ite_eq_left hx] at hh
    by_cases hx' : x.val+1<s
    · rw [Nat.mod_eq_of_lt hx'] at hh
      omega
    · rw [show x.val+1=s by omega, Nat.mod_self] at hh
      omega

/-- The one-track bulk shift is one cycle on the entire overlap support. -/
theorem exists_bulk_prefix_cycle {n m k : ℕ} (hm : m < n) (hk : k < m) (hbulk : n ≤ m+k)
    (hcop : Nat.Coprime (n-m) (n-k)) (hsOdd : Odd ((n-m)+(n-k))) :
    ∃ U ∈ group n m k, U.IsCycle ∧ U.support.card = (n-m)+(n-k) := by
  let s := (n-m)+(n-k)
  have hs : s ≤ n := by dsimp [s]; omega
  have hs1 : 1 < s := by dsimp [s]; omega
  obtain ⟨U,hUG,hU⟩ := exists_bulk_shift_one hm hk hbulk hcop hsOdd
  let z : Fin n := ⟨0,by omega⟩
  have hz : z ∈ initialSegment s := by change 0<s; omega
  have hmoving := moving_iff_in_initialSegment hs1 hU
  refine ⟨U,hUG,⟨z,(hmoving z).mpr hz,?_⟩,?_⟩
  · intro y hy
    obtain ⟨e,he⟩ := exists_shift_pow hU hz ((hmoving y).mp hy) (one_dvd _)
    exact ⟨(e:ℤ), by simpa only [zpow_natCast] using he⟩
  · let f (i : Fin s) : Fin n := ⟨i.val, i.isLt.trans_le hs⟩
    have hf : Function.Injective f := fun i j hij => Fin.ext (congrArg (fun x : Fin n => x.val) hij)
    have he : U.support = (Finset.univ : Finset (Fin s)).image f := by
      ext x
      rw [Perm.mem_support, hmoving, Finset.mem_image]
      exact ⟨fun hx => ⟨⟨x.val,hx⟩, Finset.mem_univ _, Fin.ext rfl⟩, by
        rintro ⟨i,_,rfl⟩
        exact i.isLt⟩
    rw [he, Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]

#print axioms exists_bulk_prefix_cycle

end KiwiLean.Wave16_2
