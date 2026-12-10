module

public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Finset.Prod
public import Mathlib.GroupTheory.Perm.Cycle.Basic

@[expose] public section

/-! Wave 60.6: complete recursive listing of anchor-restricted pairs. -/

namespace KiwiLean.Wave60_6
open Equiv
variable {α : Type*} [DecidableEq α]

/-- Pulling the first insertion past the second factor conjugates its predecessor. -/
theorem insertion_product (a b : Perm α) (u v z : α) (hb : b z = z) :
    (a * swap u z) * (b * swap v z) =
      (a*b) * (swap (b.symm u) z * swap v z) := by
  have h : b.symm z = z := b.symm_apply_eq.mpr hb.symm
  have hh : swap u z * b = b * swap (b.symm u) z := by
    ext x
    simp only [Perm.mul_apply]
    rw [swap_apply_def, swap_apply_def]
    have h1 : (b x = u) ↔ x = b.symm u := b.eq_symm_apply.symm
    have h2 : (b x = z) ↔ x = z := by rw [← b.eq_symm_apply,h]
    by_cases hxu : x = b.symm u
    · simp only [hxu, b.apply_symm_apply, ite_true]
      exact hb.symm
    · simp only [hxu, (mt h1.mp hxu), ite_false]
      by_cases hxz : x = z
      · simp only [hxz,hb,ite_true]
        exact (b.apply_symm_apply u).symm
      · simp only [hxz,(mt h2.mp hxz),ite_false]
  calc
    _ = a * ((swap u z * b) * swap v z) := by simp only [mul_assoc]
    _ = _ := by rw [hh]; simp only [mul_assoc]

/-- The deletion condition distinguishes the equal-predecessor and unequal cases. -/
theorem deletion_condition (p : Perm α) {a b z : α} (ha : a ≠ z) :
    (p * swap b z * swap a z) z = z ↔
      (a = b ∧ p z = z) ∨ (a ≠ b ∧ p a = z) := by
  by_cases hab : a = b
  · subst b
    simp [mul_assoc]
  · simp [Perm.mul_apply, swap_apply_def, ha,hab]

#print axioms insertion_product
#print axioms deletion_condition

def Orbit (p : Perm α) : α → α → Prop :=
  Relation.EqvGen (fun x y => p x = y)

omit [DecidableEq α] in
private theorem orbit_map (p q : Perm α) (f : α → α)
    (hf : ∀ i, Orbit q (f i) (f (p i))) {i j : α} (h : Orbit p i j) :
    Orbit q (f i) (f j) := by
  induction h with
  | rel i j h =>
    change p i = j at h
    subst j
    exact hf i
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

def retract (u z x : α) : α := if x = z then u else x

theorem orbit_insertion_iff (p : Perm α) {u z : α} (hp : p z = z) (hu : u ≠ z)
    (i j : α) :
    Orbit (p * swap u z) i j ↔ Orbit p (retract u z i) (retract u z j) := by
  let q := p * swap u z
  change Orbit q i j ↔ _
  have pNe {x} (hx : x ≠ z) : p x ≠ z := by
    intro he
    exact hx (p.injective (he.trans hp.symm))
  have qu : q u = z := by simp [q,hp]
  have qz : q z = p u := by simp [q]
  have qo (x) (hxu : x ≠ u) (hxz : x ≠ z) : q x = p x := by
    simp [q,swap_apply_of_ne_of_ne hxu hxz]
  have hqr : ∀ x, Orbit p (retract u z x) (retract u z (q x)) := by
    intro x
    by_cases hz : x = z
    · subst x
      simp only [qz,retract,ite_true,pNe hu,ite_false]
      exact .rel _ _ rfl
    by_cases hh : x = u
    · subst x
      simp only [qu,retract,hu,ite_false,ite_true]
      exact .refl _
    rw [qo x hh hz]
    simp only [retract,hz,pNe hz,ite_false]
    exact .rel _ _ rfl
  have hqp : ∀ x, Orbit q x (p x) := by
    intro x
    by_cases hz : x = z
    · subst x
      rw [hp]
      exact .refl _
    by_cases hh : x = u
    · subst x
      exact .trans _ _ _ (.rel _ _ qu) (.rel _ _ qz)
    exact .rel _ _ (qo x hh hz)
  have link (x : α) : Orbit q x (retract u z x) := by
    by_cases h : x = z
    · subst x
      simp [retract]
      exact .symm _ _ (.rel _ _ qu)
    · simp [retract,h]
      exact .refl _
  constructor
  · exact orbit_map q p _ hqr
  · intro h
    have hh := orbit_map p q id hqp h
    exact .trans _ _ _ (link i) (.trans _ _ _ hh (.symm _ _ (link j)))

#print axioms orbit_insertion_iff

def anchoredOn (p : Perm α) (A D : α → Prop) : Prop :=
  ∀ x, D x → ∃! y, A y ∧ Orbit p x y

theorem anchored_insertion_iff (p : Perm α) (A : α → Prop) {u z : α}
    (hp : p z = z) (hu : u ≠ z) (hA : ¬ A z) :
    anchoredOn (p * swap u z) A (fun _ => True) ↔
      anchoredOn p A (fun x => x ≠ z) := by
  have orEq {i j : α} (hj : A j) :
      Orbit (p * swap u z) i j ↔ Orbit p (retract u z i) j := by
    have hn : j ≠ z := fun e => hA (e ▸ hj)
    simpa [retract,hn] using orbit_insertion_iff p hp hu i j
  constructor
  · intro h x hx
    obtain ⟨y,⟨hy,hxy⟩,huniq⟩ := h x trivial
    have hx' : retract u z x = x := by simp [retract,hx]
    have eq (j : α) (hj : A j) : Orbit (p * swap u z) x j ↔ Orbit p x j :=
      by simpa only [hx'] using (orEq (i := x) hj)
    exact ⟨y, ⟨hy,(eq _ hy).mp hxy⟩, fun j hj => huniq j ⟨hj.1,(eq _ hj.1).mpr hj.2⟩⟩
  · intro h x _
    have hx : retract u z x ≠ z := by
      by_cases hh : x = z <;> simp [retract,hh,hu]
    obtain ⟨y,⟨hy,hxy⟩,huniq⟩ := h (retract u z x) hx
    exact ⟨y, ⟨hy,(orEq hy).mpr hxy⟩, fun j hj => huniq j ⟨hj.1,(orEq hj.1).mp hj.2⟩⟩

#print axioms anchored_insertion_iff

theorem unique_deletion (p : Perm α) {z : α} (hz : p z ≠ z) :
    ∃! q : α × Perm α, q.1 ≠ z ∧ q.2 z = z ∧ p = q.2 * swap q.1 z := by
  let u := p.symm z
  have hu : u ≠ z := by
    intro he
    exact hz (congrArg p he ▸ p.apply_symm_apply z)
  have he : (p * swap u z) z = z := by simp [u,Perm.mul_apply]
  refine ⟨(u,p*swap u z), ⟨hu,he,by simp [mul_assoc]⟩, ?_⟩
  rintro ⟨v,q⟩ ⟨hv,hq,hr⟩
  have hpu : p v = z := by rw [hr]; simp [Perm.mul_apply,hq]
  have hvu : v = u := p.injective (hpu.trans (p.apply_symm_apply z).symm)
  subst v
  apply Prod.ext
  · rfl
  · change q = p * swap u z
    rw [hr]
    simp [mul_assoc]

#print axioms unique_deletion

def Stays (D : α → Prop) (p : Perm α) : Prop := ∀ x, ¬ D x → p x = x

omit [DecidableEq α] in
theorem stays_apply {D : α → Prop} {p : Perm α} (hp : Stays D p)
    {x : α} (hx : D x) : D (p x) := by
  by_contra hn
  exact hn ((p.injective ((hp (p x) hn).symm)) ▸ hx)

omit [DecidableEq α] in
theorem stays_symm {D : α → Prop} {p : Perm α} (hp : Stays D p) :
    Stays D p.symm := fun x hx => p.symm_apply_eq.mpr (hp x hx).symm

theorem stays_insert_iff (D : α → Prop) (p : Perm α) {u z : α} (hu : D u) :
    Stays (fun x => D x ∨ x = z) (p * swap u z) ↔ Stays (fun x => D x ∨ x = z) p := by
  refine forall_congr' (fun x => ?_)
  refine imp_congr_right (fun h => ?_)
  have hxu : x ≠ u := fun hxu => h (Or.inl (hxu ▸ hu))
  have hxz : x ≠ z := fun hxz => h (Or.inr hxz)
  simp [Perm.mul_apply, swap_apply_of_ne_of_ne hxu hxz]

theorem anchored_grow_iff (D A : α → Prop) (p : Perm α) {u z : α}
    (hp : p z = z) (hu : D u) (hz : ¬ D z) (ha : ¬ A z) :
    anchoredOn (p * swap u z) A (fun x => D x ∨ x = z) ↔ anchoredOn p A D := by
  have hn : u ≠ z := fun h => hz (h ▸ hu)
  have relate {i j : α} (hj : A j) :
      Orbit (p * swap u z) i j ↔ Orbit p (retract u z i) j := by
    have hj' : j ≠ z := fun e => ha (e ▸ hj)
    simpa [retract,hj'] using orbit_insertion_iff p hp hn i j
  constructor
  · intro h x hx
    obtain ⟨y,⟨hy,hxy⟩,huniq⟩ := h x (Or.inl hx)
    have hx' : retract u z x = x := by simp [retract,show x ≠ z from fun e => hz (e ▸ hx)]
    have eq (j : α) (hj : A j) : Orbit (p * swap u z) x j ↔ Orbit p x j :=
      by simpa only [hx'] using (relate (i := x) hj)
    exact ⟨y, ⟨hy,(eq _ hy).mp hxy⟩, fun j hj => huniq j ⟨hj.1,(eq _ hj.1).mpr hj.2⟩⟩
  · intro h x hx
    have hx' : D (retract u z x) := by
      rcases hx with hx | rfl
      · simpa [retract,show x ≠ z from fun e => hz (e ▸ hx)] using hx
      · simpa [retract] using hu
    obtain ⟨y,⟨hy,hxy⟩,huniq⟩ := h _ hx'
    exact ⟨y, ⟨hy,(relate hy).mpr hxy⟩, fun j hj => huniq j ⟨hj.1,(relate hj.1).mp hj.2⟩⟩

#print axioms anchored_grow_iff

omit [DecidableEq α] in
theorem orbit_iff_sameCycle [Finite α] (p : Perm α) (i j : α) :
    Orbit p i j ↔ p.SameCycle i j := by
  constructor
  · intro h
    induction h with
    | rel i j h =>
      change p i = j at h
      subst j
      exact ⟨1,by simp⟩
    | refl => exact .refl _ _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h1 h2 => exact h1.trans h2
  · intro h
    obtain ⟨k,hk⟩ := h.exists_nat_pow_eq
    rw [← hk]
    clear hk
    induction k with
    | zero => exact .refl i
    | succ k ih =>
      rw [pow_succ',Perm.mul_apply]
      exact .trans _ _ _ ih (.rel _ _ rfl)

def Valid (D A : α → Prop) (p : Perm α) : Prop := Stays D p ∧ anchoredOn p A D

omit [DecidableEq α] in
theorem orbit_of_fixed {p : Perm α} {x y : α} (hf : p x = x) (h : Orbit p x y) :
    x = y := by
  have hh : p.SameCycle x y := by
    clear hf
    induction h with
    | rel i j h =>
      change p i = j at h
      subst j
      exact ⟨1,by simp⟩
    | refl => exact .refl _ _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h1 h2 => exact h1.trans h2
  exact hh.eq_of_left hf

theorem valid_grow_iff (D A : α → Prop) (p : Perm α) {u z : α}
    (hp : p z = z) (hu : D u) (hz : ¬ D z) (ha : ¬ A z) :
    Valid (fun x => D x ∨ x = z) A (p * swap u z) ↔ Valid D A p := by
  rw [Valid, Valid, stays_insert_iff D p hu, anchored_grow_iff D A p hp hu hz ha]
  constructor
  · rintro ⟨hs,hp'⟩
    refine ⟨?_,hp'⟩
    intro x h
    by_cases h' : x = z
    · simpa only [h'] using hp
    · exact hs x (fun H => H.elim h h')
  · rintro ⟨hs,hp'⟩
    exact ⟨fun x h => hs x (fun hx => h (Or.inl hx)),hp'⟩

omit [DecidableEq α] in
theorem valid_not_fixed {D A : α → Prop} {p : Perm α} {z : α}
    (h : Valid D A p) (hz : D z) (ha : ¬ A z) : p z ≠ z := by
  intro hf
  obtain ⟨x,⟨hx,hor⟩,_⟩ := h.2 z hz
  exact ha ((orbit_of_fixed hf hor) ▸ hx)

omit [DecidableEq α] in
theorem valid_anchors_iff_one (A : α → Prop) (p : Perm α) : Valid A A p ↔ p = 1 := by
  constructor
  · intro h
    ext x
    change p x = x
    by_cases hx : A x
    · obtain ⟨y,_,hu⟩ := h.2 x hx
      exact (hu _ ⟨stays_apply h.1 hx,.rel _ _ rfl⟩).trans
        (hu _ ⟨hx,.refl _⟩).symm
    · exact h.1 x hx
  · rintro rfl
    refine ⟨fun _ _ => rfl,fun x hx => ⟨x,⟨hx,.refl _⟩,?_⟩⟩
    intro y hy
    exact (orbit_of_fixed rfl hy.2).symm


def cut (p : Perm α) (a b z : α) : Perm α := p * swap b z * swap a z

def insertPair (a b z : α) (T : Perm α × Perm α) : Perm α × Perm α :=
  (T.1 * swap (T.2 a) z, T.2 * swap b z)

def IsPair (D A : α → Prop) (p : Perm α) (T : Perm α × Perm α) : Prop :=
  Valid D A T.1 ∧ Valid D A T.2 ∧ T.1 * T.2 = p

theorem pair_grow_iff (D A : α → Prop) {z : α}
    (hz : ¬ D z) (ha : ¬ A z) (p : Perm α) (T : Perm α × Perm α) :
    IsPair (fun x => D x ∨ x = z) A p T ↔
      ∃ a b, D a ∧ D b ∧ (cut p a b z) z = z ∧
        ∃ R, IsPair D A (cut p a b z) R ∧ insertPair a b z R = T := by
  constructor
  · intro h
    obtain ⟨⟨u,F⟩,⟨hu,hF,hFT⟩,_⟩ := unique_deletion T.1 (valid_not_fixed h.1 (Or.inr rfl) ha)
    obtain ⟨⟨b,G⟩,⟨hb,hG,hGT⟩,_⟩ := unique_deletion T.2 (valid_not_fixed h.2.1 (Or.inr rfl) ha)
    have huD : D u := by
      have hh : T.1 u = z := by rw [hFT]; simpa [Perm.mul_apply] using hF
      have h'': T.1.symm z = u := (T.1.symm_apply_eq).mpr hh.symm
      have hx := stays_apply (stays_symm h.1.1) (Or.inr (a := D z) rfl)
      rw [h''] at hx
      exact hx.resolve_right hu
    have hbD : D b := by
      have hh : T.2 b = z := by rw [hGT]; simpa [Perm.mul_apply] using hG
      have h'': T.2.symm z = b := (T.2.symm_apply_eq).mpr hh.symm
      have hx := stays_apply (stays_symm h.2.1.1) (Or.inr (a := D z) rfl)
      rw [h''] at hx
      exact hx.resolve_right hb
    have hVF := (valid_grow_iff D A F hF huD hz ha).mp (hFT ▸ h.1)
    have hVG := (valid_grow_iff D A G hG hbD hz ha).mp (hGT ▸ h.2.1)
    let a := G.symm u
    have haD : D a := stays_apply (stays_symm hVG.1) huD
    have heq : p = (F*G) * (swap a z * swap b z) := by
      rw [← h.2.2, hFT, hGT, insertion_product _ _ _ _ _ hG]
    have hcut : cut p a b z = F*G := by
      rw [cut,heq]
      simp only [← mul_assoc, mul_swap_mul_self]
    refine ⟨a,b,haD,hbD,?_,(F,G),⟨hVF,hVG,hcut.symm⟩,?_⟩
    · rw [hcut,Perm.mul_apply,hG,hF]
    · apply Prod.ext
      · simpa [insertPair,a] using hFT.symm
      · exact hGT.symm
  · rintro ⟨a,b,haD,hbD,hcz,⟨F,G⟩,⟨hF,hG,hFG⟩,rfl⟩
    have hFz := hF.1 z hz
    have hGz := hG.1 z hz
    have hu := stays_apply hG.1 haD
    refine ⟨(valid_grow_iff D A F hFz hu hz ha).mpr hF,
      (valid_grow_iff D A G hGz hbD hz ha).mpr hG, ?_⟩
    change (F * swap (G a) z) * (G * swap b z) = p
    rw [insertion_product _ _ _ _ _ hGz]
    simp only [G.symm_apply_apply, hFG, cut, ← mul_assoc, mul_swap_mul_self]


def active (A : Finset α) (B : List α) : Finset α := A ∪ B.toFinset

variable [Fintype α]
/-- Descend by the last free label (listed first in B), using only cuts that
    fix the deleted label. Return a finite set of ordered pairs. -/
def listing (A : Finset α) : List α → Perm α → Finset (Perm α × Perm α)
  | [], p => if p = 1 then {(1,1)} else ∅
  | z :: B, p =>
    ((active A B).product (active A B)).biUnion fun ab =>
      if (cut p ab.1 ab.2 z) z = z then
        (listing A B (cut p ab.1 ab.2 z)).image (insertPair ab.1 ab.2 z)
      else ∅

theorem listing_exact (A : Finset α) (B : List α)
    (hb : B.Nodup) (hdisj : ∀ x ∈ B, x ∉ A) (p : Perm α) (T : Perm α × Perm α) :
    T ∈ listing A B p ↔ IsPair (fun x => x ∈ active A B) (fun x => x ∈ A) p T := by
  induction B generalizing p T with
  | nil =>
    classical
    have hh : ∀ x, x ∈ active A [] ↔ x ∈ A := by intro x; simp [active]
    simp only [listing, IsPair, hh, valid_anchors_iff_one]
    obtain ⟨F,G⟩ := T
    by_cases h : p = 1
    · subst p
      simp only [ite_true,Finset.mem_singleton,Prod.mk.injEq]
      exact ⟨fun h => ⟨h.1,h.2,by rw [h.1,h.2,mul_one]⟩,fun h => ⟨h.1,h.2.1⟩⟩
    · simp [h]
      rintro rfl rfl
      exact fun he => h (by simpa using he.symm)
  | cons z B ih =>
    have hzA : z ∉ A := hdisj z (by simp)
    have hzB : z ∉ B := (List.nodup_cons.mp hb).1
    have hzD : z ∉ active A B := by simp [active,hzA,hzB]
    have hnB : B.Nodup := (List.nodup_cons.mp hb).2
    have hdB : ∀ x ∈ B, x ∉ A := fun x hx => hdisj x (List.mem_cons_of_mem _ hx)
    have hD : (fun x => x ∈ active A (z :: B)) = (fun x => x ∈ active A B ∨ x = z) := by
      funext x
      simp only [active, Finset.mem_union, List.mem_toFinset, List.mem_cons]
      apply propext
      tauto
    rw [hD,pair_grow_iff _ _ hzD hzA]
    constructor
    · intro h
      rw [listing,Finset.mem_biUnion] at h
      obtain ⟨⟨a,b⟩,hab,h⟩ := h
      have ⟨ha,hb'⟩ := Finset.mem_product.mp hab
      by_cases hc : (cut p a b z) z = z
      · simp only [hc,ite_true,Finset.mem_image] at h
        obtain ⟨R,hR,heq⟩ := h
        exact ⟨a,b,ha,hb',hc,R,(ih hnB hdB _ _).mp hR,heq⟩
      · simp [hc] at h
    · rintro ⟨a,b,ha,hb',hc,R,hR,heq⟩
      rw [listing,Finset.mem_biUnion]
      refine ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb'⟩,?_⟩
      simp only [hc,ite_true,Finset.mem_image]
      exact ⟨R,(ih hnB hdB _ _).mpr hR,heq⟩

/-- All solutions to the original anchor-per-cycle question, on an arbitrary
    finite type covered by the anchor and free labels. The target may be any
    permutation, including the block-preserving input in the question. -/
theorem listing_exact_sameCycle (A : Finset α) (B : List α)
    (hb : B.Nodup) (hdisj : ∀ x ∈ B, x ∉ A) (hcover : ∀ x, x ∈ A ∨ x ∈ B)
    (p : Perm α) (F G : Perm α) :
    (F,G) ∈ listing A B p ↔
      (∀ x, ∃! y, y ∈ A ∧ F.SameCycle x y) ∧
      (∀ x, ∃! y, y ∈ A ∧ G.SameCycle x y) ∧ F*G = p := by
  have hh (x : α) : x ∈ active A B := by simpa [active] using hcover x
  rw [listing_exact _ _ hb hdisj]
  simp [IsPair,Valid,Stays,anchoredOn,hh,orbit_iff_sameCycle]

#print axioms pair_grow_iff
#print axioms listing_exact_sameCycle

omit [Fintype α] in
/-- The factor predecessor and smaller permutation are recovered from an
    inserted factor. -/
theorem insertion_injective {z u v : α} {F G : Perm α}
    (hF : F z = z) (hG : G z = z) (hu : u ≠ z)
    (h : F * swap u z = G * swap v z) : u = v ∧ F = G := by
  let p := F * swap u z
  have hn : p z ≠ z := by
    intro he
    exact hu (F.injective (by simpa [p,Perm.mul_apply,hF] using he))
  have hv : v ≠ z := by
    intro he
    subst v
    exact hn (by simpa [p,h] using hG)
  obtain ⟨x, _, huniq⟩ := unique_deletion p hn
  have hEq : (u,F) = (v,G) :=
    (huniq (u,F) ⟨hu,hF,rfl⟩).trans (huniq (v,G) ⟨hv,hG,h⟩).symm
  exact Prod.mk.inj hEq

omit [Fintype α] in
theorem insertPair_injective {a b c d z : α} {R S : Perm α × Perm α}
    (hR1 : R.1 z = z) (hR2 : R.2 z = z) (hS1 : S.1 z = z) (hS2 : S.2 z = z)
    (ha : a ≠ z) (hb : b ≠ z)
    (h : insertPair a b z R = insertPair c d z S) :
    a = c ∧ b = d ∧ R = S := by
  have hRa : R.2 a ≠ z := fun e => ha (R.2.injective (e.trans hR2.symm))
  obtain ⟨hbd, hRS2⟩ := insertion_injective hR2 hS2 hb (congrArg Prod.snd h)
  obtain ⟨h1, hRS1⟩ := insertion_injective hR1 hS1 hRa (congrArg Prod.fst h)
  rw [← hRS2] at h1
  exact ⟨R.2.injective h1,hbd,Prod.ext hRS1 hRS2⟩

#print axioms insertPair_injective

example : (listing ({0} : Finset (Fin 3)) [1,2] 1).card = 2 := by decide +kernel

end KiwiLean.Wave60_6
