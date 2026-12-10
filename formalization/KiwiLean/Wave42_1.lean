import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Index
import Mathlib.Order.Preorder.Finite
import Mathlib.GroupTheory.QuotientGroup.Simple
import Mathlib.Order.Atoms.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecificLimits.Basic
namespace KiwiLean.Wave42_1
open Function
open scoped Pointwise

/-- The factor-pair formulation of a packing by left translates. -/
def IsPacking {G : Type*} [Mul G] {I J : Type*} (a : I → G) (b : J → G) : Prop :=
  Injective fun z : J × I => b z.1 * a z.2

theorem interval_arithmetic {s h p : ℕ} (hh : 0 < h) (hs : h < s) (hsp : s ≤ p*h) :
    let r := (s-1)/h+1
    let t := p/r
    2 ≤ r ∧ r ≤ p ∧ (r-1)*h < s ∧ s ≤ r*h ∧ p*h ≤ 3*t*s := by
  intro r t
  have hp : 0 < p := by
    by_contra! h
    have H : p=0 := by omega
    simp [H] at hsp
    omega
  have hqr := Nat.div_add_mod (s-1) h
  have hrem := Nat.mod_lt (s-1) hh
  have hleft : (r-1)*h < s := by
    have h₀ : (r-1) = (s-1)/h := by simp [r]
    rw [h₀,mul_comm]
    omega
  have hright : s ≤ r*h := by
    have h₀ : r*h = h*((s-1)/h)+h := by rw [show r = (s-1)/h+1 from rfl,add_mul,one_mul,mul_comm ((s-1)/h)]
    omega
  have hr : r ≤ p := by
    by_contra! hy
    have H := Nat.mul_le_mul_right h (show p ≤ r-1 by omega)
    omega
  have hr2 : 2 ≤ r := by
    by_contra! hn
    have H := Nat.mul_le_mul_right h (show r ≤ 1 by omega)
    omega
  have ht : 1 ≤ t := (Nat.le_div_iff_mul_le (by omega : 0<r)).2 (by simpa using hr)
  have hqt := Nat.div_add_mod p r
  change r*t + p%r = p at hqt
  have hremt := Nat.mod_lt p (by omega : 0<r)
  have hpp : p ≤ r*t+r-1 := by omega
  have hst : p ≤ 3*t*(r-1) := by
    have he : r*t+r-1 ≤ 3*t*(r-1) := by
      have hR : (r:ℤ) ≥ 2 := by omega
      have hT : (t:ℤ) ≥ 1 := by omega
      have hprod := mul_nonneg (show (0:ℤ) ≤ r-2 by omega) (show (0:ℤ) ≤ 2*(t:ℤ)-1 by omega)
      have e : (r*t+r-1:ℕ) = r*t+(r-1) := by omega
      rw [e]
      have hR1 : 1 ≤ r := by omega
      have H : ((r*t:ℕ):ℤ) + ((r-1:ℕ):ℤ) ≤ ((3*t*(r-1):ℕ):ℤ) := by
        push_cast [Nat.cast_sub hR1]
        nlinarith only [hprod,hT]
      exact_mod_cast H
    exact hpp.trans he
  refine ⟨hr2,hr,hleft,hright,?_⟩
  calc
    p*h ≤ (3*t*(r-1))*h := Nat.mul_le_mul_right _ hst
    _ = (3*t)*((r-1)*h) := Nat.mul_assoc _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ hleft.le

#print axioms interval_arithmetic

open QuotientGroup

private noncomputable def cosetPair {G : Type*} [Group G] (H : Subgroup G)
    (z : (G ⧸ H) × H) : G := z.1.out*(z.2:G)

private theorem cosetPair_injective {G : Type*} [Group G] (H : Subgroup G) :
    Injective (cosetPair H) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ e
  have ee : i=j := by
    have H' := congrArg (QuotientGroup.mk (s := H)) e
    simpa [cosetPair,mk_mul_of_mem _ u.property,mk_mul_of_mem _ v.property,
      Quotient.out_eq'] using H'
  subst j
  exact Prod.ext rfl (Subtype.ext (mul_left_cancel e))

/-- Extend a packing in a subgroup by using it in every left coset. -/
theorem amplify {G I J : Type*} [Group G] (H : Subgroup G)
    {a : I → H} {b : J → H} (h : IsPacking a b) :
    IsPacking (fun i => (a i:G)) (fun z : (G⧸H) × J => z.1.out*(b z.2:G)) := by
  rintro ⟨⟨u,i⟩,j⟩ ⟨⟨v,i'⟩,j'⟩ he
  change u.out * (b i:G) * (a j:G) = v.out * (b i':G) * (a j':G) at he
  have hcos := cosetPair_injective H
    (show cosetPair H (u,b i*a j) = cosetPair H (v,b i'*a j') by simpa [cosetPair,mul_assoc] using he)
  have he' : (i,j) = (i',j') := h (congrArg Prod.snd hcos)
  have eu : u=v := congrArg Prod.fst hcos
  have ei : i=i' := congrArg Prod.fst he'
  have ej : j=j' := congrArg Prod.snd he'
  exact Prod.ext (Prod.ext eu ei) ej

/-- Packing consecutive blocks in a cyclic group, given an element of order p. -/
theorem cyclicPacking {G : Type*} [Group G] {g : G} {p r t : ℕ}
    (ho : orderOf g = p) (h : t*r ≤ p) :
    IsPacking (fun j : Fin r => g^j.val) (fun i : Fin t => g^(i.val*r)) := by
  rintro ⟨i,j⟩ ⟨i',j'⟩ he
  change g^(i.val*r)*g^j.val = g^(i'.val*r)*g^j'.val at he
  rw [← pow_add, ← pow_add] at he
  have HB (u : Fin t) (v : Fin r) : u.val*r+v.val < p := by
    have hu := Nat.mul_le_mul_right r (show u.val+1 ≤ t by omega)
    rw [Nat.add_mul,one_mul] at hu
    exact (Nat.add_lt_add_left v.isLt _).trans_le (hu.trans h)
  have E := pow_injOn_Iio_orderOf (show i.val*r+j.val < orderOf g by rw [ho]; exact HB i j)
    (show i'.val*r+j'.val < orderOf g by rw [ho]; exact HB i' j') he
  have hr : 0 < r := (Nat.zero_le _).trans_lt j.isLt
  have ef (u : Fin t) (v : Fin r) : (u.val*r+v.val)/r = u.val := by
    rw [Nat.mul_comm u.val r, Nat.mul_add_div hr, Nat.div_eq_of_lt v.isLt, add_zero]
  have eg : i = i' := Fin.ext (by
    have HH := congrArg (· / r) E
    rwa [ef,ef] at HH)
  subst i'
  exact Prod.ext rfl (Fin.ext (Nat.add_left_cancel E))

/-- Lift the whole tile in a quotient, keeping the same set of translating
cosets. This is stronger than merely lifting one representative per point. -/
theorem liftCyclicPacking {G I J : Type*} [Group G] {H : Subgroup G} [H.Normal]
    {a : I → G⧸H} {b : J → G⧸H} (h : IsPacking a b) :
    IsPacking (fun z : I × H => (a z.1).out*(z.2:G)) (fun j => (b j).out) := by
  rintro ⟨j,⟨i,u⟩⟩ ⟨j',⟨i',u'⟩⟩ he
  change (b j).out*((a i).out*(u:G)) = (b j').out*((a i').out*(u':G)) at he
  have eq : b j*a i = b j'*a i' := by
    have H' := congrArg (QuotientGroup.mk' H) he
    simpa [map_mul,(QuotientGroup.eq_one_iff (u:G)).mpr u.property,(QuotientGroup.eq_one_iff (u':G)).mpr u'.property,
      Quotient.out_eq'] using H'
  have ee : (j,i) = (j',i') := h eq
  have ej : j=j' := congrArg Prod.fst ee
  have ei : i=i' := congrArg Prod.snd ee
  subst j'
  subst i'
  exact Prod.ext rfl (Prod.ext rfl (Subtype.ext (mul_left_cancel (mul_left_cancel he))))

#print axioms amplify
#print axioms cyclicPacking
#print axioms liftCyclicPacking

private theorem exists_cyclic_section (G : Type*) [Group G] [Finite G] [Nontrivial G] [Group.IsSolvable G] :
    ∃ H : Subgroup G, H < ⊤ ∧ ∃ _hn : H.Normal, ∃ g : G⧸H,
      orderOf g = Nat.card (G⧸H) := by
  classical
  have hc := Group.IsSolvable.commutator_lt_top_of_nontrivial G
  let : Finite (Subgroup G) := Finite.of_injective (fun K : Subgroup G => (K : Set G)) SetLike.coe_injective
  let S : Set (Subgroup G) := {K | K < ⊤}
  obtain ⟨H,hCH,hM⟩ := S.toFinite.exists_le_maximal (show commutator G ∈ S from hc)
  have hH : IsCoatom H := by
    refine ⟨(show H < ⊤ from hM.1).ne,?_⟩
    intro K hK
    by_contra ht
    exact hK.not_ge (hM.2 (show K ∈ S from lt_top_iff_ne_top.mpr ht) hK.le)
  let hn : H.Normal := by
    refine ⟨fun n hN g => ?_⟩
    have Hc : g*n*g⁻¹*n⁻¹ ∈ H := hCH (by
      rw [commutator_eq_closure]
      exact Subgroup.subset_closure ⟨g,n,rfl⟩)
    simpa [mul_assoc] using H.mul_mem Hc hN
  let hs : IsSimpleGroup (G⧸H) := Group.isSimpleGroup_of_isCoatom hH
  let hcomm : IsMulCommutative (G⧸H) := ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr inferInstance⟩⟩
  have hgN : Nontrivial (G⧸H) := inferInstance
  obtain ⟨g,hg1⟩ := exists_ne (1 : G⧸H)
  have hg : Subgroup.zpowers g = ⊤ :=
    ((Subgroup.zpowers g).normal_of_isMulCommutative.eq_bot_or_eq_top).resolve_left
      (Subgroup.zpowers_ne_bot.mpr hg1)
  exact ⟨H,lt_top_iff_ne_top.mpr hH.1,hn,g,by rw [← Nat.card_zpowers,hg,Subgroup.card_top]⟩

private theorem packing_restrict {G I J : Type*} [Mul G] {a : I → G} {b : J → G}
    (h : IsPacking a b) {I' J' : Type*} {f : I' → I} {g : J' → J}
    (hf : Injective f) (hg : Injective g) : IsPacking (a ∘ f) (b ∘ g) := by
  intro u v he
  have e : (g u.1,f u.2) = (g v.1,f v.2) := h he
  exact Prod.ext (hg (congrArg Prod.fst e)) (hf (congrArg Prod.snd e))

theorem section_packing {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} [H.Normal] {g : G⧸H} (hg : orderOf g = Nat.card (G⧸H))
    {s : ℕ} (hgt : Nat.card H < s) (hG : s ≤ Nat.card G) :
    ∃ (t : ℕ) (a : Fin s → G) (b : Fin t → G), IsPacking a b ∧ Nat.card G ≤ 3*t*s := by
  let p := Nat.card (G⧸H)
  let h := Nat.card H
  have hcard : p*h = Nat.card G := by simpa [p,h,← H.index_eq_card] using H.index_mul_card
  have hpos : 0 < h := Nat.card_pos
  have hsp : s ≤ p*h := hcard ▸ hG
  let r := (s-1)/h+1
  let t := p/r
  have hs : s ≤ r*h ∧ p*h ≤ 3*t*s :=
    (interval_arithmetic hpos hgt hsp).2.2.2
  have htr : t*r ≤ p := Nat.div_mul_le_self _ _
  have hp := liftCyclicPacking (H := H) (cyclicPacking hg htr)
  let e : Fin (r*h) ≃ Fin r × H :=
    (finCongr (by simp [Nat.card_prod,h])).trans (Finite.equivFin _).symm
  let f : Fin s ↪ Fin r × H := (Fin.castLEEmb hs.1).trans e.toEmbedding
  refine ⟨t,_,_,packing_restrict hp f.injective injective_id,?_⟩
  rw [← hcard]
  exact hs.2

private theorem amplified_lower {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    {s t : ℕ} {a : Fin s → H} {b : Fin t → H} (h : IsPacking a b)
    (hcard : Nat.card H ≤ 3*t*s) :
    ∃ (T : ℕ) (a' : Fin s → G) (b' : Fin T → G), IsPacking a' b' ∧ Nat.card G ≤ 3*T*s := by
  let T := H.index*t
  have hT : Nat.card ((G⧸H) × Fin t) = T := by simp [Nat.card_prod,T,H.index_eq_card]
  let e : Fin T ≃ (G⧸H) × Fin t :=
    (finCongr hT.symm).trans (Finite.equivFin _).symm
  refine ⟨T,_,_,packing_restrict (amplify H h) injective_id e.injective,?_⟩
  calc
    Nat.card G = H.index*Nat.card H := H.index_mul_card.symm
    _ ≤ H.index*(3*t*s) := Nat.mul_le_mul_left _ hcard
    _ = _ := by dsimp [T]; ring

universe u

theorem solvable_packing (G : Type u) [Group G] [Finite G] [Group.IsSolvable G]
    {s : ℕ} (hs : 1 ≤ s) (hcard : s ≤ Nat.card G) :
    ∃ (t : ℕ) (a : Fin s → G) (b : Fin t → G), IsPacking a b ∧ Nat.card G ≤ 3*t*s := by
  let P (n : ℕ) := ∀ (L : Type u) [Group L] [Finite L] [Group.IsSolvable L],
    Nat.card L = n → s ≤ n →
      ∃ (t : ℕ) (a : Fin s → L) (b : Fin t → L), IsPacking a b ∧ Nat.card L ≤ 3*t*s
  have H (n : ℕ) : P n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro L _ _ _ hn hsn
      by_cases hsmall : n ≤ 1
      · have es : s = 1 := by omega
        have hL : Nat.card L ≤ 1 := by omega
        refine ⟨1,fun _ => 1,fun _ => 1,fun i j _ => ?_,by omega⟩
        subst s
        exact Subsingleton.elim i j
      · have hnL : ¬ Subsingleton L := by
          intro h
          have HH : Nat.card L = 1 := Nat.card_eq_one_iff_unique.mpr ⟨h,⟨1⟩⟩
          omega
        let : Nontrivial L := not_subsingleton_iff_nontrivial.mp hnL
        obtain ⟨K,hK,_,g,hg⟩ := exists_cyclic_section L
        by_cases hKcard : s ≤ Nat.card K
        · have hk := Subgroup.card_lt_of_lt hK
          have hk' : Nat.card K < n := by simpa [hn] using hk
          obtain ⟨t,a,b,hp,hbound⟩ := ih _ hk' K rfl hKcard
          exact amplified_lower K hp hbound
        · exact section_packing hg (by omega) (by omega)
  exact H _ G rfl hcard

#print axioms solvable_packing

theorem ambient_packing {G : Type u} [Group G] [Finite G] (H : Subgroup G)
    [Group.IsSolvable H] {s : ℕ} (hs : 1 ≤ s) (hcard : s ≤ Nat.card H) :
    ∃ (t : ℕ) (a : Fin s → G) (b : Fin t → G), IsPacking a b ∧ Nat.card G ≤ 3*t*s := by
  obtain ⟨_,_,_,hp,hbound⟩ := solvable_packing H hs hcard
  exact amplified_lower H hp hbound

theorem exponent_three_obstruction {G : Type*} [Group G] [Finite G] {s t : ℕ}
    (hexp : ∀ g : G, g^3 = 1) {a : Fin s → G} {b : Fin t → G}
    (hp : IsPacking a b) (ht : 2 ≤ t) : 3*s ≤ Nat.card G := by
  let i₀ : Fin t := ⟨0,by omega⟩
  let i₁ : Fin t := ⟨1,by omega⟩
  have hi : i₀ ≠ i₁ := Fin.val_ne_iff.mp (by change 0 ≠ 1; decide)
  let g := (b i₀)⁻¹*b i₁
  have hno (j j' : Fin s) : g*a j ≠ a j' := by
    intro he
    have H := congrArg (b i₀ * ·) he
    have H' : b i₁*a j = b i₀*a j' := by simpa [g,mul_assoc] using H
    have e : (i₁,j) = (i₀,j') := hp H'
    exact hi (congrArg Prod.fst e.symm)
  have ainj : Injective a := by
    intro u v e
    have E : b i₀*a u = b i₀*a v := by rw [e]
    have ep : (i₀,u) = (i₀,v) := hp E
    exact congrArg Prod.snd ep
  have hp3 : g*g*g = 1 := by simpa [pow_succ] using hexp g
  let f (z : Fin 3 × Fin s) := g^z.1.val*a z.2
  have f_inj : Injective f := by
    rintro ⟨i,u⟩ ⟨j,v⟩ he
    change g^i.val*a u = g^j.val*a v at he
    by_cases h : i=j
    · subst j
      exact Prod.ext rfl (ainj (mul_left_cancel he))
    · have hskip (u v : Fin s) : (g*g)*a u ≠ a v := by
        intro e
        have E := congrArg (g * ·) e
        rw [← mul_assoc, ← mul_assoc, hp3,one_mul] at E
        exact hno v u E.symm
      exfalso
      fin_cases i <;> fin_cases j <;> simp only [
        pow_zero,pow_one,pow_two,one_mul] at he
      all_goals first
        | exact h rfl
        | exact hno _ _ he
        | exact hno _ _ he.symm
        | exact hskip _ _ he
        | exact hskip _ _ he.symm
        | exact hno _ _ (mul_left_cancel (by simpa only [mul_assoc] using he))
        | exact hno _ _ (mul_left_cancel (by simpa only [mul_assoc] using he.symm))
  simpa [Nat.card_prod] using Nat.card_le_card_of_injective f f_inj

#print axioms ambient_packing
#print axioms exponent_three_obstruction

open scoped Pointwise

/-- Literal sets of left translates, with density at least one third. -/
theorem exact_card_translate_packings {G : Type u} [Group G] [Finite G] (H : Subgroup G)
    [Group.IsSolvable H] {s : ℕ} (hs : 1 ≤ s) (hcard : s ≤ Nat.card H) :
    ∃ A B : Set G, Nat.card A = s ∧
      (∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → Disjoint (b • A) (b' • A)) ∧
      Nat.card G ≤ 3 * Nat.card (B*A) := by
  obtain ⟨t,a,b,hp,hbound⟩ := ambient_packing H hs hcard
  have ht : 0 < t := by
    have H := Nat.card_pos (α := G)
    by_contra! h
    have hzero : t=0 := by omega
    simp [hzero] at hbound
    omega
  have ha : Injective a := by
    intro i j h
    let k : Fin t := ⟨0,ht⟩
    have h' : (k,i) = (k,j) := hp (congrArg (b k * ·) h)
    exact congrArg Prod.snd h'
  refine ⟨Set.range a, Set.range b,by simpa using Nat.card_range_of_injective ha,?_,?_⟩
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hn
    rw [Set.disjoint_left]
    intro x h₁ h₂
    obtain ⟨_,⟨u,rfl⟩,rfl⟩ := h₁
    obtain ⟨_,⟨v,rfl⟩,he⟩ := h₂
    have H : (j,v) = (i,u) := hp he
    exact hn (congrArg b (congrArg Prod.fst H).symm)
  · have eq : Set.range b * Set.range a = Set.range (fun z : Fin t × Fin s => b z.1*a z.2) := by
      ext z
      constructor
      · rintro ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
        exact ⟨(i,j),rfl⟩
      · rintro ⟨⟨i,j⟩,rfl⟩
        exact ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
    rw [eq,Nat.card_range_of_injective hp]
    simpa [Nat.card_prod,Nat.mul_assoc] using hbound

abbrev SharpGroup (d : ℕ) := Multiplicative (Fin (d+1) → ZMod 3)

theorem sharpGroup_card (d : ℕ) : Nat.card (SharpGroup d) = 3^(d+1) := by
  change Nat.card (Fin (d+1) → ZMod 3) = _
  rw [Nat.card_eq_fintype_card]
  simp [ZMod.card]

theorem sharpGroup_exponent (d : ℕ) (g : SharpGroup d) : g^3 = 1 := by
  apply_fun Multiplicative.toAdd using Multiplicative.toAdd.injective
  change 3 • Multiplicative.toAdd g = (0 : Fin (d+1) → ZMod 3)
  funext i
  exact ZModModule.char_nsmul_eq_zero 3 (Multiplicative.toAdd g i)

theorem one_third_is_sharp (c : ℝ) (hc : 1/3 < c) :
    ∃ d : ℕ, let s := 3^d+1
      1 ≤ s ∧ s ≤ Nat.card (SharpGroup d) ∧
      ∀ (t : ℕ) (a : Fin s → SharpGroup d) (b : Fin t → SharpGroup d),
        IsPacking a b → (t*s:ℕ) < c*(Nat.card (SharpGroup d):ℝ) := by
  let δ := 3*c-1
  have hdpos : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt δ⁻¹ (show (1:ℝ) < 3 by norm_num)
  have hD : 1 < 3^d*δ := by
    calc
      _ = δ⁻¹*δ := (inv_mul_cancel₀ hdpos.ne').symm
      _ < _ := mul_lt_mul_of_pos_right hd hdpos
  refine ⟨d,Nat.succ_pos _,?_,?_⟩
  · rw [sharpGroup_card,pow_succ]
    have H : 0 < (3:ℕ)^d := by positivity
    omega
  · intro t a b hp
    have ht : t ≤ 1 := by
      by_contra! h
      have hh := exponent_three_obstruction (sharpGroup_exponent d) hp h
      rw [sharpGroup_card,pow_succ] at hh
      omega
    have H : (t*(3^d+1):ℕ) ≤ 3^d+1 := by simpa using Nat.mul_le_mul_right (3^d+1) ht
    refine (show ((t*(3^d+1):ℕ):ℝ) ≤ ((3^d+1:ℕ):ℝ) by exact_mod_cast H).trans_lt ?_
    rw [sharpGroup_card]
    push_cast
    rw [pow_succ]
    dsimp [δ] at hD
    nlinarith only [hD]

#print axioms exact_card_translate_packings
#print axioms one_third_is_sharp

/-- The upper example rules out any larger uniform constant for actual sets,
even in the solvable elementary abelian groups of exponent three. -/
theorem one_third_is_sharp_for_sets (c : ℝ) (hc : 1/3 < c) :
    ∃ (d s : ℕ), 1 ≤ s ∧ s ≤ Nat.card (SharpGroup d) ∧
      ∀ A B : Set (SharpGroup d), Nat.card A = s →
        (∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → Disjoint (b • A) (b' • A)) →
        (Nat.card (B*A):ℝ) < c*(Nat.card (SharpGroup d):ℝ) := by
  obtain ⟨d,hs,hG,h⟩ := one_third_is_sharp c hc
  refine ⟨d,3^d+1,hs,hG,?_⟩
  intro A B hsA hb
  let t := Nat.card B
  let ea : Fin (3^d+1) ≃ A := (finCongr hsA.symm).trans (Finite.equivFin A).symm
  let eb : Fin t ≃ B := (Finite.equivFin B).symm
  let a (i : Fin (3^d+1)) : SharpGroup d := (ea i).val
  let b (i : Fin t) : SharpGroup d := (eb i).val
  have hp : IsPacking a b := by
    rintro ⟨i,u⟩ ⟨j,v⟩ he
    change b i*a u = b j*a v at he
    by_cases h : i=j
    · subst j
      exact Prod.ext rfl (ea.injective (Subtype.ext (mul_left_cancel he)))
    · have hne : b i ≠ b j := fun e => h (eb.injective (Subtype.ext e))
      have hd := hb (b i) (eb i).property (b j) (eb j).property hne
      rw [Set.disjoint_left] at hd
      exact (hd (a := b i*a u) ⟨a u,(ea u).property,rfl⟩ ⟨a v,(ea v).property,he.symm⟩).elim
  have he : B*A = Set.range (fun p : Fin t × Fin (3^d+1) => b p.1*a p.2) := by
    ext x
    constructor
    · rintro ⟨b',hb',a',ha',rfl⟩
      obtain ⟨i,hi⟩ := eb.surjective ⟨b',hb'⟩
      obtain ⟨j,hj⟩ := ea.surjective ⟨a',ha'⟩
      exact ⟨(i,j),by simp [b,a,hi,hj]⟩
    · rintro ⟨⟨i,j⟩,rfl⟩
      exact ⟨_,(eb i).property,_,(ea j).property,rfl⟩
  rw [he,Nat.card_range_of_injective hp]
  simpa [Nat.card_prod] using h t a b hp

#print axioms one_third_is_sharp_for_sets
end KiwiLean.Wave42_1
