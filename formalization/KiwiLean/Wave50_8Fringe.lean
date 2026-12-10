module

public import KiwiLean.Wave50_8Words
public import KiwiLean.Wave50_8Necklace
public import KiwiLean.Wave50_8Shuffle
public import KiwiLean.Wave50_8DivisorLimit
import Mathlib.Data.List.Intervals
import Mathlib.Order.Hom.Set

/-! Counting descent classes with all descending edges at the two fringes. -/
@[expose] public section
namespace KiwiLean.Wave50_8

open Equiv Finset

private def middleIndex {m a b : ℕ} (i : Fin (m - b - a)) : Fin m :=
  ⟨a + i.val, by have := i.isLt; omega⟩

private theorem middleIndex_lower {m a b : ℕ} (i : Fin (m - b - a)) :
    a ≤ (middleIndex i).val := by
  simp [middleIndex]

private theorem middleIndex_upper {m a b : ℕ} (i : Fin (m - b - a)) :
    (middleIndex i).val < m - b := by
  have := i.isLt
  simp only [middleIndex]
  omega

private theorem midIndex_surjective_on {m a b : ℕ} {j : Fin m}
    (hlo : a ≤ j.val) (hhi : j.val < m-b) :
    ∃ i : Fin (m-b-a), middleIndex i = j := by
  refine ⟨⟨j.val-a, by omega⟩, Fin.ext ?_⟩
  simp only [middleIndex]
  omega

private theorem strict_on_middle {m a b : ℕ} {J : Finset ℕ} {p : Perm (Fin m)}
    (hmiddle : ∀ j, a < j → j < m-b → j ∉ J) (hp : HasCuts (· ∈ J) p) :
    StrictMono (fun i : Fin (m - b - a) => p (middleIndex i)) := by
  have hcuts : Wave50_8Necklace.DescentsWithin p J := fun {_ _} h hd =>
    (hp _ _ h.symm).mp hd
  have hblock := (Wave50_8Necklace.withinBlock_cutColor_iff J p).mpr hcuts
  intro i j hij
  apply hblock
  · change a + i.val < a + j.val
    exact Nat.add_lt_add_left hij _
  · unfold Wave50_8Necklace.cutColor
    apply congrArg Finset.card
    apply Finset.ext
    intro k
    rw [mem_filter, mem_filter]
    simp only [middleIndex]
    constructor
    · rintro ⟨hk, hki⟩
      exact ⟨hk, hki.trans (Nat.add_le_add_left hij.le _)⟩
    · rintro ⟨hk, hkj⟩
      refine ⟨hk, ?_⟩
      by_contra! hki
      have hmid := middleIndex_upper j
      exact hmiddle k (by change a + i.val < k at hki; omega) (hkj.trans_lt hmid) hk

private theorem eq_of_agree_on_fringe {m a b : ℕ} {J : Finset ℕ}
    {p q : Perm (Fin m)} (hp : HasCuts (· ∈ J) p) (hq : HasCuts (· ∈ J) q)
    (hmiddle : ∀ j, a < j → j < m-b → j ∉ J)
    (hc : ∀ i : Fin m, i.val < a ∨ m-b ≤ i.val → p i = q i) : p = q := by
  have transfer {p' q' : Perm (Fin m)}
      (agree : ∀ i : Fin m, i.val < a ∨ m-b ≤ i.val → p' i = q' i) :
      Set.range (fun i : Fin (m-b-a) => p' (middleIndex i)) ⊆
        Set.range (fun i : Fin (m-b-a) => q' (middleIndex i)) := by
    rintro _ ⟨i, rfl⟩
    let j := q'.symm (p' (middleIndex i))
    have hj : q' j = p' (middleIndex i) := q'.apply_symm_apply _
    have hlo := middleIndex_lower i
    have hhi := middleIndex_upper i
    have hin : a ≤ j.val ∧ j.val < m-b := by
      by_contra! ho
      have he := p'.injective ((agree j (by omega)).trans hj)
      have hv := congrArg Fin.val he
      omega
    obtain ⟨k, hk⟩ := midIndex_surjective_on hin.1 hin.2
    exact ⟨k, (congrArg q' hk).trans hj⟩
  have hrange := Set.Subset.antisymm (transfer hc) (transfer (fun i hi => (hc i hi).symm))
  have hmid := (strict_on_middle hmiddle hp).eq_of_range_eq (strict_on_middle hmiddle hq) hrange
  apply Equiv.ext
  intro i
  by_cases hi : i.val < a ∨ m-b ≤ i.val
  · exact hc i hi
  · obtain ⟨k, rfl⟩ := midIndex_surjective_on (a := a) (b := b) (j := i) (by omega) (by omega)
    exact congrFun hmid k

private def fringeIndex {m a b : ℕ} (ha : a ≤ m) (hb : b ≤ m)
    (i : Fin a ⊕ Fin b) : Fin m :=
  match i with
  | .inl j => Fin.castLE ha j
  | .inr j => ⟨m - b + j.val, by have := j.isLt; omega⟩

/-- The values on the fringe determine every remaining value in the increasing middle. -/
theorem beta_fringe_upper {m a b : ℕ} {J : Finset ℕ}
    (ha : a ≤ m) (hb : b ≤ m)
    (hmiddle : ∀ j, a < j → j < m-b → j ∉ J) : beta m J ≤ m ^ (a+b) := by
  let code (p : {p : Perm (Fin m) // HasCuts (· ∈ J) p}) (i : Fin a ⊕ Fin b) :=
    p.val (fringeIndex ha hb i)
  have hinj : Function.Injective code := by
    intro p q he
    apply Subtype.ext
    apply eq_of_agree_on_fringe p.property q.property hmiddle
    intro i hi
    rcases hi with hi | hi
    · let j : Fin a := ⟨i.val, hi⟩
      have hidx : fringeIndex ha hb (Sum.inl j) = i := Fin.ext rfl
      have e := congrFun he (Sum.inl j)
      change p.val (fringeIndex ha hb (Sum.inl j)) = q.val (fringeIndex ha hb (Sum.inl j)) at e
      rwa [hidx] at e
    · let j : Fin b := ⟨i.val-(m-b), by have := i.isLt; omega⟩
      have hidx : fringeIndex ha hb (Sum.inr j) = i := by
        apply Fin.ext
        change m - b + (i.val-(m-b)) = i.val
        omega
      have e := congrFun he (Sum.inr j)
      change p.val (fringeIndex ha hb (Sum.inr j)) = q.val (fringeIndex ha hb (Sum.inr j)) at e
      rwa [hidx] at e
  have hcard := Nat.card_le_card_of_injective _ hinj
  simpa [beta, Nat.card_fun, Nat.card_sum] using hcard

theorem beta_endpoint_upper {m : ℕ} (hm : 2 ≤ m) (left : Bool) :
    beta m {if left then 1 else m-1} ≤ m-1 := by
  classical
  let fringe : Fin m := if left then ⟨0, by omega⟩ else ⟨m-1, by omega⟩
  let other : Fin m := if left then ⟨1, by omega⟩ else ⟨m-2, by omega⟩
  let cuts := ({if left then 1 else m-1} : Finset ℕ)
  let A := {p : Perm (Fin m) // HasCuts (· ∈ cuts) p}
  have hvalue (p : A) : if left then 0 < (p.val fringe).val else (p.val fringe).val < m-1 := by
    cases left
    · have hp := (p.property other fringe (by simp [other, fringe]; omega)).mpr (by simp [cuts, fringe])
      have ho := (p.val other).isLt
      simp only [Bool.false_eq_true, ite_false]
      change (p.val fringe).val < (p.val other).val at hp
      omega
    · have hp := (p.property fringe other (by simp [other, fringe])).mpr (by simp [cuts, other])
      simp only [ite_true]
      change (p.val other).val < (p.val fringe).val at hp
      omega
  let encode (p : A) : Fin (m-1) :=
    ⟨if left then (p.val fringe).val-1 else (p.val fringe).val, by
      have hk := hvalue p
      have hl := (p.val fringe).isLt
      cases left
      · exact hk
      · simp only [ite_true] at hk ⊢
        omega⟩
  have hinj : Function.Injective encode := by
    intro p q he
    have hv := congrArg Fin.val he
    have hfr : p.val fringe = q.val fringe := by
      apply Fin.ext
      change (if left then (p.val fringe).val-1 else (p.val fringe).val) =
          (if left then (q.val fringe).val-1 else (q.val fringe).val) at hv
      have hp := hvalue p
      have hq := hvalue q
      cases left
      · exact hv
      · simp only [ite_true] at hv hp hq
        omega
    apply Subtype.ext
    cases left
    · apply eq_of_agree_on_fringe (a := 0) (b := 1) p.property q.property
      · intro j h0 hj
        simp [cuts]
        omega
      · intro i hi
        have he : i = fringe := by
          apply Fin.ext
          have hi' := i.isLt
          simp only [fringe, Bool.false_eq_true, ite_false]
          omega
        rwa [he]
    · apply eq_of_agree_on_fringe (a := 1) (b := 0) p.property q.property
      · intro j h0 hj
        simp [cuts]
        omega
      · intro i hi
        have he : i = fringe := by
          apply Fin.ext
          have hi' := i.isLt
          simp only [fringe, ite_true]
          omega
        rwa [he]
  exact (Nat.card_le_card_of_injective _ hinj).trans_eq (by simp)


open Wave50_8Shuffle (merge merge_perm merge_pairwise merge_inj card_schedules)
open Wave50_8DivisorLimit (scaledCuts mem_scaledCuts_iff)

private def region (w : List ℕ) (lo hi : ℕ) : List ℕ :=
  (w.filter fun i => lo ≤ i).filter fun i => i < hi

private theorem region_mem {w : List ℕ} {lo hi i : ℕ} :
    i ∈ region w lo hi ↔ i ∈ w ∧ lo ≤ i ∧ i < hi := by
  simp [region, and_comm]

private theorem region_perm {w : List ℕ} {n lo hi : ℕ} (hw : w.Perm (List.range n)) (hhi : hi ≤ n) :
    (region w lo hi).Perm (List.Ico lo hi) := by
  have hp := (hw.filter (fun i => lo ≤ i)).filter (fun i => i < hi)
  change (region w lo hi).Perm (region (List.range n) lo hi) at hp
  have he : region (List.range n) lo hi = List.Ico lo hi := by
    rw [← List.Ico.zero_bot, region, List.Ico.filter_le, List.Ico.filter_lt,
      max_eq_right (Nat.zero_le lo), min_eq_right hhi]
  exact he ▸ hp

private theorem region_pairwise {w : List ℕ} {I : Finset ℕ}
    (hw : w.Pairwise (respects (· ∈ I))) (lo hi : ℕ) :
    (region w lo hi).Pairwise (respects (· ∈ I)) :=
  (hw.filter _).filter _

private theorem cross_forward {w : List ℕ} {I : Finset ℕ} {a b c d : ℕ}
    (hg : b ≤ c) (hI : b = c → c ∉ I) :
    ∀ x ∈ region w a b, ∀ y ∈ region w c d, respects (· ∈ I) x y := by
  intro x hx y hy
  have hb := (region_mem.mp hx).2.2
  have hc := (region_mem.mp hy).2.1
  refine ⟨fun he => by omega, fun he => ?_⟩
  have hbc : b = c := by omega
  have hyc : y = c := by omega
  exact hyc.symm ▸ hI hbc

private theorem cross_reverse {w : List ℕ} {I : Finset ℕ} {a b c d : ℕ}
    (hg : b ≤ c) (hI : b = c → c ∈ I) :
    ∀ y ∈ region w c d, ∀ x ∈ region w a b, respects (· ∈ I) y x := by
  intro y hy x hx
  have hb := (region_mem.mp hx).2.2
  have hc := (region_mem.mp hy).2.1
  refine ⟨fun he => ?_, fun he => by omega⟩
  have hbc : b = c := by omega
  have hyc : y = c := by omega
  exact hyc.symm ▸ hI hbc

private theorem beta_of_shuffle_between {n : ℕ} {I : Finset ℕ} {A L R Z : List ℕ}
    (hperm : (A ++ ((L ++ R) ++ Z)).Perm (List.range n))
    (hpair : (A ++ ((L ++ R) ++ Z)).Pairwise (respects (· ∈ I)))
    (hcross : ∀ x ∈ L, ∀ y ∈ R, respects (· ∈ I) x y ∧ respects (· ∈ I) y x)
    (test : ℕ → Bool) (hleft : ∀ x ∈ L, test x = true) (hright : ∀ x ∈ R, test x = false) :
    (L.length + R.length).choose L.length ≤ beta n I := by
  let S := (univ : Finset (Fin (L.length + R.length))).powersetCard L.length
  let Y := {w : List ℕ // w.Perm (List.range n) ∧ w.Pairwise (respects (· ∈ I))}
  let : Finite Y := Finite.of_equiv _ (inverseWordsEquiv n (· ∈ I))
  have sized (s : S) : s.val.card = L.length := (mem_powersetCard.mp s.property).2
  let built (s : S) : List ℕ := A ++ (merge s.val L R ++ Z)
  have perm (s : S) : (merge s.val L R).Perm (L ++ R) := merge_perm (sized s) rfl rfl
  have respectsAll (s : S) : (built s).Pairwise (respects (· ∈ I)) := by
    obtain ⟨hA, hLRS, hcrossA⟩ := List.pairwise_append.mp hpair
    obtain ⟨hLR, hZ, hcrossZ⟩ := List.pairwise_append.mp hLRS
    obtain ⟨hL, hR, _⟩ := List.pairwise_append.mp hLR
    apply List.pairwise_append.mpr
    refine ⟨hA, List.pairwise_append.mpr ⟨merge_pairwise (sized s) rfl rfl hL hR hcross, hZ, ?_⟩, ?_⟩
    · intro x hx y hy
      exact hcrossZ x ((perm s).mem_iff.mp hx) y hy
    · intro x hx y hy
      exact hcrossA x hx y (((perm s).append_right Z).mem_iff.mp hy)
  let f (s : S) : Y :=
    ⟨built s, (((perm s).append_right Z).append_left A).trans hperm, respectsAll s⟩
  have hf : Function.Injective f := by
    intro s t he
    have hm : merge s.val L R = merge t.val L R :=
      (List.append_left_inj Z).mp ((List.append_right_inj A).mp (congrArg Subtype.val he))
    exact Subtype.ext (merge_inj test (sized s) (sized t) rfl rfl rfl rfl hleft hright
      hleft hright hm).1
  have hl := Nat.card_le_card_of_injective f hf
  change Nat.card S ≤ Nat.card Y at hl
  have hS : Nat.card S = (L.length + R.length).choose L.length := by
    simp [Nat.card_eq_fintype_card, S]
  rw [hS] at hl
  exact hl.trans_eq (Nat.card_congr (inverseWordsEquiv n (· ∈ I)).symm)


private theorem beta_interval_fringes {n u v x y : ℕ} {I : Finset ℕ}
    (huv : u < v) (hvx : v < x) (hxy : x < y) (hyn : y ≤ n)
    (hLeft : 0 < u → u ∈ I) (hRight : y < n → y ∈ I) (hV : v ∉ I) (hX : x ∉ I) :
    (u+(n-y)+(x-v)).choose (u+(n-y)) ≤ beta n I := by
  obtain ⟨p, hp⟩ := exists_hasCuts n (· ∈ I)
  let w := inverseWord p
  have hw := inverseWord_perm p
  have hwR := (pairwise_inverseWord _ p).mpr hp
  let L := region w 0 u
  let A := region w u v
  let B := region w v x
  let C := region w x y
  let R := region w y n
  have hl : L.Perm (List.Ico 0 u) := region_perm hw (by omega)
  have ha : A.Perm (List.Ico u v) := region_perm hw (by omega)
  have hb : B.Perm (List.Ico v x) := region_perm hw (by omega)
  have hc : C.Perm (List.Ico x y) := region_perm hw hyn
  have hr : R.Perm (List.Ico y n) := region_perm hw le_rfl
  have hordered : (L ++ (A ++ (B ++ (C ++ R)))).Perm (List.range n) := by
    have all := hl.append (ha.append (hb.append (hc.append hr)))
    rw [List.Ico.append_consecutive hxy.le hyn, List.Ico.append_consecutive hvx.le (by omega),
      List.Ico.append_consecutive huv.le (by omega), List.Ico.append_consecutive (Nat.zero_le u)
        (by omega), List.Ico.zero_bot] at all
    exact all
  have hperm : (A ++ (((L ++ R) ++ B) ++ C)).Perm (List.range n) := by
    calc
      (A ++ (((L ++ R) ++ B) ++ C)).Perm (L ++ (A ++ (R ++ (B ++ C)))) := by
        simpa only [List.append_assoc] using List.perm_append_comm_assoc A L (R ++ (B ++ C))
      (L ++ (A ++ (R ++ (B ++ C)))).Perm (L ++ (A ++ ((B ++ C) ++ R))) :=
        (List.perm_append_comm (l₁ := R) (l₂ := B ++ C)).append_left A |>.append_left L
      (L ++ (A ++ ((B ++ C) ++ R))).Perm (List.range n) := by simpa only [List.append_assoc] using hordered
  have hLR : (L ++ R).Pairwise (respects (· ∈ I)) :=
    List.pairwise_append.mpr ⟨region_pairwise hwR _ _, region_pairwise hwR _ _,
      cross_forward (by omega) (by omega)⟩
  have hAB : ∀ z ∈ A, ∀ t ∈ B, respects (· ∈ I) z t :=
    cross_forward le_rfl (fun _ => hV)
  have hBC : ∀ z ∈ B, ∀ t ∈ C, respects (· ∈ I) z t :=
    cross_forward le_rfl (fun _ => hX)
  have hLR_B : ∀ z ∈ L ++ R, ∀ t ∈ B,
      respects (· ∈ I) z t ∧ respects (· ∈ I) t z := by
    intro z hz t ht
    rcases List.mem_append.mp hz with hL | hR
    · exact ⟨cross_forward (by omega) (by omega) z hL t ht,
        cross_reverse (by omega) (by omega) t ht z hL⟩
    · exact ⟨cross_reverse (by omega) (by omega) z hR t ht,
        cross_forward (by omega) (by omega) t ht z hR⟩
  have hLR_C : ∀ z ∈ L ++ R, ∀ t ∈ C, respects (· ∈ I) z t := by
    intro z hz t ht
    rcases List.mem_append.mp hz with hL | hR
    · exact cross_forward (by omega) (by omega) z hL t ht
    · exact cross_reverse le_rfl (fun _ => hRight ((region_mem.mp hR).2.1.trans_lt
        (region_mem.mp hR).2.2)) z hR t ht
  have hA_LR : ∀ z ∈ A, ∀ t ∈ L ++ R, respects (· ∈ I) z t := by
    intro z hz t ht
    rcases List.mem_append.mp ht with hL | hR
    · exact cross_reverse le_rfl (fun _ => hLeft (Nat.zero_lt_of_lt (region_mem.mp hL).2.2))
        z hz t hL
    · exact cross_forward (by omega) (by omega) z hz t hR
  have hpair : (A ++ (((L ++ R) ++ B) ++ C)).Pairwise (respects (· ∈ I)) := by
    apply List.pairwise_append.mpr
    refine ⟨region_pairwise hwR _ _, List.pairwise_append.mpr ⟨?_, region_pairwise hwR _ _, ?_⟩, ?_⟩
    · exact List.pairwise_append.mpr ⟨hLR, region_pairwise hwR _ _, fun z hz t ht =>
        (hLR_B z hz t ht).1⟩
    · intro z hz t ht
      exact (List.mem_append.mp hz).elim (fun e => hLR_C z e t ht) (fun e => hBC z e t ht)
    · intro z hz t ht
      rcases List.mem_append.mp ht with h₁ | hC
      · exact (List.mem_append.mp h₁).elim (fun e => hA_LR z hz t e) (fun e => hAB z hz t e)
      · exact cross_forward hvx.le (by omega) z hz t hC
  let pred (i : ℕ) := decide (i < u ∨ y ≤ i)
  have hpredL : ∀ i ∈ L ++ R, pred i = true := by
    intro i hi
    apply decide_eq_true
    rcases List.mem_append.mp hi with hL | hR
    · exact Or.inl (region_mem.mp hL).2.2
    · exact Or.inr (region_mem.mp hR).2.1
  have hpredR : ∀ i ∈ B, pred i = false := by
    intro i hi
    have hb' := (region_mem.mp hi).2
    exact decide_eq_false (by omega)
  have result := beta_of_shuffle_between hperm hpair hLR_B pred hpredL hpredR
  simpa only [List.length_append, hl.length_eq, hr.length_eq, hb.length_eq, List.Ico.length,
    Nat.sub_zero, Nat.add_assoc] using result

/-- Shuffle the two fixed fringe orders with the middle interior. The first and last middle
blocks remain fixed at the extremes. -/
theorem beta_fringe_shuffle_lower {m d a b : ℕ} {I : Finset ℕ} (hd : 0 < d)
    (hm : a+b+3 ≤ m)
    (hmiddle : ∀ j, a < j → j < m-b → j ∉ scaledCuts d I)
    (hl : 0 < a → a ∈ scaledCuts d I)
    (hr : 0 < b → m-b ∈ scaledCuts d I) :
    (d*(m-2)).choose (d*(a+b)) ≤ beta (m*d) I := by
  let u := a*d
  let v := (a+1)*d
  let x := (m-b-1)*d
  let y := (m-b)*d
  have huv : u < v := Nat.mul_lt_mul_of_pos_right (by omega) hd
  have hvx : v < x := Nat.mul_lt_mul_of_pos_right (by omega) hd
  have hxy : x < y := Nat.mul_lt_mul_of_pos_right (by omega) hd
  have hyn : y ≤ m*d := Nat.mul_le_mul_right _ (by omega)
  have member (j : ℕ) : j*d ∈ I ↔ j ∈ scaledCuts d I := by
    rw [mem_scaledCuts_iff hd.ne', Nat.mul_comm]
  have hLeft (hu : 0 < u) : u ∈ I := (member a).mpr (hl (by
    by_contra! ha
    simp [u, show a = 0 by omega] at hu))
  have hRight (hy : y < m*d) : y ∈ I := (member (m-b)).mpr (hr (by
    by_contra! hb
    simp [y, show b = 0 by omega] at hy))
  have hV : v ∉ I := fun h => hmiddle _ (by omega) (by omega) ((member _).mp h)
  have hX : x ∉ I := fun h => hmiddle _ (by omega) (by omega) ((member _).mp h)
  have hfringe : u+(m*d-y) = d*(a+b) := by
    change a*d + (m*d-(m-b)*d) = d*(a+b)
    rw [← Nat.sub_mul, ← Nat.add_mul, Nat.mul_comm d]
    congr 2
    omega
  have htotal : u+(m*d-y)+(x-v) = d*(m-2) := by
    rw [hfringe]
    change d*(a+b) + ((m-b-1)*d-(a+1)*d) = d*(m-2)
    rw [← Nat.sub_mul, Nat.mul_comm d (a+b), ← Nat.add_mul, Nat.mul_comm d]
    congr 1
    omega
  rw [← htotal, ← hfringe]
  exact beta_interval_fringes huv hvx hxy hyn hLeft hRight hV hX

#print axioms beta_fringe_upper
#print axioms beta_endpoint_upper
#print axioms beta_fringe_shuffle_lower

end KiwiLean.Wave50_8
