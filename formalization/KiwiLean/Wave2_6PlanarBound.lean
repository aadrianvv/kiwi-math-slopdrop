module
public import KiwiLean.Wave2_6Parity
import Mathlib.Algebra.Order.Group.PiLex
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

@[expose] public section
namespace KiwiLean.Wave2_6
open Finset
open scoped BigOperators

theorem union_midpoint_closed {d : ℕ} {V X : Finset (LatticePoint d)}
    (hmid : MidpointClosed V X) : MidpointClosed (V ∪ X) X := by
  intro a b ha hb hne hpar
  exact hmid (by simpa [or_assoc] using ha) (by simpa [or_assoc] using hb) hne hpar

theorem two_parities_of_closed_nontrivial {d : ℕ} {V X : Finset (LatticePoint d)}
    (hX : 1 < X.card) (hmid : MidpointClosed V X) :
    ∃ a ∈ X, ∃ b ∈ X, paritySignature a ≠ paritySignature b := by
  classical
  by_contra! h
  have hn : X.Nonempty := card_pos.mp (by omega)
  obtain ⟨a,ha,haMin⟩ := exists_min_image X (fun x => toLex x) hn
  have hEr : (X.erase a).Nonempty := card_pos.mp (by rw [card_erase_of_mem ha]; omega)
  obtain ⟨b,hb,hbMin⟩ := exists_min_image (X.erase a) (fun x => toLex x) hEr
  have hbX := mem_of_mem_erase hb
  have hab : a ≠ b := (ne_of_mem_erase hb).symm
  have hp := h _ ha _ hbX
  let m := latticeMidpoint a b
  have hm : m ∈ X := hmid (Or.inr ha) (Or.inr hbX) hab hp
  have hsum : toLex m + toLex m = toLex a + toLex b :=
    congrArg toLex (twice_latticeMidpoint hp)
  have hlt : toLex a < toLex b := (haMin _ hbX).lt_of_ne (fun he => hab (toLex.injective he))
  have ham : toLex a < toLex m := by
    by_contra! h
    exact (not_lt_of_ge (hsum.symm.trans_le (add_le_add (le_of_not_gt h) (le_of_not_gt h))))
      (add_lt_add_right hlt (toLex a))
  have hmb : toLex m < toLex b := by
    by_contra! h
    exact (not_lt_of_ge ((add_le_add (le_of_not_gt h) (le_of_not_gt h)).trans_eq hsum))
      (add_lt_add_left hlt (toLex b))
  exact hmb.not_ge (hbMin _ (mem_erase.mpr ⟨fun he => ham.ne (congrArg toLex he.symm),hm⟩))

theorem dimension_two_card_of_small_classes (V X : Finset (LatticePoint 2))
    (hX : X.card = 5) (hdis : Disjoint V X)
    (hClass : ∀ r : ParitySignature 2, (parityClass (V∪X) r).card ≤ 3) : V.card ≤ 7 := by
  have hSum : (V∪X).card = ∑ r : ParitySignature 2, (parityClass (V∪X) r).card := by
    symm
    exact sum_card_fiberwise_eq_card_filter _ _ paritySignature |>.trans
      (by simp)
  have H := calc
    (V∪X).card = ∑ r : ParitySignature 2, (parityClass (V∪X) r).card := hSum
    _ ≤ ∑ _ : ParitySignature 2, 3 := sum_le_sum (fun r _ => hClass r)
    _ = 12 := by decide
  rw [card_union_of_disjoint hdis,hX] at H
  omega

#print axioms two_parities_of_closed_nontrivial
#print axioms dimension_two_card_of_small_classes

/-- When all five nonvertices lie on one line, at most two contacts can
lie on each side. The statement only uses integral midpoint closure. -/
theorem plane_side_le_two (V X : Finset (LatticePoint 2)) (hX : 1 < X.card)
    (hmid : MidpointClosed V X) (F : LatticePoint 2 → ℝ)
    (hF : ∀ a b, paritySignature a = paritySignature b →
       F (latticeMidpoint a b) + F (latticeMidpoint a b) = F a + F b)
    {c : ℝ} (hline : ∀ x ∈ X, F x = c) : (V.filter (fun v => F v < c)).card ≤ 2 := by
  classical
  let S := V.filter (fun v => F v < c)
  obtain ⟨a,ha,b,hb,hab⟩ := two_parities_of_closed_nontrivial hX hmid
  have hinj : Set.InjOn paritySignature (S : Set (LatticePoint 2)) := by
    intro u hu v hv e
    by_contra hn
    obtain ⟨huV,huF⟩ := mem_filter.mp (show u ∈ S from hu)
    obtain ⟨hvV,hvF⟩ := mem_filter.mp (show v ∈ S from hv)
    have hX' := hline _ (hmid (Or.inl huV) (Or.inl hvV) hn e)
    have H := hF u v e
    linarith only [huF,hvF,hX',H]
  have hno (x : LatticePoint 2) (hx : x ∈ X) (v : LatticePoint 2) (hv : v ∈ S) :
      paritySignature v ≠ paritySignature x := by
    intro hp
    obtain ⟨hvV,hvF⟩ := mem_filter.mp hv
    have he := hline x hx
    have hne : v ≠ x := fun e => (ne_of_lt hvF) ((congrArg F e).trans he)
    have hmx := hline _ (hmid (Or.inl hvV) (Or.inr hx) hne hp)
    have H := hF v x hp
    linarith only [hmx,H,he,hvF]
  let R := ((univ : Finset (ParitySignature 2)).erase (paritySignature a)).erase (paritySignature b)
  have he : S.image paritySignature ⊆ R := by
    intro r hr
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hr
    exact mem_erase.mpr ⟨hno b hb v hv,mem_erase.mpr ⟨hno a ha v hv, mem_univ _⟩⟩
  have hR : R.card = 2 := by
    dsimp [R]
    rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm,mem_univ _⟩),
        card_erase_of_mem (mem_univ _)]
    decide
  change S.card ≤ 2
  calc
    S.card = (S.image paritySignature).card := (card_image_of_injOn hinj).symm
    _ ≤ R.card := card_le_card he
    _ = 2 := hR

#print axioms plane_side_le_two

/-- The extra geometric condition possessed by tightened contact points, and
by actual lattice polygon vertices. -/
def StrictExposures (V : Finset (LatticePoint 2)) : Prop :=
  ∀ v ∈ V, ∃ f : (Fin 2 → ℝ) →ₗ[ℝ] ℝ, ∀ w ∈ V, w ≠ v →
    f (latticeEmbed w) < f (latticeEmbed v)

private theorem plane_affine_fiber_le_two (V : Finset (LatticePoint 2))
    (hV : StrictExposures V) (F : ℝ → ℝ → ℝ) (c : ℝ) (i : Fin 2)
    (hinj : ∀ a b : LatticePoint 2, F (a 0) (a 1) = c → F (b 0) (b 1) = c → a i = b i → a=b)
    (hinterp : ∀ a b v : LatticePoint 2, F (a 0) (a 1) = c → F (b 0) (b 1) = c →
      F (v 0) (v 1) = c → ∀ t : ℝ, a i < b i →
      (v i:ℝ) = (1-t)*(a i:ℝ)+t*(b i:ℝ) →
      latticeEmbed v = (1-t) • latticeEmbed a + t • latticeEmbed b) :
    (V.filter (fun v => F (v 0) (v 1) = c)).card ≤ 2 := by
  classical
  let S := V.filter (fun v => F (v 0) (v 1) = c)
  change S.card ≤ 2
  by_contra! h
  have hn : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨a,ha,haMin⟩ := exists_min_image S (fun x => x i) hn
  obtain ⟨b,hb,hbMax⟩ := exists_max_image S (fun x => x i) hn
  have hsubset : ¬ S ⊆ {a,b} := fun H =>
    (not_lt_of_ge ((card_le_card H).trans card_le_two)) h
  obtain ⟨v,hv,hvne⟩ := not_subset.mp hsubset
  have hve : v ≠ a ∧ v ≠ b := by simpa using hvne
  obtain ⟨haV,haF⟩ := mem_filter.mp ha
  obtain ⟨hbV,hbF⟩ := mem_filter.mp hb
  obtain ⟨hvV,hvF⟩ := mem_filter.mp hv
  have hav : a i < v i := (haMin _ hv).lt_of_ne (fun he => hve.1 (hinj _ _ hvF haF he.symm))
  have hvb : v i < b i := (hbMax _ hv).lt_of_ne (fun he => hve.2 (hinj _ _ hvF hbF he))
  have hab : a i < b i := hav.trans hvb
  have H (a b : ℤ) (h : a < b) : 0 < (b:ℝ)-(a:ℝ) := sub_pos.mpr (by exact_mod_cast h)
  let t : ℝ := ((v i:ℝ)-(a i:ℝ))/((b i:ℝ)-(a i:ℝ))
  have ht0 : 0 ≤ t := div_nonneg (H _ _ hav).le (H _ _ hab).le
  have ht1 : t ≤ 1 := (div_le_iff₀ (H _ _ hab)).mpr (by
    simp only [one_mul]; exact sub_le_sub_right (by exact_mod_cast hvb.le) _)
  have he : (v i:ℝ) = (1-t)*(a i:ℝ)+t*(b i:ℝ) := by
    dsimp [t]
    have hn' := (H _ _ hab).ne'
    field_simp
    ring
  have hgeo := hinterp _ _ _ haF hbF hvF t hab he
  obtain ⟨f,hf⟩ := hV v hvV
  have H1 := hf a haV hve.1.symm
  have H2 := hf b hbV hve.2.symm
  have E := congrArg f hgeo
  simp only [map_add,map_smul,smul_eq_mul] at E
  have hh1 := mul_le_mul_of_nonneg_left H1.le (sub_nonneg.mpr ht1)
  have hh2 := mul_le_mul_of_nonneg_left H2.le ht0
  by_cases hzero : t = 0
  · rw [hzero] at E
    linarith only [E,H1]
  · have hh2' := mul_lt_mul_of_pos_left H2 (ht0.lt_of_ne (Ne.symm hzero))
    linarith only [E,hh1,hh2']

/-- Planar points on a nonconstant affine level with strict exposure can
include at most the two endpoints of their segment on that line. -/
theorem plane_line_le_two (V : Finset (LatticePoint 2)) (hV : StrictExposures V)
    (α β c : ℝ) (hn : α ≠ 0 ∨ β ≠ 0) :
    (V.filter (fun v => α*(v 0:ℝ)+β*(v 1:ℝ) = c)).card ≤ 2 := by
  rcases hn with h | h
  · apply plane_affine_fiber_le_two V hV (fun x y => α*x+β*y) c 1
    · intro a b ha hb he
      have hh : (a 1:ℝ) = (b 1:ℝ) := by exact_mod_cast he
      have hx : (a 0:ℝ) = (b 0:ℝ) := by
        apply mul_left_cancel₀ h
        linarith only [ha,hb,congrArg (β * ·) hh]
      funext i
      fin_cases i
      · exact_mod_cast hx
      · exact he
    · intro a b v ha hb hv t _ he
      have hx : (v 0:ℝ) = (1-t)*(a 0:ℝ)+t*(b 0:ℝ) := by
        apply mul_left_cancel₀ h
        nlinarith only [ha,hb,hv,congrArg (β * ·) he,congrArg ((1-t)* ·) ha,congrArg (t * ·) hb]
      funext i
      fin_cases i
      · exact hx
      · exact he
  · apply plane_affine_fiber_le_two V hV (fun x y => α*x+β*y) c 0
    · intro a b ha hb he
      have hh : (a 0:ℝ) = (b 0:ℝ) := by exact_mod_cast he
      have hy : (a 1:ℝ) = (b 1:ℝ) := by
        apply mul_left_cancel₀ h
        linarith only [ha,hb,congrArg (α * ·) hh]
      funext i
      fin_cases i
      · exact he
      · exact_mod_cast hy
    · intro a b v ha hb hv t _ he
      have hy : (v 1:ℝ) = (1-t)*(a 1:ℝ)+t*(b 1:ℝ) := by
        apply mul_left_cancel₀ h
        nlinarith only [ha,hb,hv,congrArg (α * ·) he,congrArg ((1-t)* ·) ha,congrArg (t * ·) hb]
      funext i
      fin_cases i
      · exact he
      · exact hy

#print axioms plane_line_le_two

theorem plane_collinear_nonvertices_bound (V X : Finset (LatticePoint 2)) (hX : 1 < X.card)
    (hmid : MidpointClosed V X) (hV : StrictExposures V)
    (α β c : ℝ) (hn : α ≠ 0 ∨ β ≠ 0)
    (hline : ∀ x ∈ X, α*(x 0:ℝ)+β*(x 1:ℝ) = c) : V.card ≤ 6 := by
  classical
  let F (v : LatticePoint 2) := α*(v 0:ℝ)+β*(v 1:ℝ)
  have he (a b : LatticePoint 2) (h : paritySignature a = paritySignature b) :
      F (latticeMidpoint a b) + F (latticeMidpoint a b) = F a + F b := by
    have H₀ := congrFun (twice_latticeMidpoint h) 0
    have H₁ := congrFun (twice_latticeMidpoint h) 1
    have e₀ : (latticeMidpoint a b 0:ℝ)+(latticeMidpoint a b 0:ℝ) = (a 0:ℝ)+(b 0:ℝ) := by
      exact_mod_cast H₀
    have e₁ : (latticeMidpoint a b 1:ℝ)+(latticeMidpoint a b 1:ℝ) = (a 1:ℝ)+(b 1:ℝ) := by
      exact_mod_cast H₁
    dsimp [F]
    linarith only [congrArg (α*·) e₀,congrArg (β*·) e₁]
  let Lo := V.filter (fun v => F v < c)
  let Eq := V.filter (fun v => F v = c)
  let Hi := V.filter (fun v => c < F v)
  have hl : Lo.card ≤ 2 := plane_side_le_two V X hX hmid F he hline
  have hm : Eq.card ≤ 2 := plane_line_le_two V hV α β c hn
  have hh : Hi.card ≤ 2 := by
    simpa [Hi,neg_lt_neg_iff] using plane_side_le_two V X hX hmid (fun v => -F v)
      (fun a b hp => by linarith only [he a b hp]) (c := -c)
      (fun x hx => congrArg Neg.neg (hline x hx))
  have hs : V ⊆ Lo ∪ Eq ∪ Hi := by
    intro v hv
    rcases lt_trichotomy (F v) c with h|h|h
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hv,h⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hv,h⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hv,h⟩)
  have H := (card_le_card hs).trans (card_union_le _ _)
  have H' := card_union_le Lo Eq
  omega

#print axioms plane_collinear_nonvertices_bound

/-- In a class of four points, all five available nonvertices are used by
the two extreme stars. The remaining midpoint must coincide with the
one between the lexicographically outermost pair. -/
theorem four_same_parity_midpoints {V X W : Finset (LatticePoint 2)}
    (hmid : MidpointClosed V X) (hX : X.card = 5)
    (hW : W ⊆ V ∪ X) (h4 : W.card = 4)
    (hParity : ∀ a ∈ W, ∀ b ∈ W, paritySignature a = paritySignature b) :
    ∃ a b c d : LatticePoint 2, W = {a,b,c,d} ∧ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧
      b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ a+d = b+c ∧
      X = {latticeMidpoint a b,latticeMidpoint a c,latticeMidpoint a d,
        latticeMidpoint b d,latticeMidpoint c d} := by
  classical
  have hn : W.Nonempty := card_pos.mp (by omega)
  obtain ⟨a,ha,haMin⟩ := exists_min_image W (fun x => toLex x) hn
  obtain ⟨d,hd,hdMax⟩ := exists_max_image W (fun x => toLex x) hn
  have had : a ≠ d := by
    intro he
    have hu : W ⊆ {a} := by
      intro u hu
      exact mem_singleton.mpr (toLex.injective ((hdMax _ hu).trans_eq (congrArg toLex he.symm)
        |>.antisymm (haMin _ hu)))
    have hh := card_le_card hu
    simp [h4] at hh
  let R := (W.erase a).erase d
  have hdE : d ∈ W.erase a := mem_erase.mpr ⟨had.symm,hd⟩
  have hR : R.card = 2 := by rw [card_erase_of_mem hdE,card_erase_of_mem ha,h4]
  obtain ⟨b,c,hbc,hRc⟩ := card_eq_two.mp hR
  have hbR : b ∈ R := by rw [hRc]; simp
  have hcR : c ∈ R := by rw [hRc]; simp
  have hb := mem_of_mem_erase (mem_of_mem_erase hbR)
  have hc := mem_of_mem_erase (mem_of_mem_erase hcR)
  have hab := (ne_of_mem_erase (mem_of_mem_erase hbR)).symm
  have hac := (ne_of_mem_erase (mem_of_mem_erase hcR)).symm
  have hbd := ne_of_mem_erase hbR
  have hcd := ne_of_mem_erase hcR
  have hWlist : W = {a,b,c,d} := by
    have he : insert d R = W.erase a := insert_erase hdE
    have h' : W = insert a (insert d R) := by rw [he,insert_erase ha]
    rw [h',hRc]
    ext u
    simp only [mem_insert,mem_singleton]
    tauto
  have mid (u) (hu : u ∈ W) (v) (hv : v ∈ W) (h : u ≠ v) : latticeMidpoint u v ∈ X := by
    exact hmid (mem_union.mp (hW hu)) (mem_union.mp (hW hv)) h (hParity _ hu _ hv)
  let A := (W.erase a).image (latticeMidpoint a)
  let D := R.image (latticeMidpoint d)
  have hAcard : A.card = 3 := by
    rw [card_image_of_injOn (f := latticeMidpoint a) (fun u hu v hv e =>
      half_sum_injective (hParity _ ha _ (mem_of_mem_erase hu))
        (hParity _ ha _ (mem_of_mem_erase hv)) e),card_erase_of_mem ha,h4]
  have hDcard : D.card = 2 := by
    rw [card_image_of_injOn (f := latticeMidpoint d) (fun u hu v hv e =>
      half_sum_injective (hParity _ hd _ (mem_of_mem_erase (mem_of_mem_erase hu)))
        (hParity _ hd _ (mem_of_mem_erase (mem_of_mem_erase hv))) e),hR]
  have hdis : Disjoint A D := by
    refine disjoint_left.mpr fun _ hA hD => ?_
    obtain ⟨u,hu,eu⟩ := mem_image.mp hA
    obtain ⟨v,hv,ev⟩ := mem_image.mp hD
    have huW := mem_of_mem_erase hu
    have hvW := mem_of_mem_erase (mem_of_mem_erase hv)
    have hlt : toLex a < toLex v := (haMin _ hvW).lt_of_ne
      (fun hh => (ne_of_mem_erase (mem_of_mem_erase hv)) (toLex.injective hh.symm))
    have hsum : toLex a + toLex u < toLex d + toLex v := by
      rw [add_comm (toLex d)]
      exact add_lt_add_of_lt_of_le hlt (hdMax _ huW)
    exact hsum.ne (congrArg toLex (equal_midpoints_sum (hParity _ ha _ huW)
      (hParity _ hd _ hvW) (eu.trans ev.symm)))
  have heX : X = A ∪ D := by
    symm
    apply eq_of_subset_of_card_le _ (by rw [card_union_of_disjoint hdis,hAcard,hDcard,hX])
    apply union_subset
    · rintro _ h
      obtain ⟨u,hu,rfl⟩ := mem_image.mp h
      exact mid _ ha _ (mem_of_mem_erase hu) (ne_of_mem_erase hu).symm
    · rintro _ h
      obtain ⟨u,hu,rfl⟩ := mem_image.mp h
      exact mid _ hd _ (mem_of_mem_erase (mem_of_mem_erase hu)) (ne_of_mem_erase hu).symm
  have heW : W.erase a = {b,c,d} := by
    rw [← insert_erase hdE]
    change insert d R = _
    rw [hRc]
    ext u
    simp only [mem_insert,mem_singleton]
    tauto
  have hXlist :
      X = {latticeMidpoint a b,latticeMidpoint a c,latticeMidpoint a d,
        latticeMidpoint b d,latticeMidpoint c d} := by
    rw [heX]
    change (W.erase a).image (latticeMidpoint a) ∪ R.image (latticeMidpoint d) = _
    rw [heW,hRc]
    ext u
    simp only [image_insert,image_singleton,mem_union,mem_insert,mem_singleton]
    rw [latticeMidpoint_comm d b,latticeMidpoint_comm d c]
    tauto
  have hs : latticeMidpoint b c = latticeMidpoint a d := by
    have HM := mid _ hb _ hc hbc
    rw [hXlist] at HM
    simp only [mem_insert,mem_singleton] at HM
    rcases HM with h | h | h | h | h
    · rw [latticeMidpoint_comm a b] at h
      exact False.elim (hac (half_sum_injective (hParity _ hb _ ha) (hParity _ hb _ hc) h.symm))
    · rw [latticeMidpoint_comm b c,latticeMidpoint_comm a c] at h
      exact False.elim (hab (half_sum_injective (hParity _ hc _ ha) (hParity _ hc _ hb) h.symm))
    · exact h
    · exact False.elim (hcd (half_sum_injective (hParity _ hb _ hc) (hParity _ hb _ hd) h))
    · rw [latticeMidpoint_comm b c] at h
      exact False.elim (hbd (half_sum_injective (hParity _ hc _ hb) (hParity _ hc _ hd) h))
  exact ⟨a,b,c,d,hWlist,hab,hac,had,hbc,hbd,hcd,
    equal_midpoints_sum (hParity _ ha _ hd) (hParity _ hb _ hc) hs.symm,hXlist⟩

#print axioms four_same_parity_midpoints

def crossIndices : Finset (ℤ × ℤ) := {(1,0),(0,1),(1,1),(2,1),(1,2)}

def gridPoint (a u v : LatticePoint 2) (p : ℤ × ℤ) : LatticePoint 2 :=
  fun i => a i + p.1*u i + p.2*v i

private theorem gridPoint_injective (a u v : LatticePoint 2)
    (hdet : u 0*v 1 - u 1*v 0 ≠ 0) : Function.Injective (gridPoint a u v) := by
  intro p q e
  have E₀ : a 0+p.1*u 0+p.2*v 0 = a 0+q.1*u 0+q.2*v 0 := congrFun e 0
  have E₁ : a 1+p.1*u 1+p.2*v 1 = a 1+q.1*u 1+q.2*v 1 := congrFun e 1
  apply Prod.ext
  · have H : (u 0*v 1-u 1*v 0)*(p.1-q.1) = 0 := by
      linear_combination (v 1)*E₀ - (v 0)*E₁
    exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left hdet)
  · have H : (u 0*v 1-u 1*v 0)*(p.2-q.2) = 0 := by
      linear_combination (u 0)*E₁ - (u 1)*E₀
    exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left hdet)

private theorem gridPoint_balance (a u v : LatticePoint 2)
    (p q r s : ℤ × ℤ) :
    gridPoint a u v p + gridPoint a u v q = gridPoint a u v r + gridPoint a u v s →
      gridPoint a u v (p.1+q.1,p.2+q.2) = gridPoint a u v (r.1+s.1,r.2+s.2) := by
  intro h
  funext i
  have H := congrFun h i
  simp only [Pi.add_apply,gridPoint] at H ⊢
  linear_combination H

private theorem cross_no_diagonal_half :
    ∀ p : crossIndices, ¬ ((p.val.1+p.val.1,p.val.2+p.val.2) = ((1,1):ℤ×ℤ)) := by decide +kernel

private theorem cross_vertical_pairs :
    ∀ p q : crossIndices,
      q.val = (p.val.1,p.val.2+1) → p.val = (1,0) ∨ p.val = (1,1) := by decide +kernel

private theorem cross_horizontal_pairs :
    ∀ p q : crossIndices,
      q.val = (p.val.1+1,p.val.2) → p.val = (0,1) ∨ p.val = (1,1) := by decide +kernel

/-- In a nondegenerate cross, the two signatures on the arms cannot
contain further contacts. This is a finite calculation in normalized
coordinates, not a bounded scan of possible lattice polygons. -/
theorem planar_cross_arm_caps (V X : Finset (LatticePoint 2))
    (hmid : MidpointClosed V X)
    (a u v : LatticePoint 2) (hdet : u 0*v 1-u 1*v 0 ≠ 0)
    (hX : X = crossIndices.image (gridPoint a u v))
    (hu : paritySignature (gridPoint a u v (1,0)) = paritySignature (gridPoint a u v (1,2)))
    (hv : paritySignature (gridPoint a u v (0,1)) = paritySignature (gridPoint a u v (2,1))) :
    let r := paritySignature (gridPoint a u v (1,0))
    let s := paritySignature (gridPoint a u v (0,1))
    r ≠ s ∧ (parityClass (V∪X) r).card ≤ 2 ∧ (parityClass (V∪X) s).card ≤ 2 := by
  classical
  intro r s
  let G := gridPoint a u v
  have gi := gridPoint_injective a u v hdet
  have hmem (p : ℤ × ℤ) (hp : p ∈ crossIndices) : G p ∈ X := by
    rw [hX]
    exact mem_image_of_mem _ hp
  have hp0 := hmem (1,0) (by decide)
  have hp1 := hmem (1,2) (by decide)
  have hq0 := hmem (0,1) (by decide)
  have hq1 := hmem (2,1) (by decide)
  have hrs : r ≠ s := by
    intro hp
    have H := hmid (Or.inr hp0) (Or.inr hq0) (fun he => by
      have z := gi he
      simp at z) hp
    rw [hX] at H
    obtain ⟨p,hp',he⟩ := mem_image.mp H
    have H2 := twice_latticeMidpoint hp
    rw [← he] at H2
    have H3 := gi (gridPoint_balance a u v p p (1,0) (0,1) H2)
    exact cross_no_diagonal_half ⟨p,hp'⟩ H3
  have hm (z x : LatticePoint 2) (hz : z ∈ V ∨ z ∈ X) (hx : x ∈ X)
      (hne : z ≠ x) (hp : paritySignature z = paritySignature x) :
      ∃ p ∈ crossIndices, G p + G p = z+x := by
    have H := hmid hz (Or.inr hx) hne hp
    rw [hX] at H
    obtain ⟨p,hp',he⟩ := mem_image.mp H
    refine ⟨p,hp',?_⟩
    change gridPoint a u v p + gridPoint a u v p = _
    rw [he]
    exact twice_latticeMidpoint hp
  have hrsub : parityClass (V∪X) r ⊆ {G (1,0),G (1,2)} := by
    intro z hz
    obtain ⟨hz',hp⟩ := mem_filter.mp hz
    by_cases h0 : z = G (1,0)
    · simp [h0]
    by_cases h1 : z = G (1,2)
    · simp [h1]
    obtain ⟨p,hp',e⟩ := hm z _ (mem_union.mp hz') hp0 h0 hp
    obtain ⟨q,hq',e'⟩ := hm z _ (mem_union.mp hz') hp1 h1 (hp.trans hu)
    have H : G q + G q + G (1,0) = G p + G p + G (1,2) := by rw [e,e']; abel
    have E : (q.1+q.1,q.2+q.2) = (p.1+p.1,p.2+p.2+2) := by
      apply gi
      funext i
      have H' := congrFun H i
      simp only [Pi.add_apply, G, gridPoint] at H' ⊢
      linear_combination H'
    have eqq : q = (p.1,p.2+1) := Prod.ext (by have := congrArg Prod.fst E; omega)
      (by have := congrArg Prod.snd E; omega)
    rcases cross_vertical_pairs ⟨p,hp'⟩ ⟨q,hq'⟩ eqq with rfl | rfl
    · exact (h0 (add_right_cancel e.symm)).elim
    · have hGeo : G (1,1)+G (1,1) = G (1,2)+G (1,0) := by
        funext i
        simp [G,gridPoint]
        ring
      exact (h1 (add_right_cancel (e.symm.trans hGeo))).elim
  have hssub : parityClass (V∪X) s ⊆ {G (0,1),G (2,1)} := by
    intro z hz
    obtain ⟨hz',hp⟩ := mem_filter.mp hz
    by_cases h0 : z = G (0,1)
    · simp [h0]
    by_cases h1 : z = G (2,1)
    · simp [h1]
    obtain ⟨p,hp',e⟩ := hm z _ (mem_union.mp hz') hq0 h0 hp
    obtain ⟨q,hq',e'⟩ := hm z _ (mem_union.mp hz') hq1 h1 (hp.trans hv)
    have H : G q + G q + G (0,1) = G p + G p + G (2,1) := by rw [e,e']; abel
    have E : (q.1+q.1,q.2+q.2) = (p.1+p.1+2,p.2+p.2) := by
      apply gi
      funext i
      have H' := congrFun H i
      simp only [Pi.add_apply,G,gridPoint] at H' ⊢
      linear_combination H'
    have eqq : q = (p.1+1,p.2) := Prod.ext (by have := congrArg Prod.fst E; omega)
      (by have := congrArg Prod.snd E; omega)
    rcases cross_horizontal_pairs ⟨p,hp'⟩ ⟨q,hq'⟩ eqq with rfl | rfl
    · exact (h0 (add_right_cancel e.symm)).elim
    · have hGeo : G (1,1)+G (1,1) = G (2,1)+G (0,1) := by
        funext i
        simp [G,gridPoint]
        ring
      exact (h1 (add_right_cancel (e.symm.trans hGeo))).elim
  exact ⟨hrs,(card_le_card hrsub).trans card_le_two,(card_le_card hssub).trans card_le_two⟩

#print axioms planar_cross_arm_caps

private theorem plane_bound_of_two_small_classes {V X : Finset (LatticePoint 2)}
    (hX : X.card = 5) (hdis : Disjoint V X) (hmid : MidpointClosed V X)
    {r s : ParitySignature 2} (hrs : r ≠ s)
    (hr : (parityClass (V∪X) r).card ≤ 2) (hs : (parityClass (V∪X) s).card ≤ 2) :
    V.card ≤ 7 := by
  classical
  let f (z : ParitySignature 2) := (parityClass (V∪X) z).card
  let T := (univ : Finset (ParitySignature 2)).erase r
  let R := T.erase s
  have hT : s ∈ T := mem_erase.mpr ⟨hrs.symm,mem_univ _⟩
  have hR : R.card = 2 := by
    dsimp [R,T]
    rw [card_erase_of_mem hT,card_erase_of_mem (mem_univ _)]
    decide
  have hsum : (V∪X).card = ∑ z, f z := by
    symm
    exact sum_card_fiberwise_eq_card_filter _ _ paritySignature |>.trans (by simp)
  have he : (∑ z ∈ R, f z) + f s + f r = ∑ z, f z := by
    rw [sum_erase_add _ _ hT, sum_erase_add _ _ (mem_univ r)]
  have hb : ∑ z ∈ R, f z ≤ 8 := by
    calc
      _ ≤ ∑ _ ∈ R, (4:ℕ) := sum_le_sum (fun z _ =>
        class_card_le_four (V∪X) X hX (union_midpoint_closed hmid) z)
      _ = _ := by simp [hR]
  rw [← he,card_union_of_disjoint hdis,hX] at hsum
  change f r ≤ 2 at hr
  change f s ≤ 2 at hs
  omega

private theorem grid_midpoint {x y : LatticePoint 2} (h : paritySignature x = paritySignature y)
    (a u v : LatticePoint 2) (p q r : ℤ × ℤ)
    (hx : x = gridPoint a u v p) (hy : y = gridPoint a u v q)
    (hr : p.1+q.1=2*r.1 ∧ p.2+q.2=2*r.2) :
    latticeMidpoint x y = gridPoint a u v r := by
  have H := twice_latticeMidpoint h
  subst x
  subst y
  funext i
  have E := congrFun H i
  simp only [Pi.add_apply,gridPoint] at E ⊢
  have E' : 2 * latticeMidpoint (gridPoint a u v p) (gridPoint a u v q) i =
      2 * (a i+r.1*u i+r.2*v i) := by
    linear_combination E + (u i)*hr.1 + (v i)*hr.2
  omega

private theorem grid_parity_shift2 (a u v : LatticePoint 2) (p : ℤ × ℤ) :
    paritySignature (gridPoint a u v (p.1,p.2+2)) = paritySignature (gridPoint a u v p) ∧
    paritySignature (gridPoint a u v (p.1+2,p.2)) = paritySignature (gridPoint a u v p) := by
  have h1 : gridPoint a u v (p.1,p.2+2) = gridPoint a u v p+(v+v) := by
    funext i
    simp only [Pi.add_apply,gridPoint]
    ring
  have h2 : gridPoint a u v (p.1+2,p.2) = gridPoint a u v p+(u+u) := by
    funext i
    simp only [Pi.add_apply,gridPoint]
    ring
  rw [h1,h2]
  simp only [paritySignature_add,paritySignature_add_self,add_zero,and_self]

theorem plane_contact_bound (V X : Finset (LatticePoint 2))
    (hX : X.card = 5) (hdis : Disjoint V X) (hmid : MidpointClosed V X)
    (hV : StrictExposures V) : V.card ≤ 7 := by
  classical
  by_cases h : ∀ r : ParitySignature 2, (parityClass (V∪X) r).card ≤ 3
  · exact dimension_two_card_of_small_classes V X hX hdis h
  push Not at h
  obtain ⟨r,hr⟩ := h
  let W := parityClass (V∪X) r
  have hw : W ⊆ V ∪ X := filter_subset _ _
  have hw4 : W.card = 4 := by
    have H := class_card_le_four (V∪X) X hX (union_midpoint_closed hmid) r
    change 3 < W.card at hr
    change W.card ≤ 4 at H
    omega
  have hP (x y : LatticePoint 2) (hx : x ∈ W) (hy : y ∈ W) :=
    (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  obtain ⟨a,b,c,d,hwlist,hab,hac,_,_,_,_,hbal,hXm⟩ :=
    four_same_parity_midpoints hmid hX hw hw4 (fun x hx y hy => hP x y hx hy)
  have haw : a ∈ W := by rw [hwlist]; simp
  have hbw : b ∈ W := by rw [hwlist]; simp
  have hcw : c ∈ W := by rw [hwlist]; simp
  have hdw : d ∈ W := by rw [hwlist]; simp
  let u := latticeMidpoint a b-a
  let v := latticeMidpoint a c-a
  let G := gridPoint a u v
  have ha0 : a = G (0,0) := by funext i; simp [G,gridPoint]
  have hb0 : b = G (2,0) := by
    funext i
    have H := congrFun (twice_latticeMidpoint (hP a b haw hbw)) i
    simp only [Pi.add_apply] at H
    simp only [G,gridPoint,u,Pi.sub_apply]
    omega
  have hc0 : c = G (0,2) := by
    funext i
    have H := congrFun (twice_latticeMidpoint (hP a c haw hcw)) i
    simp only [Pi.add_apply] at H
    simp only [G,gridPoint,v,Pi.sub_apply]
    omega
  have hd0 : d = G (2,2) := by
    funext i
    have H := congrFun hbal i
    rw [hb0,hc0] at H
    simp only [Pi.add_apply,G,gridPoint] at H ⊢
    omega
  have eab : latticeMidpoint a b = G (1,0) :=
    grid_midpoint (hP a b haw hbw) a u v (0,0) (2,0) (1,0) ha0 hb0 (by decide)
  have eac : latticeMidpoint a c = G (0,1) :=
    grid_midpoint (hP a c haw hcw) a u v (0,0) (0,2) (0,1) ha0 hc0 (by decide)
  have ead : latticeMidpoint a d = G (1,1) :=
    grid_midpoint (hP a d haw hdw) a u v (0,0) (2,2) (1,1) ha0 hd0 (by decide)
  have ebd : latticeMidpoint b d = G (2,1) :=
    grid_midpoint (hP b d hbw hdw) a u v (2,0) (2,2) (2,1) hb0 hd0 (by decide)
  have ecd : latticeMidpoint c d = G (1,2) :=
    grid_midpoint (hP c d hcw hdw) a u v (0,2) (2,2) (1,2) hc0 hd0 (by decide)
  have hXg : X = crossIndices.image G := by
    rw [hXm,eab,eac,ead,ebd,ecd]
    simp only [crossIndices,image_insert,image_singleton]
  by_cases hn : u 0*v 1 - u 1*v 0 = 0
  · have hnu : u ≠ 0 := by
      intro hz
      have He : G (2,0) = a := by rw [show G (2,0) = gridPoint a u v (2,0) from rfl,hz]; funext k; simp [gridPoint]
      exact hab (hb0.trans He).symm
    let α : ℝ := -(u 1:ℝ)
    let β : ℝ := u 0
    have hn' : α ≠ 0 ∨ β ≠ 0 := by
      by_contra! h
      have H1 : u 1 = 0 := by exact_mod_cast (neg_eq_zero.mp h.1)
      have hh : (u 0:ℝ) = 0 := h.2
      have H0 : u 0 = 0 := by exact_mod_cast hh
      apply hnu
      funext i
      fin_cases i
      · exact H0
      · exact H1
    have hm (x : LatticePoint 2) (hx : x ∈ X) :
        α*(x 0:ℝ)+β*(x 1:ℝ) = α*(a 0:ℝ)+β*(a 1:ℝ) := by
      rw [hXg] at hx
      obtain ⟨p,_,rfl⟩ := mem_image.mp hx
      have H : (u 0:ℝ)*(v 1:ℝ) - (u 1:ℝ)*(v 0:ℝ) = 0 := by exact_mod_cast hn
      simp only [α,β,G,gridPoint,Int.cast_add,Int.cast_mul]
      linear_combination (p.2:ℝ)*H
    exact (plane_collinear_nonvertices_bound V X (by omega) hmid hV α β _ hn' hm).trans (by decide)
  · obtain ⟨he,h1,h2⟩ := planar_cross_arm_caps V X hmid a u v hn hXg
      (grid_parity_shift2 a u v (1,0)).1.symm
      (grid_parity_shift2 a u v (0,1)).2.symm
    exact plane_bound_of_two_small_classes hX hdis hmid he h1 h2

#print axioms plane_contact_bound
end KiwiLean.Wave2_6
