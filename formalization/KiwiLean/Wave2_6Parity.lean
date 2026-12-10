module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.Group.PiLex
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Parity and midpoint bounds for lattice polytopes with five nonvertices. -/

@[expose] public section
namespace KiwiLean.Wave2_6

open Finset

abbrev LatticePoint (d : ℕ) := Fin d → ℤ
abbrev ParitySignature (d : ℕ) := Fin d → ZMod 2

def latticeEmbed {d : ℕ} (z : LatticePoint d) : Fin d → ℝ := fun i => z i

theorem latticeEmbed_injective {d : ℕ} : Function.Injective (@latticeEmbed d) := by
  intro a b h
  funext i
  exact Int.cast_injective (α := ℝ) (congrFun h i)

def paritySignature {d : ℕ} (z : LatticePoint d) : ParitySignature d := fun i => z i

theorem paritySignature_add {d : ℕ} (a b : LatticePoint d) :
    paritySignature (a+b) = paritySignature a + paritySignature b := by
  funext i
  exact Int.cast_add (a i) (b i)

theorem paritySignature_add_self {d : ℕ} (r : ParitySignature d) : r+r=0 := by
  funext i
  change r i + r i = 0
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

def latticeMidpoint {d : ℕ} (a b : LatticePoint d) : LatticePoint d := fun i => (a i + b i) / 2

theorem latticeMidpoint_comm {d : ℕ} (a b : LatticePoint d) :
    latticeMidpoint a b = latticeMidpoint b a := by
  funext i
  simp only [latticeMidpoint, add_comm]

theorem twice_latticeMidpoint {d : ℕ} {a b : LatticePoint d}
    (h : paritySignature a = paritySignature b) :
    latticeMidpoint a b + latticeMidpoint a b = a+b := by
  funext i
  have hmod : a i % 2 = b i % 2 := (ZMod.intCast_eq_intCast_iff' (a i) (b i) 2).mp (congrFun h i)
  simp only [latticeMidpoint, Pi.add_apply]
  omega

theorem half_sum_injective {d : ℕ} {a b c : LatticePoint d}
    (hb : paritySignature a = paritySignature b) (hc : paritySignature a = paritySignature c)
    (he : latticeMidpoint a b = latticeMidpoint a c) : b = c := by
  have hs := twice_latticeMidpoint hb
  rw [he, twice_latticeMidpoint hc] at hs
  exact add_left_cancel hs.symm

theorem equal_midpoints_sum {d : ℕ} {a b c e : LatticePoint d}
    (hab : paritySignature a = paritySignature b) (hce : paritySignature c = paritySignature e)
    (he : latticeMidpoint a b = latticeMidpoint c e) : a+b = c+e := by
  have h := twice_latticeMidpoint hab
  rw [he, twice_latticeMidpoint hce] at h
  exact h.symm

/-- The lattice midpoint of two distinct same-parity points is a nonvertex of the convex set. -/
theorem midpoint_in_nonvertices {d : ℕ} (V X : Finset (LatticePoint d))
    {P : Set (Fin d → ℝ)} (hc : Convex ℝ P)
    (hext : P.extremePoints ℝ = latticeEmbed '' (V : Set (LatticePoint d)))
    (hlat : ∀ z, latticeEmbed z ∈ P ↔ z ∈ V ∨ z ∈ X)
    {a b : LatticePoint d} (ha : a ∈ V ∨ a ∈ X) (hb : b ∈ V ∨ b ∈ X)
    (hne : a ≠ b) (hp : paritySignature a = paritySignature b) : latticeMidpoint a b ∈ X := by
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  have hm : latticeEmbed (latticeMidpoint a b) = midpoint ℝ (latticeEmbed a) (latticeEmbed b) := by
    rw [midpoint_eq_smul_add]
    funext i
    have h := congrFun (twice_latticeMidpoint hp) i
    simp only [Pi.add_apply] at h
    change ((latticeMidpoint a b i : ℤ) : ℝ) = ⅟ (2 : ℝ) * ((a i : ℝ) + (b i : ℝ))
    have h' : ((latticeMidpoint a b i : ℤ) : ℝ) + (latticeMidpoint a b i : ℤ) =
        (a i : ℝ) + (b i : ℝ) := by exact_mod_cast h
    norm_num [invOf_eq_inv]
    linarith only [h']
  have ha' := (hlat a).mpr ha
  have hb' := (hlat b).mpr hb
  have hopen := midpoint_mem_openSegment (𝕜 := ℝ) (latticeEmbed a) (latticeEmbed b)
  have hmid : latticeEmbed (latticeMidpoint a b) ∈ P := hm ▸ hc.midpoint_mem ha' hb'
  rcases (hlat _).mp hmid with hv | hx
  · have he : latticeEmbed (latticeMidpoint a b) ∈ P.extremePoints ℝ := by
      rw [hext]
      exact ⟨_, hv, rfl⟩
    rw [hm] at he
    obtain ⟨hae,hbe⟩ := (mem_extremePoints.mp he).2 _ ha' _ hb' hopen
    exact False.elim (hne (latticeEmbed_injective (hae.trans hbe.symm)))
  · exact hx

def parityClass {d : ℕ} (V : Finset (LatticePoint d)) (r : ParitySignature d) : Finset (LatticePoint d) :=
  V.filter (fun v => paritySignature v = r)

def tripleSignatures {d : ℕ} (X : Finset (LatticePoint d)) : Finset (ParitySignature d) :=
  (X.powersetCard 3).image (fun A => ∑ x ∈ A, paritySignature x)

def MidpointClosed {d : ℕ} (V X : Finset (LatticePoint d)) : Prop :=
  ∀ ⦃a b⦄, (a ∈ V ∨ a ∈ X) → (b ∈ V ∨ b ∈ X) → a ≠ b →
    paritySignature a = paritySignature b → latticeMidpoint a b ∈ X

theorem midpointClosed_of_convex {d : ℕ} (V X : Finset (LatticePoint d))
    {P : Set (Fin d → ℝ)} (hc : Convex ℝ P)
    (hext : P.extremePoints ℝ = latticeEmbed '' (V : Set (LatticePoint d)))
    (hlat : ∀ z, latticeEmbed z ∈ P ↔ z ∈ V ∨ z ∈ X) :
    MidpointClosed V X := by
  intro a b ha hb hne hp
  exact midpoint_in_nonvertices V X hc hext hlat ha hb hne hp

/-- Two star families of midpoint pairs give at least (2s-3) different
points for a class of (s ge 2) vertices. -/
theorem class_card_le_four {d : ℕ} (V X : Finset (LatticePoint d))
    (hX : X.card = 5) (hmid : MidpointClosed V X) (r : ParitySignature d) :
    (parityClass V r).card ≤ 4 := by
  let S := parityClass V r
  by_cases hs : S.card ≤ 1
  · exact hs.trans (by decide)
  have hne : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨a,ha,hamin⟩ := exists_min_image S (fun x => toLex x) hne
  obtain ⟨b,hb,hbmax⟩ := exists_max_image S (fun x => toLex x) hne
  have hab : a ≠ b := by
    intro hab
    have huh : S ⊆ {a} := by
      intro u hu
      apply mem_singleton.mpr
      exact toLex.injective ((hbmax u hu).trans_eq (congrArg toLex hab.symm) |>.antisymm (hamin u hu))
    have hh := card_le_card huh
    simp at hh
    exact hs hh
  let A := S.erase a
  let B := A.erase b
  have hbA : b ∈ A := mem_erase.mpr ⟨hab.symm,hb⟩
  have hmS : ∀ ⦃a⦄, a ∈ S → a ∈ V ∧ paritySignature a = r := by
    intro a h
    exact mem_filter.mp h
  have hp {x y : LatticePoint d} (hx : x ∈ S) (hy : y ∈ S) :
      paritySignature x = paritySignature y := (hmS hx).2.trans (hmS hy).2.symm
  have hA : (A.image (latticeMidpoint a)).card = A.card :=
    card_image_of_injOn (fun _ hx _ hy he =>
      half_sum_injective (hp ha (mem_of_mem_erase hx)) (hp ha (mem_of_mem_erase hy)) he)
  have hB : (B.image (latticeMidpoint b)).card = B.card :=
    card_image_of_injOn (fun _ hx _ hy he => half_sum_injective
      (hp hb (mem_of_mem_erase (mem_of_mem_erase hx))) (hp hb (mem_of_mem_erase (mem_of_mem_erase hy))) he)
  have hinclA : A.image (latticeMidpoint a) ⊆ X := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact hmid (Or.inl (hmS ha).1) (Or.inl (hmS (mem_of_mem_erase hx)).1) (ne_of_mem_erase hx).symm
      (hp ha (mem_of_mem_erase hx))
  have hinclB : B.image (latticeMidpoint b) ⊆ X := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have hxS := mem_of_mem_erase (mem_of_mem_erase hx)
    exact hmid (Or.inl (hmS hb).1) (Or.inl (hmS hxS).1) (ne_of_mem_erase hx).symm (hp hb hxS)
  have hdis : Disjoint (A.image (latticeMidpoint a)) (B.image (latticeMidpoint b)) := by
    refine disjoint_left.mpr fun z hzA hzB => ?_
    obtain ⟨x,hx,he⟩ := mem_image.mp hzA
    obtain ⟨y,hy,he'⟩ := mem_image.mp hzB
    have hxS := mem_of_mem_erase hx
    have hyS := mem_of_mem_erase (mem_of_mem_erase hy)
    have hlt : toLex a < toLex y := (hamin y hyS).lt_of_ne
      (fun hh => (ne_of_mem_erase (mem_of_mem_erase hy)) (toLex.injective hh.symm))
    have hsum : toLex a + toLex x < toLex b + toLex y := by
      rw [add_comm (toLex b)]
      exact add_lt_add_of_lt_of_le hlt (hbmax x hxS)
    exact hsum.ne (congrArg toLex (equal_midpoints_sum (hp ha hxS) (hp hb hyS) (he.trans he'.symm)))
  have h := card_le_card (union_subset hinclA hinclB)
  rw [card_union_of_disjoint hdis, hA, hB, hX] at h
  have hcardA : A.card = S.card - 1 := card_erase_of_mem ha
  have hcardB : B.card = A.card - 1 := card_erase_of_mem hbA
  change S.card ≤ 4
  omega

theorem triangle_parity {d : ℕ} {a b c : LatticePoint d} {r : ParitySignature d}
    (ha : paritySignature a = r) (hb : paritySignature b = r) (hc : paritySignature c = r) :
    paritySignature (latticeMidpoint a b) + paritySignature (latticeMidpoint a c) +
      paritySignature (latticeMidpoint b c) = r := by
  have h0 := twice_latticeMidpoint (ha.trans hb.symm)
  have h1 := twice_latticeMidpoint (ha.trans hc.symm)
  have h2 := twice_latticeMidpoint (hb.trans hc.symm)
  have hsum : latticeMidpoint a b + latticeMidpoint a c + latticeMidpoint b c = a+b+c := by
    funext i
    have h0i := congrFun h0 i
    have h1i := congrFun h1 i
    have h2i := congrFun h2 i
    simp only [Pi.add_apply] at h0i h1i h2i ⊢
    omega
  have he := congrArg paritySignature hsum
  simpa only [paritySignature_add, ha, hb, hc, paritySignature_add_self, zero_add] using he

theorem class_mem_tripleSignatures {d : ℕ} {V X : Finset (LatticePoint d)}
    (hmid : MidpointClosed V X) {r : ParitySignature d} (hcard : 2 < (parityClass V r).card) :
    r ∈ tripleSignatures X := by
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := two_lt_card_iff.mp hcard
  obtain ⟨haV,haP⟩ := mem_filter.mp ha
  obtain ⟨hbV,hbP⟩ := mem_filter.mp hb
  obtain ⟨hcV,hcP⟩ := mem_filter.mp hc
  let x := latticeMidpoint a b
  let y := latticeMidpoint a c
  let z := latticeMidpoint b c
  have hx : x ∈ X := hmid (Or.inl haV) (Or.inl hbV) hab (haP.trans hbP.symm)
  have hy : y ∈ X := hmid (Or.inl haV) (Or.inl hcV) hac (haP.trans hcP.symm)
  have hz : z ∈ X := hmid (Or.inl hbV) (Or.inl hcV) hbc (hbP.trans hcP.symm)
  have hxy : x ≠ y := fun h => hbc (half_sum_injective (haP.trans hbP.symm) (haP.trans hcP.symm) h)
  have hxz : x ≠ z := fun h => hac (half_sum_injective (hbP.trans haP.symm) (hbP.trans hcP.symm)
    (by rw [latticeMidpoint_comm b a]; exact h))
  have hyz : y ≠ z := fun h => hab (half_sum_injective (hcP.trans haP.symm) (hcP.trans hbP.symm)
    (by rw [latticeMidpoint_comm c a, latticeMidpoint_comm c b]; exact h))
  refine mem_image.mpr ⟨{x,y,z}, mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
  · intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hz
  · exact card_eq_three.mpr ⟨x,y,z,hxy,hxz,hyz,rfl⟩
  · rw [sum_insert (by simp [hxy,hxz]), sum_insert (by simpa using hyz), sum_singleton]
    simpa only [add_assoc] using triangle_parity haP hbP hcP

private noncomputable def orderedLattice {d n : ℕ} (S : Finset (LatticePoint d)) (hS : S.card = n) :
    Fin n ↪o Lex (LatticePoint d) :=
  (S.map toLex.toEmbedding).orderEmbOfFin (by simpa using hS)

private theorem orderedLattice_mem {d n : ℕ} (S : Finset (LatticePoint d)) (hS : S.card = n)
    (i : Fin n) : ofLex (orderedLattice S hS i) ∈ S := by
  have h := orderEmbOfFin_mem (S.map toLex.toEmbedding) (by simpa using hS) i
  obtain ⟨a,ha,he⟩ := mem_map.mp h
  exact (congrArg ofLex he) ▸ ha

private theorem orderedLattice_unique {d n : ℕ} (S : Finset (LatticePoint d)) (hS : S.card = n)
    (f : Fin n → Lex (LatticePoint d)) (hf : StrictMono f)
    (hm : ∀ i, ofLex (f i) ∈ S) : f = orderedLattice S hS :=
  orderEmbOfFin_unique (by simpa using hS)
    (fun i => mem_map.mpr ⟨ofLex (f i), hm i, toLex_ofLex _⟩) hf

private theorem midpoint_lt_of_sum_lt {d : ℕ} {a b c e : LatticePoint d}
    (hab : paritySignature a = paritySignature b) (hce : paritySignature c = paritySignature e)
    (h : toLex a + toLex b < toLex c + toLex e) :
    toLex (latticeMidpoint a b) < toLex (latticeMidpoint c e) := by
  by_contra hnot
  have hle := le_of_not_gt hnot
  have hh := add_le_add hle hle
  change toLex (latticeMidpoint c e + latticeMidpoint c e) ≤
    toLex (latticeMidpoint a b + latticeMidpoint a b) at hh
  rw [twice_latticeMidpoint hce, twice_latticeMidpoint hab] at hh
  exact h.not_ge hh

private theorem mem_orderedLattice_range {d n : ℕ} (S : Finset (LatticePoint d))
    (hS : S.card = n) {x : LatticePoint d} (hx : x ∈ S) :
    ∃ i : Fin n, ofLex (orderedLattice S hS i) = x := by
  have h : toLex x ∈ Set.range (orderedLattice S hS) := by
    rw [orderedLattice, range_orderEmbOfFin]
    exact mem_map.mpr ⟨x,hx,rfl⟩
  obtain ⟨i,hi⟩ := h
  exact ⟨i, congrArg ofLex hi⟩

/-- A class of four determines its parity from the first three nonvertices
in lexicographic order. They represent all parities of its five midpoint locations. -/
private theorem class_four_structure {d : ℕ} {V X : Finset (LatticePoint d)}
    (hX : X.card = 5) (hmid : MidpointClosed V X) {r : ParitySignature d}
    (hS : (parityClass V r).card = 4) :
    r = paritySignature (ofLex (orderedLattice X hX 0)) +
      paritySignature (ofLex (orderedLattice X hX 1)) +
      paritySignature (ofLex (orderedLattice X hX 2)) ∧
      X.image paritySignature ⊆
        {paritySignature (ofLex (orderedLattice X hX 0)),
          paritySignature (ofLex (orderedLattice X hX 1)),
          paritySignature (ofLex (orderedLattice X hX 2))} := by
  let f (i : Fin 4) := ofLex (orderedLattice (parityClass V r) hS i)
  have hm (i : Fin 4) : f i ∈ V ∧ paritySignature (f i) = r :=
    mem_filter.mp (orderedLattice_mem (parityClass V r) hS i)
  have hp (i j : Fin 4) : paritySignature (f i) = paritySignature (f j) :=
    (hm i).2.trans (hm j).2.symm
  have hlt {i j : Fin 4} (hij : i < j) : toLex (f i) < toLex (f j) :=
    (orderedLattice _ hS).strictMono hij
  let w (i j : Fin 4) := latticeMidpoint (f i) (f j)
  have hwX {i j : Fin 4} (hij : i < j) : w i j ∈ X :=
    hmid (Or.inl (hm i).1) (Or.inl (hm j).1)
      (fun he => (hlt hij).ne (congrArg toLex he)) (hp i j)
  have hstepL (i : Fin 4) {j k : Fin 4} (hjk : j < k) : toLex (w i j) < toLex (w i k) :=
    midpoint_lt_of_sum_lt (hp i j) (hp i k) (add_lt_add_right (hlt hjk) _)
  have hstepR {i j : Fin 4} (hij : i < j) (k : Fin 4) : toLex (w i k) < toLex (w j k) :=
    midpoint_lt_of_sum_lt (hp i k) (hp j k) (add_lt_add_left (hlt hij) _)
  let g : Fin 5 → Lex (LatticePoint d) :=
    ![toLex (w 0 1), toLex (w 0 2), toLex (w 0 3), toLex (w 1 3), toLex (w 2 3)]
  have h01 : g 0 < g 1 := hstepL 0 (by decide : (1 : Fin 4) < 2)
  have h12 : g 1 < g 2 := hstepL 0 (by decide : (2 : Fin 4) < 3)
  have h23 : g 2 < g 3 := hstepR (by decide : (0 : Fin 4) < 1) 3
  have h34 : g 3 < g 4 := hstepR (by decide : (1 : Fin 4) < 2) 3
  have hg : StrictMono g := Fin.strictMono_iff_lt_succ.mpr (fun i => by
    fin_cases i
    · exact h01
    · exact h12
    · exact h23
    · exact h34)
  have hgX (i : Fin 5) : ofLex (g i) ∈ X := by
    fin_cases i
    · exact hwX (by decide : (0 : Fin 4) < 1)
    · exact hwX (by decide : (0 : Fin 4) < 2)
    · exact hwX (by decide : (0 : Fin 4) < 3)
    · exact hwX (by decide : (1 : Fin 4) < 3)
    · exact hwX (by decide : (2 : Fin 4) < 3)
  have hgEq : g = orderedLattice X hX := orderedLattice_unique X hX g hg hgX
  have hbetween1 : g 1 < toLex (w 1 2) := hstepR (by decide : (0 : Fin 4) < 1) 2
  have hbetween2 : toLex (w 1 2) < g 3 := hstepL 1 (by decide : (2 : Fin 4) < 3)
  obtain ⟨i,hi⟩ := mem_orderedLattice_range X hX (hwX (by decide : (1 : Fin 4) < 2))
  rw [← hgEq] at hi
  have hie : g i = toLex (w 1 2) := congrArg toLex hi
  have hcenter : w 1 2 = w 0 3 := by
    have hlow : (1 : Fin 5) < i := (hg.lt_iff_lt).mp (hie.symm ▸ hbetween1)
    have hhigh : i < (3 : Fin 5) := (hg.lt_iff_lt).mp (hie.symm ▸ hbetween2)
    have hi2 : i = 2 := by
      apply Fin.ext
      have hlow' : 1 < i.val := hlow
      have hhigh' : i.val < 3 := hhigh
      change i.val = 2
      omega
    rw [hi2] at hi
    exact hi.symm
  have hr := triangle_parity (hm 0).2 (hm 1).2 (hm 2).2
  change paritySignature (w 0 1) + paritySignature (w 0 2) + paritySignature (w 1 2) = r at hr
  rw [hcenter] at hr
  constructor
  · rw [← hgEq]
    exact hr.symm
  · have hs : f 1 + f 2 = f 0 + f 3 :=
      equal_midpoints_sum (hp 1 2) (hp 0 3) hcenter
    have hop (a b c e : Fin 4) (hsum : f a + f b + (f c + f e) = f 0 + f 3 + (f 0 + f 3)) :
        paritySignature (w a b) = paritySignature (w c e) := by
      have H : w a b + w c e = w 0 3 + w 0 3 := by
        have h1 := twice_latticeMidpoint (hp a b)
        have h2 := twice_latticeMidpoint (hp c e)
        have h3 := twice_latticeMidpoint (hp 0 3)
        funext i
        have h1i := congrFun h1 i
        have h2i := congrFun h2 i
        have h3i := congrFun h3 i
        have hsi := congrFun hsum i
        simp only [Pi.add_apply] at h1i h2i h3i hsi ⊢
        change latticeMidpoint (f a) (f b) i + latticeMidpoint (f c) (f e) i =
          latticeMidpoint (f 0) (f 3) i + latticeMidpoint (f 0) (f 3) i
        omega
      have h0 := congrArg paritySignature H
      simp only [paritySignature_add, paritySignature_add_self] at h0
      exact (add_left_cancel (h0.trans (paritySignature_add_self (paritySignature (w a b))).symm)).symm
    have hxw : paritySignature (w 0 1) = paritySignature (w 2 3) :=
      hop 0 1 2 3 (by calc
        _ = f 0 + f 3 + (f 1 + f 2) := by abel
        _ = _ := by rw [hs])
    have hyz : paritySignature (w 0 2) = paritySignature (w 1 3) :=
      hop 0 2 1 3 (by calc
        _ = f 0 + f 3 + (f 1 + f 2) := by abel
        _ = _ := by rw [hs])
    let F : Finset (ParitySignature d) :=
      {paritySignature (w 0 1),paritySignature (w 0 2),paritySignature (w 0 3)}
    have hfsub : X.image paritySignature ⊆ F := by
      intro x hx
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      obtain ⟨i,hi⟩ := mem_orderedLattice_range X hX hu
      rw [← hgEq] at hi
      rw [← hi]
      fin_cases i
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_insert_self _ _)
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
      · change paritySignature (w 1 3) ∈ F
        rw [← hyz]
        exact mem_insert_of_mem (mem_insert_self _ _)
      · change paritySignature (w 2 3) ∈ F
        rw [← hxw]
        exact mem_insert_self _ _
    rw [← hgEq]
    exact hfsub

theorem class_four_unique {d : ℕ} {V X : Finset (LatticePoint d)}
    (hX : X.card = 5) (hmid : MidpointClosed V X) {r s : ParitySignature d}
    (hr : (parityClass V r).card = 4) (hs : (parityClass V s).card = 4) : r = s :=
  (class_four_structure hX hmid hr).1.trans (class_four_structure hX hmid hs).1.symm

theorem nonvertex_parities_le_three_of_class_four {d : ℕ} {V X : Finset (LatticePoint d)}
    (hX : X.card = 5) (hmid : MidpointClosed V X) {r : ParitySignature d}
    (hr : (parityClass V r).card = 4) : (X.image paritySignature).card ≤ 3 := by
  apply (card_le_card (class_four_structure hX hmid hr).2).trans
  exact (card_insert_le _ _).trans (Nat.succ_le_succ
    ((card_insert_le _ _).trans_eq (by simp)))

/-- When there are exactly three nonvertex parities, they exclude the parity
of any four-point class in the midpoint-closed set. -/
theorem class_four_not_in_three_nonvertex_parities {d : ℕ} {V X : Finset (LatticePoint d)}
    (hX : X.card = 5) (hmid : MidpointClosed V X) {r : ParitySignature d}
    (hr : (parityClass V r).card = 4) (hthree : (X.image paritySignature).card = 3) :
    r ∉ X.image paritySignature := by
  let a := paritySignature (ofLex (orderedLattice X hX 0))
  let b := paritySignature (ofLex (orderedLattice X hX 1))
  let c := paritySignature (ofLex (orderedLattice X hX 2))
  obtain ⟨hxor,hsub⟩ := class_four_structure hX hmid hr
  change r = a+b+c at hxor
  change X.image paritySignature ⊆ ({a,b,c} : Finset _) at hsub
  have small {u v : ParitySignature d} (h : X.image paritySignature ⊆ {u,v}) : False := by
    have hs := (card_le_card h).trans (card_insert_le _ _)
    rw [hthree, card_singleton] at hs
    omega
  have cancel {u v w : ParitySignature d} (h : u = u+v+w) : v = w := by
    rw [add_assoc] at h
    have hz := add_left_cancel ((add_zero u).trans h)
    exact (add_left_cancel (hz.symm.trans (paritySignature_add_self v).symm)).symm
  intro hm
  have h := hsub hm
  simp only [mem_insert,mem_singleton] at h
  rcases h with ha | hb | hc
  · have he := cancel (ha.symm.trans hxor)
    exact small (by simpa [he] using hsub)
  · have he := cancel ((hb.symm.trans hxor).trans (by abel : a+b+c = b+a+c))
    exact small (by simpa [he] using hsub)
  · have he := cancel ((hc.symm.trans hxor).trans (by abel : a+b+c = c+a+b))
    exact small (by simpa [he] using hsub)

theorem class_card_le_three_of_four_le_parities {d : ℕ} {V X : Finset (LatticePoint d)}
    (hX : X.card = 5) (hmid : MidpointClosed V X) (hfour : 4 ≤ (X.image paritySignature).card)
    (r : ParitySignature d) : (parityClass V r).card ≤ 3 := by
  have hc := class_card_le_four V X hX hmid r
  by_contra! hlarge
  have h := nonvertex_parities_le_three_of_class_four hX hmid (show (parityClass V r).card = 4 by omega)
  omega

theorem vertex_card_eq_sum_classes {d : ℕ} (V : Finset (LatticePoint d)) :
    V.card = ∑ r : ParitySignature d, (parityClass V r).card :=
  card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)

private theorem sum_mem_indicator {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) :
    (∑ r : α, if r ∈ S then (1 : ℕ) else 0) = S.card := by
  rw [← sum_filter]
  simp

/-- Sum a classwise budget of two, with one additional place for each
excess signature and one removed place for each deficit signature. -/
theorem vertex_card_le_by_charges {d : ℕ} (V : Finset (LatticePoint d))
    (excess deficit : Finset (ParitySignature d))
    (h : ∀ r, (parityClass V r).card + (if r ∈ deficit then 1 else 0) ≤
      2 + (if r ∈ excess then 1 else 0)) :
    V.card + deficit.card ≤ 2^(d+1) + excess.card := by
  have H := sum_le_sum (s := (univ : Finset (ParitySignature d))) (fun r _ => h r)
  rw [sum_add_distrib, sum_add_distrib, ← vertex_card_eq_sum_classes,
    sum_mem_indicator, sum_mem_indicator, sum_const, nsmul_eq_mul, card_univ] at H
  simpa [Fintype.card_fun, ZMod.card, pow_succ] using H

private theorem vertex_card_upper_with_four_classes {d : ℕ} {V X : Finset (LatticePoint d)}
    (hX : X.card = 5) (hmid : MidpointClosed V X) :
    V.card ≤ 2^(d+1) + (tripleSignatures X).card + 1 := by
  let F := (univ : Finset (ParitySignature d)).filter (fun r => (parityClass V r).card = 4)
  have hF : F.card ≤ 1 := by
    by_contra! hn
    obtain ⟨r,s,hr,hs,hrs⟩ := one_lt_card_iff.mp hn
    exact hrs (class_four_unique hX hmid (mem_filter.mp hr).2 (mem_filter.mp hs).2)
  have H := sum_le_sum (s := (univ : Finset (ParitySignature d))) (fun r _ => show
      (parityClass V r).card ≤ 2 + (if r ∈ tripleSignatures X then 1 else 0) +
        (if r ∈ F then 1 else 0) from by
    have h₄ := class_card_le_four V X hX hmid r
    by_cases hr : 2 < (parityClass V r).card
    · have hsig := class_mem_tripleSignatures hmid hr
      have hf : r ∈ F ↔ (parityClass V r).card = 4 := by simp [F]
      by_cases he : (parityClass V r).card = 4
      · simp [hsig,hf.mpr he,he]
      · simp [hsig,mt hf.mp he]
        omega
    · omega)
  rw [sum_add_distrib, sum_add_distrib, ← vertex_card_eq_sum_classes,
    sum_mem_indicator, sum_mem_indicator, sum_const, nsmul_eq_mul, card_univ] at H
  have H' : V.card ≤ 2^(d+1) + (tripleSignatures X).card + F.card := by
    simpa [Fintype.card_fun, ZMod.card, pow_succ] using H
  omega

private theorem xor_three_mem {d : ℕ} (a b c x y z : ParitySignature d)
    (hx : x ∈ ({a,b,c} : Finset _)) (hy : y ∈ ({a,b,c} : Finset _))
    (hz : z ∈ ({a,b,c} : Finset _)) : x+y+z ∈ ({a,b,c,a+b+c} : Finset _) := by
  simp only [mem_insert,mem_singleton] at hx hy hz ⊢
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;> rcases hz with rfl|rfl|rfl <;>
    simp [paritySignature_add_self, add_comm, add_left_comm]

private theorem tripleSignatures_card_le_four {d : ℕ} (X : Finset (LatticePoint d))
    (hX : X.card = 5) (hfew : (X.image paritySignature).card ≤ 3) :
    (tripleSignatures X).card ≤ 4 := by
  let A := X.image paritySignature
  have hApos : 0 < A.card := card_pos.mpr ((card_pos.mp (by omega : 0 < X.card)).image _)
  have h : ∃ a b c : ParitySignature d, A ⊆ {a,b,c} := by
    rcases (show A.card = 1 ∨ A.card = 2 ∨ A.card = 3 by
      have hA : A.card ≤ 3 := hfew
      omega) with h|h|h
    · obtain ⟨a,he⟩ := card_eq_one.mp h
      exact ⟨a,a,a,by simp [he]⟩
    · obtain ⟨a,b,_,he⟩ := card_eq_two.mp h
      exact ⟨a,b,b,by simp [he]⟩
    · obtain ⟨a,b,c,_,_,_,he⟩ := card_eq_three.mp h
      exact ⟨a,b,c,he ▸ Subset.rfl⟩
  obtain ⟨a,b,c,hA⟩ := h
  let B : Finset (ParitySignature d) := {a,b,c,a+b+c}
  have hsub : tripleSignatures X ⊆ B := by
    intro r hr
    obtain ⟨Y,hY,rfl⟩ := mem_image.mp hr
    obtain ⟨hYsub,hYcard⟩ := mem_powersetCard.mp hY
    obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := card_eq_three.mp hYcard
    rw [sum_insert (by simp [hxy,hxz]), sum_insert (by simpa using hyz), sum_singleton, ← add_assoc]
    exact xor_three_mem a b c (paritySignature x) (paritySignature y) (paritySignature z)
      (hA (mem_image_of_mem _ (hYsub (by simp)))) (hA (mem_image_of_mem _ (hYsub (by simp))))
      (hA (mem_image_of_mem _ (hYsub (by simp))))
  apply (card_le_card hsub).trans
  dsimp [B]
  exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
    (Nat.succ_le_succ ((card_insert_le _ _).trans_eq (by simp)))))

/-- The sharp all-dimensional upper bound in the regime where the five
nonvertex points represent at most three parity signatures. -/
theorem vertex_card_le_sharp_of_le_three_parities {d : ℕ} {V X : Finset (LatticePoint d)}
    (hX : X.card = 5) (hmid : MidpointClosed V X)
    (hfew : (X.image paritySignature).card ≤ 3) : V.card ≤ 2^(d+1) + 5 := by
  have H := vertex_card_upper_with_four_classes hX hmid
  have H' := tripleSignatures_card_le_four X hX hfew
  omega

#print axioms vertex_card_le_sharp_of_le_three_parities

end KiwiLean.Wave2_6
