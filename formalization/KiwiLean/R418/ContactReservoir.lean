import KiwiLean.R418.SingletonCriteriaBase
import KiwiLean.R418.ContactRows
import Mathlib.Order.Interval.Finset.Nat

/-! Opposite-side rows which exhaust neither end of their index order. -/
namespace KiwiLean.R418

open Finset
variable {ι : Type*} [LinearOrder ι]

/-- The selected indices in a two-column family of rows. -/
def rowDomain (a : ℕ × Fin 2 ↪ ι) (T : Set ℕ) : Set ι :=
  {x | ∃ i ∈ T, ∃ c, a (i,c) = x}

structure CutRows (ι : Type*) [LinearOrder ι] (L R : Set ι) (E : Finset ι) where
  pos : ℕ × Fin 2 ↪ ι
  down : StrictAnti (fun i => pos (i,0))
  up : StrictMono (fun i => pos (i,1))
  allLeft : ∀ i, pos (i,0) ∈ L
  allRight : ∀ i, pos (i,1) ∈ R
  separated : ∀ i j, pos (i,0) < pos (j,1)
  avoid : ∀ i c, pos (i,c) ∉ E

/-- Choose decreasing left terms and increasing right terms in the actual
index order, avoiding both finite directional contacts. No countability
or density assumption on the index order is needed here. -/
noncomputable def cutRows [NoMinOrder ι] [NoMaxOrder ι] (L R : Set ι)
    (lower : IsLowerSet L) (upper : IsUpperSet R) (hL : L.Nonempty) (hR : R.Nonempty)
    (E : Finset ι) : CutRows ι L R E := by
  classical
  let l := hL.choose
  let r := hR.choose
  let P := insert l (insert r E)
  have Pn : P.Nonempty := ⟨l,mem_insert_self ..⟩
  let u := P.min' Pn
  let v := P.max' Pn
  choose down hdown using (fun a : ι => exists_lt a)
  choose up hup using (fun a : ι => exists_gt a)
  let a (n : ℕ) := down^[n] (down u)
  let b (n : ℕ) := up^[n] (up v)
  have ha : StrictAnti a := strictAnti_nat_of_succ_lt (fun n => by
    change down^[n+1] (down u) < a n
    rw [Function.iterate_succ_apply']; exact hdown (a n))
  have hb : StrictMono b := strictMono_nat_of_lt_succ (fun n => by
    change b n < up^[n+1] (up v)
    rw [Function.iterate_succ_apply']; exact hup (b n))
  have alu n : a n < u := (ha.antitone (Nat.zero_le n)).trans_lt (hdown u)
  have bvl n : v < b n := (hup v).trans_le (hb.monotone (Nat.zero_le n))
  have uv : u ≤ v := (P.min'_le l (mem_insert_self ..)).trans (P.le_max' l (mem_insert_self ..))
  have cross i j : a i < b j := ((alu i).trans_le uv).trans (bvl j)
  let f (z : ℕ × Fin 2) := if z.2 = 0 then a z.1 else b z.1
  have inj : Function.Injective f := by
    rintro ⟨i,c⟩ ⟨j,d⟩ he
    change (if c=0 then a i else b i)=(if d=0 then a j else b j) at he
    by_cases hc : c = 0 <;> by_cases hd : d = 0
    · exact Prod.ext (ha.injective (by simpa only [ite_eq_left hc,ite_eq_left hd] using he)) (hc.trans hd.symm)
    · exact False.elim ((cross i j).ne (by simpa only [ite_eq_left hc,ite_eq_right hd] using he))
    · exact False.elim ((cross j i).ne (by simpa only [ite_eq_right hc,ite_eq_left hd] using he.symm))
    · have hcd : c=d := (Fin.eq_one_of_ne_zero c hc).trans (Fin.eq_one_of_ne_zero d hd).symm
      exact Prod.ext (hb.injective (by simpa only [ite_eq_right hc,ite_eq_right hd] using he)) hcd
  let p : ℕ × Fin 2 ↪ ι := ⟨f,inj⟩
  have p0 i : p (i,0) = a i := by simp [p,f]
  have p1 i : p (i,1) = b i := by simp [p,f]
  refine ⟨p,by simpa only [p0] using ha,by simpa only [p1] using hb,?_,?_,?_,?_⟩
  · intro j; rw [p0]; exact lower ((alu j).le.trans (P.min'_le l (mem_insert_self ..))) hL.choose_spec
  · intro j; rw [p1]; exact upper ((P.le_max' r (mem_insert_of_mem (mem_insert_self ..))).trans (bvl j).le) hR.choose_spec
  · intro i j; rw [p0,p1]; exact cross i j
  · intro i c H
    have H' : p (i,c) ∈ P := mem_insert_of_mem (mem_insert_of_mem H)
    by_cases hc : c = 0
    · subst c; rw [p0] at H'; exact (alu i).not_ge (P.min'_le _ H')
    · have h1 : c = 1 := Fin.eq_one_of_ne_zero c hc
      rw [h1,p1] at H'; exact (bvl i).not_ge (P.le_max' _ H')

namespace CutRows
variable {L R : Set ι} {E : Finset ι}

lemma inSides (C : CutRows ι L R E) (T : Set ℕ) : rowDomain C.pos T ⊆ L ∪ R := by
  rintro _ ⟨i,_,c,rfl⟩; by_cases h : c = 0
  · rw [h]; exact Or.inl (C.allLeft i)
  · have e : c = 1 := Fin.eq_one_of_ne_zero c h
    rw [e]; exact Or.inr (C.allRight i)

lemma left_infinite (C : CutRows ι L R E) {T : Set ℕ} (ht : T.Infinite) :
    (rowDomain C.pos T ∩ L).Infinite := by
  apply (ht.image C.down.injective.injOn).mono
  rintro _ ⟨i,hi,rfl⟩; exact ⟨⟨i,hi,0,rfl⟩,C.allLeft i⟩

lemma right_infinite (C : CutRows ι L R E) {T : Set ℕ} (ht : T.Infinite) (ds : Disjoint L R) :
    (rowDomain C.pos T \ L).Infinite := by
  apply (ht.image C.up.injective.injOn).mono
  rintro _ ⟨i,hi,rfl⟩; exact ⟨⟨i,hi,1,rfl⟩,fun h => (Set.disjoint_left.mp ds) h (C.allRight i)⟩

lemma endless (C : CutRows ι L R E) {T : Set ℕ} (ht : T.Infinite) : Endless (rowDomain C.pos T) := by
  obtain ⟨t,htt⟩ := ht.nonempty
  refine ⟨⟨_,t,htt,0,rfl⟩,?_⟩
  rintro _ ⟨i,hi,c,rfl⟩
  obtain ⟨j,hj,hij⟩ := ht.exists_gt i
  refine ⟨⟨C.pos (j,0),⟨j,hj,0,rfl⟩,?_⟩,⟨C.pos (j,1),⟨j,hj,1,rfl⟩,?_⟩⟩
  · by_cases hc : c = 0
    · subst c; exact C.down hij
    · have e : c = 1 := Fin.eq_one_of_ne_zero c hc
      rw [e]; exact C.separated _ _
  · by_cases hc : c = 0
    · subst c; exact C.separated _ _
    · have e : c = 1 := Fin.eq_one_of_ne_zero c hc
      rw [e]; exact C.up hij

#print axioms endless
end CutRows
end KiwiLean.R418
