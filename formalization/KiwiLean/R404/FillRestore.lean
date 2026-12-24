import KiwiLean.R404.FillPatch

/-! # The finite masked experiment as one exterior event -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Fill
open Set Filter MeasureTheory Clock GPSLocal GPSLocal.Splice GPSMarks Bridge
open scoped Classical
variable {w u v : Config} {i j x y : Site} {r b s t : ℕ} {a : Bool}
variable {W A B : Finset Site} {R γ : ℝ}
open Snapshot

def lift (A : Finset Site) (r : ℕ) (E : Set Config) :=
  {w : Config | ∃ u ∈ E, EqOn u w (exposed A r)}

theorem lift_outside {E : Set Config} {L : Set Site} (fin : L.Finite)
    (read : ReadsColors L E) : Outside A r (lift A r E) := by
  refine ⟨L ∩ exposed A r,fin.inter_of_left _,?_,fun i hi _ hz => hz.2 i hi⟩
  have move {w v : Config} (same : EqOn w v (L ∩ exposed A r))
      (yes : w ∈ lift A r E) : v ∈ lift A r E := by
    obtain ⟨u,hu,eq⟩ := yes
    let z : Config := fun x => if x ∈ L then u x else v x
    have e : EqOn u z L := fun {x} hx => by simp [z,hx]
    refine ⟨z,(read e).mp hu,?_⟩
    intro x hx
    by_cases inL : x ∈ L
    · exact (e inL).symm.trans ((eq hx).trans (same ⟨inL,hx⟩))
    simp [z,inL]
  exact fun {_ _} h => ⟨move h,move h.symm⟩

def observe (A : Finset Site) (r t : ℕ) (S : Finset Index) (B : Finset Site) (γ p : ℝ)
    (n : ℕ) := lift A r (guard S B γ p n ∩ hit A t)

theorem observe_outside (A : Finset Site) (r t : ℕ) (S : Finset Index) (B : Finset Site)
    (γ p : ℝ) (n : ℕ) : Outside A r (observe A r t S B γ p n) := by
  have fin : (disks t A).Finite := A.finite_toSet.biUnion fun _ _ => finite_boxAround _ _
  apply lift_outside ((touch S p n).finite_toSet.union fin)
  intro w v eq
  apply and_congr
  · apply touch_reads
    intro z hz
    simp only [mask,eq (Or.inl hz)]
  apply forall₂_congr
  intro i hi
  exact physical_congr fun {_} hx => eq (Or.inr (mem_iUnion₂.mpr ⟨i,hi,hx.1⟩))

theorem restore (S : Finset Index) (k : ℕ) {p q : ℝ} (pos : 0 < p) (pq : p < q) (q1 : q < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ {A W B : Finset Site} {γ : ℝ} {r b s t n : ℕ} {u w : Config},
      W.card ≤ k → W ⊆ A → Clean A r b s t w →
      (4/3 + 2*((s+r:ℕ):ℝ))/meshRadius n < c/2 →
      (∀ i ∈ A, ∀ z ∈ boxAround i s, cell ⌊γ*meshRadius n⌋₊ z = cell ⌊γ*meshRadius n⌋₊ i) →
      EqOn u w (exposed W r) → u ∈ guard S B γ p n ∩ hit A t →
      w ∈ guard S B γ q n ∩ hit A t := by
  have small {p : ℝ} (pos : 0 < p) (pq : p < q) {r : ℕ} {A B : Finset Site} {γ : ℝ} {t n : ℕ} {u w : Config}
      (eq : EqOn u w (exposed ∅ r)) (yes : u ∈ guard S B γ p n ∩ hit A t) :
      w ∈ guard S B γ q n ∩ hit A t := by
    have same : u = w := funext fun _ => eq (by simp [exposed])
    subst w
    have sub : guard S B γ p n ⊆ guard S B γ q n := by
      unfold guard
      rw [test_preimage,test_preimage]
      exact preimage_mono (preimage_mono (monotone_tests S ⟨pos,pq.trans q1⟩ ⟨pos.trans pq,q1⟩ pq.le))
    exact ⟨sub yes.1,yes.2⟩
  induction k generalizing p with
  | zero =>
    refine ⟨1,zero_lt_one,?_⟩
    intro A W B γ r b s t n u w card _ _ _ _ eq yes
    have empty : W = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero card)
    subst W
    exact small pos pq eq yes
  | succ k ih =>
    obtain ⟨d,pd,dq⟩ := exists_between pq
    obtain ⟨a,ap,run⟩ := ih (pos.trans pd) dq
    obtain ⟨c,cp,one⟩ := robust S pos pd (dq.trans q1)
    refine ⟨min a c,lt_min ap cp,?_⟩
    intro A W B γ r b s t n u w card sub C fine single eq yes
    rcases W.eq_empty_or_nonempty with empty|⟨i,hi⟩
    · subst W
      exact small pos pq eq yes
    obtain ⟨H,restored,keep⟩ := C.step hi sub eq yes.2
    have grd := one (γ:=γ) (a:=n) (B:=B) H (fine.trans_le (by gcongr;exact min_le_right _ _))
      (single i (sub hi)) yes.1
    exact run (W:=W.erase i) (by rw [Finset.card_erase_of_mem hi];omega)
      ((Finset.erase_subset _ _).trans sub) C (fine.trans_le (by gcongr;exact min_le_left _ _))
      single restored ⟨grd,keep⟩

#print axioms observe_outside
#print axioms restore
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Fill
