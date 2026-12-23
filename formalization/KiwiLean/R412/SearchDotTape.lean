import KiwiLean.R412.SearchFractionCharge

/-! A true inner-product computation on a list of encoded rational
coordinate pairs. Numbers stay as finite bit strings from entry to exit.
Only the *specification* uses mathematical sums and rational values. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork

def zeroTape : Fraction := ⟨⟨false,[]⟩,[true]⟩

theorem zeroTape_ok : zeroTape.read=0 ∧ zeroTape.valid ∧ zeroTape.width=1 := ⟨rfl,show 0<1 by decide,rfl⟩

def evalPairs : List (Fraction×Fraction) → Fraction×ℕ
  | [] => (zeroTape,2)
  | (x,y)::tail =>
    let acc :=  evalPairs tail
    let m := mulQ x y
    let p := addQ m.1 acc.1
    (p.1,acc.2+m.2+p.2+6)

def sumPairs : List (Fraction×Fraction) → ℚ
  | [] => 0
  | (x,y)::tail => x.read*y.read+sumPairs tail

theorem pairs_read (l : List (Fraction×Fraction)) :
    (evalPairs l).1.valid ∧ (evalPairs l).1.read=sumPairs l := by
  induction l with
  | nil => exact ⟨zeroTape_ok.2.1,zeroTape_ok.1⟩
  | cons p l ih =>
    rcases p with ⟨a,b⟩
    exact ⟨addQ_valid .., (addQ_read (mulQ_valid ..) ih.1).trans (by rw [mulQ_read,ih.2]; rfl)⟩

/-- A semantic bound on all partials, with no claimed computation cost
as an input. Any suffix or singleton of a nodup index list is a set. -/
def PrefixCaps (w : ℕ) : List (Fraction×Fraction) → Prop
  | [] => True
  | (x,y)::l => x.width≤w ∧ y.width≤w ∧ Within w (x.read*y.read) ∧
    Within w (x.read*y.read+sumPairs l) ∧ PrefixCaps w l

theorem pairs_cost {w : ℕ} (hw : 1≤w) (l : List (Fraction×Fraction)) (C : PrefixCaps w l) :
    (evalPairs l).1.width≤w ∧ (evalPairs l).2≤2+l.length*(2*qUnit w+6) := by
  induction l with
  | nil => exact ⟨zeroTape_ok.2.2.le.trans hw,by simp [evalPairs]⟩
  | cons p l ih =>
    rcases p with ⟨x,y⟩
    obtain ⟨hx,hy,hxy,hs,hc⟩ := C
    obtain ⟨iwidth,icost⟩ := ih hc
    let r := evalPairs l
    let m := mulQ x y
    have hm : m.1.width≤w := mulQ_width hxy
    have mc : m.2≤qUnit w := mulQ_work x y hx hy
    have ac : (addQ m.1 r.1).2≤qUnit w := addQ_work _ _ hm iwidth
    have hsum : Within w (m.1.read+r.1.read) := by
      change Within w ((mulQ x y).1.read+(evalPairs l).1.read)
      rw [mulQ_read,(pairs_read l).2]; exact hs
    refine ⟨addQ_width (mulQ_valid ..) (pairs_read l).1 hsum,?_⟩
    change r.2+m.2+(addQ m.1 r.1).2+6≤2+(l.length+1)*(2*qUnit w+6)
    change r.2≤2+l.length*(2*qUnit w+6) at icost
    rw [Nat.succ_mul]; omega

section Indexed
open Finset
variable {I : Type} [DecidableEq I]

theorem sumPairs_map (g : I → Fraction×Fraction) (l : List I) (hn : l.Nodup) :
    sumPairs (l.map g)=∑ j ∈ l.toFinset,(g j).1.read*(g j).2.read := by
  induction l with
  | nil => simp [sumPairs]
  | cons j l ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp hn
    simp [sumPairs,Finset.sum_insert,ih nd,no]

theorem subset_gives_caps (g : I → Fraction×Fraction) (l : List I) (hn : l.Nodup) (w : ℕ)
    (dims : ∀j∈l,(g j).1.width≤w ∧ (g j).2.width≤w)
    (all : ∀S⊆l.toFinset,Within w (∑j∈S,(g j).1.read*(g j).2.read)) :
    PrefixCaps w (l.map g) := by
  induction l with
  | nil => trivial
  | cons j l ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp hn
    have sub : l.toFinset⊆(j::l).toFinset := by simp
    have hw := all {(j)} (by simp)
    have hs := all (j::l).toFinset (Subset.rfl)
    change _ ∧ _ ∧ _ ∧ _ ∧ _
    refine ⟨(dims j (by simp)).1,(dims j (by simp)).2,by simpa using hw,?_,
      ih nd (fun i hi => dims i (List.mem_cons_of_mem _ hi)) (fun S h => all S (h.trans sub))⟩
    rw [sumPairs_map g l nd]
    simpa [no] using hs

end Indexed
#print axioms pairs_read
#print axioms pairs_cost
#print axioms subset_gives_caps
end KiwiLean.R412.BitWork
