import KiwiLean.R412.SearchTapeReportStore
import KiwiLean.R412.SearchMetadataOrdinalDesk
import KiwiLean.R412.SearchTerminalCarrierDisplay
import KiwiLean.R412.SearchTapePaintPages
import KiwiLean.R412.SearchTerminalCutCosts

/-! Actual report and paint accessors converted to the finite ordinals
used by the terminal using the already stored bidirectional books.
All three visits (read input key, report lookup, canonicalize word)
are charged. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option linter.unusedSectionVars false
namespace KiwiLean.R412.BitWork
open Routing.Diagram.Search.StaticMeter Perturbation.Exact Bump.Exact
open Adaptive
variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]

def ordinalPaid₂ {A B C : Type} (a : FinBook A) (b : FinBook B) (k : ℕ) (f : A→B→C×ℕ)
    (i : a.Id) (j : b.Id) : C×ℕ :=
  let x:=a.fetch k i;let y:=b.fetch k j;let z:=f x.1 y.1
  (z.1,x.2+y.2+z.2+3)

theorem ordinalPaid₂_value {A B C : Type} [DecidableEq A] [DecidableEq B] (a : FinBook A) (b : FinBook B)
    (k : ℕ) (f : A→B→C×ℕ) (i : a.Id) (j : b.Id) :
    (ordinalPaid₂ a b k f i j).1=(f (a.equiv i) (b.equiv j)).1 := by
  simp only [ordinalPaid₂,(a.fetch_spec k i).1,(b.fetch_spec k j).1]

def ordinalPaid₁ {A C : Type} (a : FinBook A) (k : ℕ) (f : A→C×ℕ) (i : a.Id) : C×ℕ :=
  let x:=a.fetch k i;let z:=f x.1
  (z.1,x.2+z.2+2)

theorem ordinalPaid₁_value {A C : Type} [DecidableEq A] (a : FinBook A)
    (k : ℕ) (f : A→C×ℕ) (i : a.Id) :
    (ordinalPaid₁ a k f i).1=(f (a.equiv i)).1 := by
  simp only [ordinalPaid₁,(a.fetch_spec k i).1]

def normalizedRead (q : Fraction×ℕ) : Fraction×ℕ :=
  let p:=pack q.1
  (p.1,q.2+p.2+3)

theorem normalizedRead_spec (q : Fraction×ℕ) :
    CertifiedTape (normalizedRead q).1 ∧ (normalizedRead q).1.read=q.1.read :=
  ⟨certified_pack _,pack_read _⟩

theorem ordinalPaid₂_fee {A B C : Type} [DecidableEq A] [DecidableEq B] (a : FinBook A) (b : FinBook B)
    (k L : ℕ) (f : A→B→C×ℕ) (h : ∀ i j,(f i j).2≤L) (i : a.Id) (j : b.Id) :
    (ordinalPaid₂ a b k f i j).2≤(3*a.data.length+2)*(k+1)+k+3+(3*b.data.length+2)*(k+1)+k+3+L+3 := by
  have P:=(a.fetch_spec k i).2
  have Q:=(b.fetch_spec k j).2
  have T:=h (a.fetch k i).1 (b.fetch k j).1
  unfold ordinalPaid₂
  dsimp only
  omega

theorem ordinalPaid₁_fee {A C : Type} [DecidableEq A] (a : FinBook A)
    (k L : ℕ) (f : A→C×ℕ) (h : ∀ i,(f i).2≤L) (i : a.Id) :
    (ordinalPaid₁ a k f i).2≤(3*a.data.length+2)*(k+1)+k+3+L+2 := by
  have P:=(a.fetch_spec k i).2
  have T:=h (a.fetch k i).1
  unfold ordinalPaid₁
  dsimp only
  omega

theorem normalizedRead_fee (q : Fraction×ℕ) (W K : ℕ) (hw : q.1.width≤W) (hk : q.2≤K) :
    PaidBound (W+1) (K+invBill W+3) (normalizedRead q) := by
  have P:=(pack_window q.1).trans (Nat.add_le_add_right hw 1)
  have Q:=pack_charge q.1 W hw
  refine ⟨P,?_⟩
  unfold normalizedRead
  dsimp only
  omega

namespace ReportStore
variable (xs : FinBook X) (es : FinBook E) (w : ℕ) (r : ReportStore X E)
  (eq : X→X→Bool×ℕ) (edge : E→E→Bool×ℕ)

def ordinalDist (x y : xs.Id) := normalizedRead (ordinalPaid₂ xs xs w (r.distance eq) x y)
def ordinalScore (e : es.Id) (x : xs.Id) := normalizedRead (ordinalPaid₂ es xs w (r.signal.score edge eq) e x)
def ordinalLength (e : es.Id) := normalizedRead (ordinalPaid₁ es w (r.signal.length edge) e)
def ordinalAmp := normalizedRead r.signal.amplitude
def ordinalLong := normalizedRead r.signal.long

theorem ordinalDist_reads {M m : ℕ} (a : Report X E M m) (H : r.Reads eq edge a) :
    ∀ x y,CertifiedTape (ordinalDist xs w r eq x y).1 ∧
      (ordinalDist xs w r eq x y).1.read=(Carrier.report xs.equiv.symm es.equiv.symm a).d x y := by
  intro x y
  refine ⟨(normalizedRead_spec _).1,?_⟩
  rw [ordinalDist,(normalizedRead_spec _).2,ordinalPaid₂_value]
  exact (H.dist (xs.equiv x) (xs.equiv y)).2

theorem ordinalSignal_reads {M m : ℕ} (a : Report X E M m) (H : r.Reads eq edge a) :
    let S:=(Carrier.report xs.equiv.symm es.equiv.symm a).S
    (∀ e x,(ordinalScore xs es w r eq edge e x).1.read=S.score e x) ∧
      (∀ e,(ordinalLength es w r edge e).1.read=S.length e) ∧
      (ordinalAmp r).1.read=S.amp ∧ (ordinalLong r).1.read=S.longer := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · intro e x
    rw [ordinalScore,(normalizedRead_spec _).2,ordinalPaid₂_value]
    exact (H.signal.score (es.equiv e) (xs.equiv x)).2
  · intro e
    rw [ordinalLength,(normalizedRead_spec _).2,ordinalPaid₁_value]
    exact (H.signal.length (es.equiv e)).2
  · exact (normalizedRead_spec _).2.trans H.signal.amplitude.2
  · exact (normalizedRead_spec _).2.trans H.signal.longer.2

end ReportStore

def ordinalPaint {l M : ℕ} (xs : FinBook X) (w : ℕ) (rows : List (Fin (l+4)×SplitRows X M))
    (root : X) (cmp : Fin (l+4)→Fin (l+4)→Bool×ℕ) (tag : Fin M×X→Fin M×X→Bool×ℕ)
    (j : Fin (l+4)) (i : Fin M) (x : xs.Id) : xs.Id×ℕ :=
  let a:=xs.fetch w x;let b:=paintCell rows root cmp tag j i a.1;let c:=xs.locate w b.1
  (c.1,a.2+b.2+c.2+3)

theorem ordinalPaint_value {l M : ℕ} (xs : FinBook X) (w : ℕ) (rows : List (Fin (l+4)×SplitRows X M))
    (root : X) (cmp : Fin (l+4)→Fin (l+4)→Bool×ℕ) (tag : Fin M×X→Fin M×X→Bool×ℕ)
    (j : Fin (l+4)) (i : Fin M) (x : xs.Id) :
    (ordinalPaint xs w rows root cmp tag j i x).1=
      Carrier.paint xs.equiv.symm (fun j i x=>(paintCell rows root cmp tag j i x).1) j i x := by
  simp only [ordinalPaint,(xs.fetch_spec w x).1,(xs.locate_spec ..).1,Carrier.paint,Equiv.symm_symm]

#print axioms ReportStore.ordinalDist_reads
#print axioms ReportStore.ordinalSignal_reads
#print axioms ordinalPaint_value
end KiwiLean.R412.BitWork
