import KiwiLean.R412.SearchAllChartRows

/-! Even false guessed rows never print a source-dependent exponential
number of route legs. A host-only numerical program computes the exact
length of each stored word before any projected endpoint is evaluated. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
open Finset
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.Shape
variable {X : Type} {h : ℕ} {b : Shape h}

namespace WordOrder
variable (s : b.WordOrder)
def frameSize (l : b.RawRays) := (s.short (b.ends.src l)).length+(s.except l).length

def middleSize (l : b.RawRays) : List b.RawRays → b.RawRays → ℕ
  | [],_ => (s.short (b.ends.dst l)).length
  | a::v,f => (s.short (b.ends.dst l)).length+1+middleSize a v f

def wireSize (c : b.Palette) : Route b.RawRays → ℕ
  | .stay => (s.short c).length+(s.out c).length
  | .single l => s.frameSize l+1+s.frameSize (b.dual l)
  | .many a v f => s.frameSize a+1+s.middleSize a v f+(1+s.frameSize (b.dual f))

theorem middle_length (l f : b.RawRays) (v : List b.RawRays) :
    (s.inner (X := X) l v f).length=s.middleSize l v f := by
  induction v generalizing l with
  | nil => simp [inner,cross,middleSize]
  | cons a t ih => simp only [inner,cross,middleSize,List.length_append,List.length_map,List.length_cons,List.length_nil,ih]

theorem wire_length (tag : b.Points (X := X) → b.Palette) (x y : b.Points (X := X)) (r : Route b.RawRays) :
    (s.full tag x y r).length=s.wireSize (tag x) r := by
  cases r <;> simp only [full,localWord,arm,block,wireSize,frameSize,List.length_append,
    List.length_map,List.length_cons,List.length_nil,middle_length]
end WordOrder

/-- Kept as finite constant so no bound on arbitrary user-provided graph
data is silently hidden here. The supremum only sees a bounded host shape. -/
def wireCap (b : Shape h) := (univ : Finset b.Palette).sup fun c =>
  (Route.candidates b.RawRays).sup (b.standardWords.wireSize c)
def routeCells (b : Shape h) := (Route.candidates b.RawRays).card
def chartOverhead (h : ℕ) := (univ : Finset (Shape h)).sup fun b => (b.wireCap+1)*(b.routeCells+1)

theorem wire_cap (b : Shape h) (tag : b.Points (X := X) → b.Palette) (x y : b.Points (X := X))
    {r : Route b.RawRays} (hr : r ∈ Route.candidates b.RawRays) :
    (b.standardWords.full tag x y r).length ≤ b.wireCap := by
  rw [WordOrder.wire_length]
  unfold wireCap
  exact (Finset.le_sup (f := b.standardWords.wireSize (tag x)) hr).trans
    (Finset.le_sup (f := fun c => (Route.candidates b.RawRays).sup (b.standardWords.wireSize c)) (mem_univ (tag x)))

theorem chart_entries (b : Shape h) (tag : b.Points (X := X) → b.Palette) (x y : b.Points (X := X)) :
    ∑ r ∈ b.chartSet tag (Route.candidates b.RawRays) x y,((b.standardWords.full tag x y r).length+1) ≤ chartOverhead h := by
  let s := b.chartSet tag (Route.candidates b.RawRays) x y
  have sub : s ⊆ Route.candidates b.RawRays := Finset.filter_subset ..
  calc
    _ ≤ ∑ _r ∈ s,(b.wireCap+1) := Finset.sum_le_sum fun r hr => Nat.succ_le_succ (b.wire_cap tag x y (sub hr))
    _ = s.card*(b.wireCap+1) := by simp
    _ ≤ b.routeCells*(b.wireCap+1) := Nat.mul_le_mul_right _ (Finset.card_le_card sub)
    _ ≤ (b.wireCap+1)*(b.routeCells+1) := by rw [Nat.mul_comm b.routeCells]; gcongr; omega
    _ ≤ _ := Finset.le_sup (f := fun b : Shape h => (b.wireCap+1)*(b.routeCells+1)) (mem_univ b)

#print axioms wire_cap
#print axioms chart_entries
end KiwiLean.R412.Routing.Diagram.Search.Shape
