import KiwiLean.S0047.EnlargedTwelveResidualTransfer
import OAI.RepresentationTheory.Saxl.HorizontalRemoval

/-! Specialize the three transfer interfaces at their actual dimensions.
The first uses d=3 with reserve remainders 3 and 4. The second uses
k=8 with no additional prefix or borrowed columns. The third uses
five rows of length 11 at the odd radius 19. -/
namespace KiwiLean.S0047.TwelveResidual
noncomputable section
open OAI.Saxl ShortTail Greedy

/-- The arithmetic and inclusion arguments of the marked-tile theorem,
with its clearance function supplied separately. -/
def TileMap {n : ℕ} {α : YoungDiagram} (a : Tableau n α)
    (away : List (ℕ × ℕ) → ℕ → Bool) : Prop :=
  ∀ (μ : YoungDiagram) (t : Tableau n μ) (ps : List (ℕ × ℕ)) (x y : ℕ) (l lo : List ℕ),
    ((ps.map Prod.fst).sum = 23 ∧ (ps.map Prod.snd).sum = 2*armRadius n ∧
     (ps.map (fun p => p.1+p.2)).sum = 23+2*armRadius n ∧
     (∀ p ∈ ps, 1 ≤ p.1 ∧ p.1 ≤ 3 ∧ (p.2 ≠ 0 → p.1 = 3) ∧ Even p.2) ∧
     (ps.map Prod.snd).countP (fun n => decide (0<n)) ≤ 8 ∧ away ps 0 = true) →
    ((x+3)::(y+2)::l).Perm lo →
    (∀ j (h : j < lo.length), lo[j] ≤ μ.colLen j) →
    (let body := ps.map (fun p => p.1+p.2)
     (List.range (body.sum+1)).all fun i =>
       decide (body.countP (fun n => decide (i<n)) ≤
         (x::y::l).countP (fun n => decide (i<n)))) = true →
    ∀ p, 0 < signedMultiplicity a t p

def DirectMap (r : ℕ) : Prop :=
  ∀ {h₁ h₂ B : ℕ} (μ : YoungDiagram), 3 ≤ h₁ → 2 ≤ h₂ →
    ∀ pre raw back ys : List ℕ, h₁::h₂::(pre++back++raw) = μ.transpose.rowLens →
    B+5+deleted r raw = (staircase 8).card+r%2 → r%2 ≤ deleted r raw →
    Fits ys ((back++skipColumn raw (paritySkip r)).map (min 4)) →
    ys.sum = r → (∀ i ∈ ys, i ≤ 4) → (r%2=1 ∨ ∀ i, 0 < i → ys.count i%2=0) →
    (let xs := back++skipColumn raw (paritySkip r)
     allCuts (Demand.palette 12 8 r) ((h₁-3)::(h₂-2)::pre) xs ys (remain xs ys) B) →
    bothSigns r μ

def TwistedMap : Prop :=
  ∀ (μ : YoungDiagram), μ.card = (staircase 12).card + 2*19 →
    ∀ l : List ℕ, μ.rowLens = 11::11::11::11::11::l → 6 ≤ 11 → 0 < 11 →
    ∀ ys : List ℕ, Fits ys (l.map (min 4)) → ys.sum = 19 → (∀ i ∈ ys, i ≤ 4) →
    (19%2=1 ∨ ∀ i, 0 < i → ys.count i%2=0) →
    (∀ a k, a ≤ 4 → k ≤ (Demand.other 12).length → twistedCuts (remain l ys) a k) →
    bothSigns 19 μ

/-- The remaining alternative of the prior high-target classifier. -/
def Narrow (r : ℕ) (μ : YoungDiagram) : Prop :=
  (r,μ.colLen 3) ∈ [(16,9),(16,10),(17,9),(17,10),(18,9),(18,10),(19,9),(19,10),
      (20,9),(20,10),(20,11),(20,12)] ∧ rowPrefix μ 2 ≤ 22 ∧
    23 ≤ rowPrefix μ 3 ∧ rowPrefix μ.transpose 4 ≤ 2*r+19

attribute [local irreducible] signedMultiplicity in
theorem narrow_of_interfaces {n : ℕ} (hn : 65 ≤ n) (hm : parityIndex n = 12)
    {α : YoungDiagram} (a : Tableau n α) (shape : α = source (armRadius n))
    (away : List (ℕ × ℕ) → ℕ → Bool)
    (nil : ∀ i, away [] i = true)
    (cons : ∀ a b l i, away ((a,b)::l) i =
      (decide (b = 0 ∨ 4 ≤ i ∧ i+a+4 ≤ 23) && away l (i+a)))
    (tile : TileMap a away) (direct : DirectMap (armRadius n)) (twist : TwistedMap)
    (μ : YoungDiagram) (t : Tableau n μ) (H : Narrow (armRadius n) μ) :
    ∀ p, 0 < signedMultiplicity a t p := by
  subst α
  obtain ⟨pair,cut,_,head⟩ := H
  have limits : 9 ≤ μ.colLen 3 ∧ μ.colLen 3 ≤ 12 := by
    simp only [List.mem_cons,List.mem_nil_iff,or_false,Prod.mk.injEq] at pair
    omega
  simp only [rowPrefix,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    YoungDiagram.rowLen_transpose] at cut head
  apply signed_of_transfers hn hm μ a t _ cut head limits.1 limits.2
  constructor
  · intro ps l lo data clear
    obtain ⟨B,Q,BQ,bounded,slots,order,fit,sub⟩ := data
    exact tile μ t ps 3 4 l lo ⟨B,Q,BQ,bounded,slots,clear away nil cons⟩ order fit sub
  · intro h₁ h₂ B raw ys xs one two full budget pos F M U P cuts
    exact direct (B := B) μ one two [] raw [] ys full budget pos F M U P cuts
  · intro _ size l ys rows F M U cuts
    exact twist μ size l rows (by decide) (by decide) ys F M U (Or.inl rfl) cuts

#print axioms narrow_of_interfaces
end
end KiwiLean.S0047.TwelveResidual
