import KiwiLean.R404.DriveWindow

/-! The running maximum of the signed driver on a clock interval,
including zero and the last round started in the interval. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

local notation "crit" => siteLaw critical
variable {ι : Type} {X : ι → Frame} {i : ι} {ε K A : ℝ} (r : Round X i ε K A)

theorem conditional_real (g : ι × ℝ → Config → ℝ) (read : ∀ z, Reads (X z.1).sites (g z)) :
    (∫ ω, g (r.tree.result ω) ω ∂crit) = ∫ ω, (∫ ν, g (r.tree.result ω) ν ∂crit) ∂crit := by
  have eq := conditional r (fun z ω => ↑(g z ω)) fun z ω ν same =>
    congrArg Complex.ofReal (read z ω ν same)
  have cast (f : Config → ℝ) : (∫ ω, (f ω:ℂ) ∂crit) = ↑(∫ ω, f ω ∂crit) :=
    integral_ofReal (𝕜:=ℂ) (μ:=crit) (f:=f)
  simp_rw [cast] at eq
  exact Complex.ofReal_injective eq

variable {U : Set Site} {M b : ℝ} (P : Plan U ε K A M b) (s t v : ℝ)

def peak : ℕ → P.pos → Config → ℝ
  | 0,_,_ => 0
  | k+1,y,ω =>
    match P.rule y with
    | .halt _ => 0
    | .go _ r => max 0 (v * window P s t k y * r.tip ω + peak k (r.dest ω) ω)

theorem read_peak (k : ℕ) (y : P.pos) : Reads (P.view y).sites (peak P s t v k y) := by
  induction k generalizing y with
  | zero => exact fun _ _ _ => rfl
  | succ k ih =>
    intro ω ν he
    rw [peak,peak]
    cases P.rule y with
    | halt => rfl
    | go _ r =>
      have same := read_round r ω ν he
      have d : r.dest ω = r.dest ν := congrArg Prod.fst same
      have x := ih (r.dest ω) ω ν (fun z hz => he z (r.tree.subset ω hz))
      simp only [← d,x]
      simp only [Round.tip,same]

def hit (k : ℕ) (y : P.pos) (h : ℝ) (ω : Config) : ℝ :=
  if h ≤ peak P s t v k y ω then 1 else 0

theorem hit_go {k : ℕ} {y : P.pos} {e : (P.view y).state.clock ≤ log (radius U)/2}
    (r : Round P.view y ε K A) (active : P.rule y = .go e r) {h : ℝ} (hp : 0 < h) :
    (∫ ω, hit P s t v (k+1) y h ω ∂crit) =
      ∫ ω, (∫ ν, hit P s t v k (r.dest ω) (h-v*window P s t k y*r.tip ω) ν ∂crit) ∂crit := by
  let g := fun z : P.pos × ℝ => hit P s t v k z.1 (h-v*window P s t k y*z.2)
  have read (z : P.pos × ℝ) : Reads (P.view z.1).sites (g z) := by
    intro ω ν he
    simp only [g,hit,read_peak P s t v k z.1 ω ν he]
  refine Eq.trans ?_ (conditional_real r g read)
  congr 1
  ext ω
  simp [hit,peak,active,g,le_max_iff,hp.not_ge,Round.dest,Round.tip,add_comm
    ]

def excursion (h : ℝ) := {ω | h ≤ peak P s t v U.ncard P.first ω}

#print axioms hit_go

end
end KiwiLean.R404.Triangular.Drive
