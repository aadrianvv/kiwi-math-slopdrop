import KiwiLean.R398.KSFanSweep

/-!
# Cyclic order from three initial directions

For three planar curves starting in directions separated by 120
degrees, sum the argument comparisons in cyclic order. The three
unknown turns and the three center terms cancel. The resulting
sum distinguishes cyclic and reversed triples on the unit circle.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Fan

open Set Metric Real Cardy Boundary
open scoped Topology
noncomputable section
open SC

def lead (a b : ℝ) :=
  (root a (direction b)).arg - (root b (direction a)).arg

theorem lead_antisymm (a b : ℝ) : lead a b = -lead b a := by
  unfold lead;ring

theorem lead_of_lt {a b : ℝ} (h : a < b) (k : b < a+2*π) : lead a b = b-a-π := by
  rw [lead,root,root,← dir_add,← dir_add,
    chord_arg (by linarith : 0 < -a+b) (by linarith),← periodic (-b+a),
    chord_arg (by linarith : 0 < -b+a+2*π) (by linarith)]
  ring

variable {z : ℂ} {a b d e : ℝ} {q p : ℝ → ℂ}

theorem Leg.compare (h : Leg z a q) (k : Leg z b p) (off : Apart z q p)
    (turn : Turn q d) (turn' : Turn p e) (orient : p 0 = τ * q 0) :
    lead a b = e - d + (root a z).arg - (root b z).arg - π/3 := by
  have rev : q 0 = direction (4*π/3) * p 0 := by
    rw [orient,τ,← mul_assoc,← dir_add,show 4*π/3+2*π/3=0+2*π by ring,periodic 0,dir_zero,one_mul]
  have x := h.track k off (by positivity : 0 < 2*π/3) (by linarith [pi_pos]) orient turn
  have y := k.track h off.symm (by positivity : 0 < 4*π/3) (by linarith [pi_pos]) rev turn'
  have eq := x.unique (y.scale (by norm_num : (-1:ℂ) ≠ 0) (by intro t _;ring))
  unfold lead
  unfold advance at eq
  linarith only [eq]

theorem leg_sum {β : Fin 3 → ℝ} {w : Fin 3 → ℝ → ℂ} (legs : ∀ i, Leg z (β i) (w i))
    (off : ∀ i j, i ≠ j → Apart z (w i) (w j))
    (orient : ∀ i, w (i+1) 0 = τ * w i 0) :
    lead (β 0) (β 1) + lead (β 1) (β 2) + lead (β 2) (β 0) = -π := by
  choose d turn using fun i => turn_exists (legs i).cont (legs i).nz
  have pair (i j : Fin 3) (ne : i ≠ j) (eq : j = i+1) :=
    (legs i).compare (legs j) (off i j ne) (turn i) (turn j) (by rw [eq];exact orient i)
  rw [pair 0 1 (by decide) rfl,pair 1 2 (by decide) rfl,pair 2 0 (by decide) rfl]
  ring

theorem perm_cases (r : Fin 3 → Fin 3) (inj : Function.Injective r) :
    (∃ s : Fin 3, ∀ i, r i=i+s) ∨ (r 0=0 ∧ r 1=2 ∧ r 2=1) ∨
      (r 0=1 ∧ r 1=0 ∧ r 2=2) ∨ (r 0=2 ∧ r 1=1 ∧ r 2=0) := by
  have h : (r 0=0 ∧ r 1=1 ∧ r 2=2) ∨ (r 0=1 ∧ r 1=2 ∧ r 2=0) ∨
      (r 0=2 ∧ r 1=0 ∧ r 2=1) ∨ (r 0=0 ∧ r 1=2 ∧ r 2=1) ∨
      (r 0=1 ∧ r 1=0 ∧ r 2=2) ∨ (r 0=2 ∧ r 1=1 ∧ r 2=0) := by
    have a := inj.ne (by decide : (0:Fin 3) ≠ 1)
    have b := inj.ne (by decide : (0:Fin 3) ≠ 2)
    have c := inj.ne (by decide : (1:Fin 3) ≠ 2)
    omega
  rcases h with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|rev
  · exact Or.inl ⟨0,fun i => by fin_cases i <;> first | exact a | exact b | exact c⟩
  · exact Or.inl ⟨1,fun i => by fin_cases i <;> first | exact a | exact b | exact c⟩
  · exact Or.inl ⟨2,fun i => by fin_cases i <;> first | exact a | exact b | exact c⟩
  exact Or.inr rev

theorem cyclic {α : Fin 3 → ℝ} (ab : α 0 < α 1) (bc : α 1 < α 2) (ca : α 2 < α 0+2*π)
    {r : Fin 3 → Fin 3} (inj : Function.Injective r)
    {w : Fin 3 → ℝ → ℂ} (legs : ∀ i, Leg z (α (r i)) (w i))
    (off : ∀ i j, i ≠ j → Apart z (w i) (w j))
    (orient : ∀ i, w (i+1) 0 = τ * w i 0) : ∃ s : Fin 3, ∀ i, r i=i+s := by
  have sum := leg_sum (β := α ∘ r) legs off orient
  simp only [Function.comp_apply] at sum
  have x := lead_of_lt (ab.trans bc) ca
  have y : lead (α 2) (α 1) = -(α 2-α 1-π) := by
    rw [lead_antisymm,lead_of_lt bc (by linarith)]
  have u : lead (α 1) (α 0) = -(α 1-α 0-π) := by
    rw [lead_antisymm,lead_of_lt ab (by linarith)]
  rcases perm_cases r inj with ok|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · exact ok
  all_goals rw [a,b,c,x,y,u] at sum;linarith only [pi_pos,sum]

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Fan
