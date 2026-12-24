import KiwiLean.R033.BulkTail
import KiwiLean.R033.BulkIndependentBlocks
/-! Product sandwich for the *actual* inner and reversed Kac bulk windows.
Identical distribution and independence are used only for disjoint blocks;
a pathwise L¹ estimate accounts for every omitted coefficient. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal ProbabilityTheory
def bulkE {Ω:Type*} (a:ℕ→Ω→ℝ) (m k:ℕ) (ρ b:ℝ):Set Ω:={ω|ends m k ρ b (fun j=>a j ω)}
theorem restrict_bulk_tests (m:ℕ) (u:ℕ→ℝ) {ρ b δ:ℝ} (hr:ρ≤1) (save:pairTail m ρ u<δ):
    (ends m m ρ (b-δ) u→ends m (2*m+1) ρ b u) ∧ (ends m (2*m+1) ρ b u→ends m m ρ (b+δ) u):=by
  constructor
  · intro h;constructor
    · intro x hx;have H:=(abs_le.mp (pairTail_majorizes m u hx hr).1).2
      have g:=h.1 x hx
      change (kac m u).eval x≤b-δ at g
      linarith only [H,g,save]
    · intro x hx;have H:=(abs_le.mp (pairTail_majorizes m u hx hr).2).2
      have g:=h.2 x hx
      change (kac m (reversed (2*m) u)).eval x≤b-δ at g
      change (kac (2*m+1) (reversed (2*m) u)).eval x≤b
      linarith only [H,g,save]
  · intro h;constructor
    · intro x hx;have H:=(abs_le.mp (pairTail_majorizes m u hx hr).1).1
      have g:=h.1 x hx
      change (kac (2*m+1) u).eval x≤b at g
      linarith only [H,g,save]
    · intro x hx;have H:=(abs_le.mp (pairTail_majorizes m u hx hr).2).1
      have g:=h.2 x hx
      change (kac (2*m+1) (reversed (2*m) u)).eval x≤b at g
      change (kac m (reversed (2*m) u)).eval x≤b+δ
      linarith only [H,g,save]
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ] {a:ℕ→Ω→ℝ}
theorem iid_bulk_sandwich (ind:iIndepFun a μ) (iid:∀i,IdentDistrib (a i) (a 0) μ μ)
    (ma:∀i,Measurable (a i)) (m:ℕ) {ρ δ A b:ℝ} (h0:0≤ρ) (hr:ρ≤1) (ep:0<δ)
    (I:∀j,Integrable (a j) μ) (U:∀j,(∫ω,|a j ω| ∂μ)≤A):
    let q:=fun z=>μ.real ((fun ω i=>a i ω) ⁻¹' passSet m ρ z)
    let e:=2*((m:ℝ)+1)*A*ρ^m/δ
    q (b-δ)^2-e≤μ.real (bulkE a m (2*m+1) ρ b) ∧ μ.real (bulkE a m (2*m+1) ρ b)≤q (b+δ)^2+e:=by
  dsimp only
  let B:Set Ω:={ω|δ≤pairTail m ρ (fun i=>a i ω)}
  have H:μ.real B≤2*((m:ℝ)+1)*A*ρ^m/δ:=pairTail_probability m h0 ep I U
  have E:bulkE a m m ρ (b-δ)⊆bulkE a m (2*m+1) ρ b∪B:=by
    intro ω hw;by_cases g:ω∈B
    · exact Or.inr g
    · exact Or.inl ((restrict_bulk_tests m (fun j=>a j ω) hr (lt_of_not_ge g)).1 hw)
  have F:bulkE a m (2*m+1) ρ b⊆bulkE a m m ρ (b+δ)∪B:=by
    intro ω hw;by_cases g:ω∈B
    · exact Or.inr g
    · exact Or.inl ((restrict_bulk_tests m (fun j=>a j ω) hr (lt_of_not_ge g)).2 hw)
  have lb:μ.real (bulkE a m m ρ (b-δ))≤μ.real (bulkE a m (2*m+1) ρ b)+μ.real B:=
    (measureReal_mono E).trans (measureReal_union_le _ _)
  have ub:μ.real (bulkE a m (2*m+1) ρ b)≤μ.real (bulkE a m m ρ (b+δ))+μ.real B:=
    (measureReal_mono F).trans (measureReal_union_le _ _)
  have L:μ.real (bulkE a m m ρ (b-δ))= _:=iid_two_blocks ind iid ma m ρ (b-δ)
  have R:μ.real (bulkE a m m ρ (b+δ))= _:=iid_two_blocks ind iid ma m ρ (b+δ)
  rw [L] at lb;rw [R] at ub
  exact ⟨by linarith only [lb,H],by linarith only [ub,H]⟩
#print axioms iid_bulk_sandwich
end KiwiLean.R033
