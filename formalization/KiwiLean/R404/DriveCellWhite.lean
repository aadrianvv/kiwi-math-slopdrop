import KiwiLean.R404.DriveCellTrace

/-! One-color encoding. For general inputs, the second color is
extended by taking the intersection over realizable lower bounds.
The result is antitone and depends on just a finite subarray. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Seam
open GPSPlane.Cutoff.Moment.Banks GPSPlane.Cutoff.Moment.Banks.Exact RimRead

namespace Mosaic

local notation "crit" => siteLaw critical

variable {ι : Type} {n : ℕ} {D P Q : Rect} {c x y z : Site} {ω ν : Config} {b : Bool}

namespace White

variable {k : ℕ}

abbrev Sheet := Site → Site → Bool
abbrev ArrayData := Site → Sheet

def below (R S : Sheet) := ∀ ⦃x y⦄, R x y = true → S x y = true

def decode (n : ℕ) (R : Sheet) : Table := fun b x y =>
  if b then R x y else decide (∀ ω, below (record n ω true) R → record n ω false x y = true)

theorem anti {R S : Sheet} (h : below R S) :
    below (decode n S false) (decode n R false) := by
  intro x y
  simp only [decode,Bool.false_eq_true,ite_false,decide_eq_true_eq]
  exact fun ok ω l => ok ω fun _ _ p => h (l p)

theorem decode_measurable (n : ℕ) : Measurable (decode n) := by
  have f := finite_Icc (0:ℤ) n
  let U := (Icc (0:ℤ) n ×ˢ Icc (0:ℤ) n : Set Site)
  let _ : Finite U := (f.prod f).to_subtype
  let cut : (U → U → Bool) → Sheet := fun g x y =>
    if hx : x ∈ U then if hy : y ∈ U then g ⟨x,hx⟩ ⟨y,hy⟩ else false else false
  let proj : Sheet → U → U → Bool := fun R x y => R x y
  have hp : Measurable proj := by unfold proj;fun_prop
  have sub : square n ⊆ U := by
    intro x h
    simp only [square,tile,mem_ofPred_eq,Prod.fst_zero,Prod.snd_zero,
      zero_mul,zero_add,one_mul] at h
    exact ⟨⟨h.1,h.2.1.le⟩,h.2.2.1,h.2.2.2.le⟩
  have eq (R : Sheet) (ω) : below (record n ω true) R ↔
      below (record n ω true) (cut (proj R)) := by
    unfold below
    refine forall_congr' fun x => forall_congr' fun y => imp_congr_right fun h => ?_
    have w := (of_decide_eq_true h).2.2
    simp [cut,proj,sub w.1.1,sub w.target_mem.1]
  refine Measurable.of_eval fun b => ?_
  cases b
  · have fac : (fun R => decode n R false) = (fun g => decode n (cut g) false) ∘ proj := by
      funext R x y
      simp only [Function.comp_apply,decode,Bool.false_eq_true,ite_false,eq R]
    rw [fac]
    exact (measurable_of_countable _).comp hp
  exact measurable_id

#print axioms decode_measurable

end White

end Mosaic

end
end KiwiLean.R404.Triangular.Drive
