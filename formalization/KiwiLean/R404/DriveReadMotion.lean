import KiwiLean.R404.DriveReadInfluence

/-! Small translations on a common sample. A short forward difference
of the unsigned price pays for the translation, uniformly over every
shift up to the length of that forward difference. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Seam
open GPSPlane.Cutoff.Moment.Banks GPSPlane.Cutoff.Moment.Banks.Exact RimRead

namespace Disclosure

local notation "crit" => siteLaw critical

variable {ι : Type} {n : ℕ} {D P Q : Rect} {c x y z : Site} {ω ν : Config} {b : Bool}

variable {A : Set Config} {W : Site → Set Config}

open KiwiLean.R404.GPSRoom

def diagonal (t : ℕ) : Site := (t,t)

private theorem compare {B C : Set Config} (a : MeasurableSet A) (b : MeasurableSet B)
    (c : MeasurableSet C) {ε : ℝ} (eq : Exact.mass B = Exact.mass A)
    (u : Exact.mass (A \ C) ≤ ε) (v : Exact.mass (B \ C) ≤ ε) :
    Exact.mass (errors A B) ≤ 2*(Exact.mass C-Exact.mass A) + 4*ε := by
  have one {X : Set Config} (m : MeasurableSet X) (e : Exact.mass X = Exact.mass A)
      (w : Exact.mass (X \ C) ≤ ε) :
      Exact.mass (errors X C) ≤ Exact.mass C-Exact.mass A + 2*ε := by
    have r := measureReal_sdiff_add_inter (μ:=crit) (s:=X) c
    have s := measureReal_sdiff_add_inter (μ:=crit) (s:=C) m
    rw [inter_comm C] at s
    apply (measureReal_union_le ..).trans
    unfold Exact.mass at *
    linarith
  apply (error_trans _ _ C).trans
  linarith [one a rfl u,one b eq v]

theorem motion (h : Geometry D P Q) (b : Bool) {ε : ℝ} (ep : 0 < ε) :
    ∃ K : ℕ, ∀ n : ℕ, K ≤ n → ∀ r : ℕ, r*K ≤ n → ∀ t ≤ r,
      let E := Exact.link D P Q b
      Exact.mass (errors (E n) (shiftConfig (diagonal t) ⁻¹' E n)) ≤
        2*(Exact.mass (E (n+r))-Exact.mass (E n)) + 6*ε := by
  let z : Site := (D.xlo,D.ylo)
  let w : Site := (D.xlo+1,D.ylo+1)
  have f : Fits D 1 z 0 := by
    simp only [Fits,z,Nat.cast_one,Nat.cast_zero,sub_zero,mul_one]
    exact ⟨le_rfl,h.size.1.le,le_rfl,h.size.2.le⟩
  have g : Fits D 1 w 0 := by
    simp only [Fits,w,Nat.cast_one,Nat.cast_zero,sub_zero,mul_one]
    exact ⟨by omega,h.size.1,by omega,h.size.2⟩
  obtain ⟨X,u⟩ := h.compare b f ep
  obtain ⟨Y,v⟩ := h.compare b g ep
  obtain ⟨Z,j⟩ := h.slow b _ ep
  refine ⟨X+Y+Z,?_⟩
  intro n hn r hr t ht E
  have sm (i a : ℕ) (l : i ≤ r) (q : a ≤ X+Y+Z) : i*a ≤ n := (Nat.mul_le_mul l q).trans hr
  let C := shiftConfig (-dilate t z) ⁻¹' E (n+t)
  let B := shiftConfig (diagonal t) ⁻¹' E n
  have one := u n (by omega) t (sm _ X ht (by omega))
  have two := v n (by omega) t (sm _ Y ht (by omega))
  simp only [zero_mul,one_mul,add_zero] at one two
  have eq : B \ C = shiftConfig (diagonal t) ⁻¹'
      (E n \ (shiftConfig (-dilate t w) ⁻¹' E (n+t))) := by
    have comp : shiftConfig (-dilate t z) = shiftConfig (-dilate t w) ∘ shiftConfig (diagonal t) := by
      ext ω x
      simp only [shiftConfig,Function.comp_apply]
      congr 1
      ext <;> simp [Exact.dilate,z,w,diagonal] <;> ring
    unfold C
    rw [comp]
    rfl
  have me (i) : MeasurableSet (E i) := path_ms ..
  have pay : Exact.mass (B \ C) ≤ ε := by
    rw [eq,Exact.mass,(measurePreserving_shiftConfig critical _).measureReal_preimage
      ((me _).diff ((measurePreserving_shiftConfig critical _).measurable (me _))).nullMeasurableSet]
    exact two
  have high : Exact.mass (E (n+t)) ≤ Exact.mass (E (n+r))+ε := by
    have hi := j (n+t) (by omega) (r-t) ((sm _ Z (Nat.sub_le r t) (by omega)).trans (by omega))
    rwa [show n+t+(r-t) = n+r by omega] at hi
  have ce : Exact.mass C = Exact.mass (E (n+t)) :=
    (measurePreserving_shiftConfig critical _).measureReal_preimage (me _).nullMeasurableSet
  apply (compare (me n) ((measurePreserving_shiftConfig critical (diagonal t)).measurable (me n))
    ((measurePreserving_shiftConfig critical (-dilate t z)).measurable (me (n+t)))
    ((measurePreserving_shiftConfig critical _).measureReal_preimage (me n).nullMeasurableSet)
    one pay).trans
  change 2*(Exact.mass C-Exact.mass (E n)) + 4*ε ≤ _
  linarith only [ce,high]

#print axioms motion

end Disclosure

end
end KiwiLean.R404.Triangular.Drive
