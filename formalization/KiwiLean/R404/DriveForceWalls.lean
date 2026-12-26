import KiwiLean.R404.DriveForceArray
import KiwiLean.R404.DriveForceQuery

/-! Uniform sublinear total of the decisive-block probabilities over
any separated array, including the blocks meeting board walls or
either terminal. -/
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

variable {B : Set Config} {U : Set Site} {F : Finset Site}

namespace Circuit
open KiwiLean.R398 (flipColors measurable_flipColors criticalLaw_map_flip)
variable {r t : ℕ} {S V : Set Site}


theorem dry {T : Query} (h : ¬ active T.D n t z) :
    Exact.mass (switchable (T.vote n) (boxAround z (t/16))) = 0 := by
  have eq : switchable (T.vote n) (boxAround z (t/16)) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    rintro ω ⟨hit,no⟩
    refine no ((Query.vote_local T ?_).mp hit)
    intro x m
    have e : x ∉ boxAround z (t/16) := fun q =>
      h ⟨x,(show latticeDist z x ≤ t/16 from q).trans (Nat.div_le_self ..),m⟩
    simp [paint,e]
  simp [eq,Exact.mass]

theorem smaller {T : Query} (h : Room T n z t) : Room T n z (t/4) := by
  have s : boxAround z (t/4) ⊆ boxAround z t := fun _ q =>
    (show latticeDist _ _ ≤ t/4 from q).trans (Nat.div_le_self ..)
  exact ⟨s.trans h.board,h.left.mono_right s,h.right.mono_right s⟩

theorem decisive (T : Query) {ε : ℝ} (p : 0 < ε) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ t : ℕ, 320 ≤ t → ∀ n : ℕ, K*t ≤ n →
      ∀ R : ℕ, n ≤ R*t → ∀ F : Finset Site, Separated F t →
        ∑ z ∈ F, Exact.mass (switchable (T.vote n) (boxAround z (t/16))) ≤ ε*R := by
  let L := 2*width T.D+3
  have lp : 0 < (L:ℝ) := by unfold L;positivity
  obtain ⟨K,k,cost⟩ := forced T (half_pos p)
  have dp : 0 < ε/(16*L) := by positivity
  obtain ⟨J,_,small⟩ := single_switch dp
  refine ⟨K+J,by omega,?_⟩
  intro t ht n big R high F sep
  rw [add_mul] at big
  have rk : 1 ≤ R := by
    have := Nat.le_mul_of_pos_left t k
    exact Nat.pos_of_ne_zero (by intro eq;subst R;simp at high;omega)
  let a := fun z => Exact.mass (switchable (T.vote n) (boxAround z (t/16)))
  let G := F.filter (active T.D n t)
  have yes (z) (m : z ∈ G) := (Finset.mem_filter.mp m).2
  have ok : Separated G t := fun _ h _ g => sep (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp g).1
  have card : 2*(width T.D*R)+3 ≤ L*R := by
    unfold L
    rw [add_mul,mul_assoc]
    omega
  have interior : ∑ z ∈ G.filter (Room T n · t), a z ≤ ε/2*R :=
    cost t (by omega) n (by omega) R high _
      (fun _ h _ g => ok (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp g).1)
      (fun _ h => smaller (Finset.mem_filter.mp h).2)
  have rim : ∑ z ∈ G.filter (fun z => ¬ Room T n z t), a z ≤ ε/2*R := by
    have count := (exceptions (T:=T) (by omega) ok (packed high yes) yes).trans
      (Nat.mul_le_mul_left 8 card)
    have j : J*(t/16) ≤ n := (Nat.mul_le_mul_left J (Nat.div_le_self ..)).trans (by omega)
    apply (Finset.sum_le_sum (fun z _ => small (t/16) (by omega) n j T z)).trans
    rw [Finset.sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr count) dp.le).trans_eq ?_
    push_cast
    field_simp
    ring
  change ∑ z ∈ F, a z ≤ _
  have eq : ∑ z ∈ F, a z = ∑ z ∈ G, a z := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro z m out
    exact dry (fun h => out (Finset.mem_filter.mpr ⟨m,h⟩))
  rw [eq,← Finset.sum_filter_add_sum_filter_not G (Room T n · t)]
  exact (add_le_add interior rim).trans_eq (by ring)

#print axioms decisive

end Circuit

end Disclosure

end
end KiwiLean.R404.Triangular.Drive
