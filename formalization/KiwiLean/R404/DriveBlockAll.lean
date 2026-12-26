import KiwiLean.R404.DriveBlockException
import KiwiLean.R404.DriveBlockDecay

/-! Summed refill bound with no assumptions about distance to
terminals or walls. The radius is arbitrary above a fixed lattice
minimum and below a fixed small fraction of the mesh scale. -/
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


theorem inactive {T : Query} (h : ¬ active T.D n t z) :
    loss (T.vote n) (boxAround z (t/4)) = 0 := by
  have eq : alt (boxAround z (t/4)) (T.vote n) = alt ∅ (T.vote n) := by
    ext p
    simp only [alt,mem_preimage,empty]
    apply Query.vote_local
    intro x m
    exact refresh_out (fun q => h ⟨x,(show latticeDist z x ≤ t/4 from q).trans
      (Nat.div_le_self t 4),m⟩) _ _
  simp [loss,eq,errors]

theorem packed {R : ℕ} (h : n ≤ R*t) (a : ∀ z ∈ F, active D n t z) :
    Bunched F t (width D*R) := by
  intro z m
  obtain ⟨x,q,v⟩ := a z m
  refine ⟨x,q,?_⟩
  have low : latticeDist 0 x ≤ width D*n := cover v
  change latticeDist 0 x ≤ width D*R*t
  rw [mul_assoc]
  exact low.trans (Nat.mul_le_mul_left _ h)

theorem all_blocks (T : Query) {ε : ℝ} (p : 0 < ε) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ t : ℕ, 80 ≤ t → ∀ n : ℕ, K*t ≤ n →
      ∀ R : ℕ, n ≤ R*t → ∀ F : Finset Site, Separated F t →
        ∑ z ∈ F, loss (T.vote n) (boxAround z (t/4)) ≤ ε*R := by
  let L := 2*width T.D+3
  have lp : 0 < (L:ℝ) := by unfold L;positivity
  obtain ⟨K,k,cost⟩ := decay (half_pos p) (C:=(L:ℝ)^2) (by positivity)
  have dp : 0 < ε/(16*L) := by positivity
  obtain ⟨J,_,small⟩ := one dp
  refine ⟨K+J,by omega,?_⟩
  intro t ht n big R high F sep
  rw [add_mul] at big
  have rk : 1 ≤ R := by
    have := Nat.le_mul_of_pos_left t k
    exact Nat.pos_of_ne_zero (by intro eq;subst R;simp at high;omega)
  let a := fun z => loss (T.vote n) (boxAround z (t/4))
  let G := F.filter (active T.D n t)
  have yes (z) (m : z ∈ G) := (Finset.mem_filter.mp m).2
  have ok : Separated G t := fun _ h _ g => sep (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp g).1
  have pk := packed high yes
  have card : 2*(width T.D*R)+3 ≤ L*R := by
    unfold L
    rw [add_mul,mul_assoc]
    omega
  have save : (G.filter (Room T n · t)).card ≤ L^2*R^2 := by
    rw [← mul_pow]
    exact (Finset.card_filter_le ..).trans ((size (by omega) ok pk).trans (Nat.pow_le_pow_left card _))
  have interior : ∑ z ∈ G.filter (Room T n · t), a z ≤ ε/2*R := by
    exact cost t (by omega) n (by omega) T _
      (fun _ h _ g => ok (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp g).1)
      (fun _ h => (Finset.mem_filter.mp h).2) _ (by exact_mod_cast (show 0 < R from rk)) (by exact_mod_cast save)
  have rim : ∑ z ∈ G.filter (fun z => ¬ Room T n z t), a z ≤ ε/2*R := by
    have count := (exceptions (T:=T) (by omega) ok pk yes).trans (Nat.mul_le_mul_left 8 card)
    have j : J*(t/4) ≤ n := (Nat.mul_le_mul_left J (Nat.div_le_self ..)).trans (by omega)
    apply (Finset.sum_le_sum (fun z _ => small (t/4) (by omega) n j T z)).trans
    rw [Finset.sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr count) dp.le).trans_eq ?_
    push_cast
    field_simp
    ring
  change ∑ z ∈ F, a z ≤ _
  have eq : ∑ z ∈ F, a z = ∑ z ∈ G, a z := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro z m out
    exact inactive (fun h => out (Finset.mem_filter.mpr ⟨m,h⟩))
  rw [eq,← Finset.sum_filter_add_sum_filter_not G (Room T n · t)]
  exact (add_le_add interior rim).trans_eq (by ring)

#print axioms all_blocks

end Circuit

end Disclosure

end
end KiwiLean.R404.Triangular.Drive
