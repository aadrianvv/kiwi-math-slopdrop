import KiwiLean.R007.CapGridTimes
import KiwiLean.R007.ShellGeometry
/-! Piecewise clipped monitoring does not lose real times or slip past a
hard interface. These are deterministic identities for continuous paths. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set Real KiwiLean.P4a

theorem three_grid_test {L S : ℝ} (hL : 0≤L) (hS : 0≤S) {Y b : ℝ→ℝ} (hy : Continuous Y) (hb : Continuous b) :
  (∀ i, Y (capTime L S i)≤b (capTime L S i)) ↔ ∀x ∈ Icc 0 (L+S+L), Y x≤b x := by
  let F := fun t => Y t-b t
  have cF : Continuous F := hy.sub hb
  constructor
  · intro H x hx
    have H0 (i:CapIndex) : F (capTime L S i)≤0 := sub_nonpos.mpr (H i)
    have left := (grid_test hL cF).mp (fun q => H0 (.inl q))
    have mid := (grid_test hS (cF.comp ((continuous_const (y:=L)).add continuous_id))).mp
      (fun q => H0 (.inr (.inl q)))
    have right := (grid_test hL (cF.comp ((continuous_const (y:=L+S)).add continuous_id))).mp
      (fun q => H0 (.inr (.inr q)))
    apply sub_nonpos.mp
    obtain h|h := le_total x L
    · exact left x ⟨hx.1,h⟩
    obtain k|k := le_total x (L+S)
    · have a:=mid (x-L) ⟨sub_nonneg.mpr h,by linarith⟩
      change F (L+(x-L))≤0 at a; rw [show L+(x-L)=x by ring] at a; exact a
    · have a:=right (x-(L+S)) ⟨sub_nonneg.mpr k,by linarith [hx.2]⟩
      change F (L+S+(x-(L+S)))≤0 at a; rw [show L+S+(x-(L+S))=x by ring] at a; exact a
  · exact fun H i => H _ (cap_time_mem hL hS i)

def softProfile (T D η t : ℝ) : ℝ := D*exp (-η*endDepth T t)

theorem soft_profile_cont (T D η : ℝ) : Continuous (softProfile T D η) := by unfold softProfile endDepth;fun_prop

theorem cap_uses_tail {S D η : ℝ} (hS : 0≤S) (hD : 0≤D) (L:ℕ) (i : CapIndex) :
    let t := capTime L S i;let T:ℝ := L+S+L
    (if ⌊endDepth T t⌋₊ < L then softProfile T D η t else 0)≤capThreshold L D η i ∧
       capThreshold L D η i≤softProfile T D η t := by
  have lp : 0≤(L:ℝ) := Nat.cast_nonneg _
  rcases i with q|q|q
  · obtain ⟨a,b⟩:=grid_mem lp q
    have eq : endDepth (L+S+L) (grid L q)=grid L q := min_eq_left (by linarith)
    dsimp only [capTime,capThreshold,Sum.elim_inl,Sum.elim_inr,softProfile]
    rw [eq];constructor
    · split <;> first | exact le_rfl | exact mul_nonneg hD (exp_pos _).le
    · exact le_rfl
  · obtain ⟨a,b⟩:=grid_mem hS q
    have x : (L:ℝ) ≤ endDepth (L+S+L) (L+grid S q) := le_min (by linarith) (by linarith)
    dsimp only [capTime,capThreshold,Sum.elim_inl,Sum.elim_inr,softProfile]
    rw [ite_eq_right (not_lt.mpr (Nat.le_floor x))]
    exact ⟨le_rfl,mul_nonneg hD (exp_pos _).le⟩
  · obtain ⟨a,b⟩:=grid_mem lp q
    have eq : endDepth (L+S+L) (L+S+grid L q) = L-grid L q :=
      (min_eq_right (by linarith)).trans (by ring)
    dsimp only [capTime,capThreshold,Sum.elim_inl,Sum.elim_inr,softProfile]
    rw [eq];constructor
    · split <;> first | exact le_rfl | exact mul_nonneg hD (exp_pos _).le
    · exact le_rfl
#print axioms three_grid_test
#print axioms cap_uses_tail
end KiwiLean.R007.Gaussian
