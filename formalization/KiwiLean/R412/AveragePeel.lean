import KiwiLean.R412.AverageAttach
import KiwiLean.R412.AverageCone

/-!
# R412: the recursive low-stretch spanning-tree construction

Outer induction is on the depth allowed by geometric shrinkage.
Within one level the center is kept fixed. Remove the next cone,
solve the remaining star, and attach this cone directly to the core.
-/

set_option autoImplicit false
open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Stretch.Cone

variable {X J : Type*} {G : SimpleGraph X} {o : X} {S U A : Finset X}
  {k h R d t : ℕ} [Fintype J] (E : Edges G J)

lemma peel (T : Scale k R d) (hk : h+1 ≤ k)
    (hj : 2 * Fintype.card J + 1 < 2^k)
    (ih : ∀ {V : Finset X} {z : X} {s : ℕ}, Layer G V z s → 4*s ≤ 3*R → Good E k h V z s)
    (L : Layer G S o R) (ht : R/2 ≤ t) (ht' : 4*t ≤ 3*R)
    (H : L.Remainder t U) : Built E k h (L.core t) U o t R := by
  induction U using Finset.strongInductionOn with
  | _ U tail =>
    rcases U.eq_empty_or_nonempty with h|hu
    · subst U
      exact (ih (L.inner t) ht').start R
    obtain ⟨z,hz,he,y,hy,ha⟩ := H.bridge hu
    obtain ⟨i,hi,hb⟩ := H.sparse_wedge E hj T.steps z
    have hv := L.wedge_sub U z i
    have htail := tail _ (sdiff_ssubset hv ⟨z,L.seed hz i⟩) (H.peel z i)
    have hs : t+1+(R+2*i-L.rank z) = R+2*i := by
      have := L.cap z (H.subset hz)
      omega
    exact htail.attach T hk H.disjoint hv hy ha hi hs hb
      (ih (H.child hz i) (T.child_small hi ht hs))

lemma finish (T : Scale k R d) (hk : h+1 ≤ k) (ht : 4*t ≤ 3*R) (ha : A ⊆ S)
    (hb : d * boundary E S A ≤ volume E A)
    (H : Built E k h A (S \ A) o t R) : Good E k (h+1) S o R := by
  obtain ⟨Q,hQ,hq,hu,hA,hU⟩ := H
  rw [union_sdiff_of_subset ha] at hQ
  have hr (x : X) (hx : x ∈ S) : k * Q.dist x o ≤ (k+(h+1))*R := by
    by_cases hw : x ∈ A
    · exact (hq x hw).trans (Nat.mul_le_mul (by omega) (by omega))
    exact hu x (mem_sdiff.mpr ⟨hx,hw⟩)
  exact ⟨Q,hQ,hr,charge_split E T hk hQ.reach hr ha hb hA hU⟩

theorem solve (hk : 0 < k) (hj : 2 * Fintype.card J + 1 < 2^k)
    (hh : h ≤ k) (L : Layer G S o R) (hr : 3^h*R ≤ 4^h) :
    Good E k h S o R := by
  induction h generalizing S o R with
  | zero =>
    simp only [pow_zero,one_mul] at hr
    exact small E hk hh L (by
      have : 0 < k*k := Nat.mul_pos hk hk
      unfold block
      rw [mul_assoc]
      omega)
  | succ h ih =>
    by_cases hs : R < block k
    · exact small E hk hh L hs
    have T := scale hk (le_of_not_gt hs)
    obtain ⟨i,hi,hb⟩ := L.sparse_core E hj T.steps
    have ht := T.core_small hi
    apply finish E T hh ht (L.core_sub _) hb
    exact peel E T hh hj (fun C hc => ih (by omega) C (child_depth hr hc))
      L (by omega) ht (L.outer _)

#print axioms peel
#print axioms solve
end KiwiLean.R412.Stretch.Cone
