import KiwiLean.R404.Dec23ShortPairMass
import KiwiLean.R404.Dec23FrameRimCertification
/-! Genuine finite-site cost of discarding roots that do not reach a
separated, visible interior terminal. It is a same-component short-pair
sum and carries the correct two microscopic arm factors. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm Pivotal
open scoped ENNReal Classical BigOperators

theorem missed_rim_has_short_piece {U B:Set Site}{c z:Site}{d N:ℕ}
    (root:latticeDist c z≤d)(fits:d≤N)(rim:occupiedRim (boxAround c N)⊆B)
    (miss:¬∃a∈sitePiece U z,a∈B):
    ∀y∈sitePiece U z,latticeDist z y≤d+N:=by
  intro y path
  have inside:z∈boxAround c N:=root.trans fits
  rcases path.stay_or_first_exit inside with yes|⟨a,b,pre,edge,_,out⟩
  · have far:latticeDist c y≤N:=yes.target_mem.2
    exact (latticeDist_triangle z c y).trans (Nat.add_le_add (by rwa [latticeDist_comm]) far)
  · exact (miss ⟨a,pre.mono inter_subset_left,rim ⟨pre.target_mem.2,b,edge,out⟩⟩).elim

theorem cost_of_missing_root_guard (I W:Finset Site)(ω:Config)(U:Set Site)(op:U⊆openSites ω)
    (P:Site→Prop)(M:ℕ)(short:∀z∈I,¬P z→∀y∈sitePiece U z,latticeDist z y≤M)
    {k L:ℝ}(kp:0≤k)(lp:0≤L)(φ:ℝ→ℝ)(zero:φ 0=0)(lip:∀a b,|φ a-φ b|≤L*|a-b|):
    let m:=fun z=>((W.filter (fun y=>y∈sitePiece U z)).card:ℝ)
    |k*(∑z∈I,φ (k*m z))-k*(∑z∈I,if P z then φ (k*m z) else 0)|≤L*k^2*nearRootPairs I W M ω:=by
  intro m
  let D:=fun z=>W.filter (fun y=>latticeDist z y≤M)
  let n:=fun z=>∑y∈D z,(sameClusterPair z y).indicator (fun _=>(1:ℝ)) ω
  have nn z:0≤n z:=Finset.sum_nonneg fun _ _=>Set.indicator_nonneg (fun _ _=>zero_le_one) _
  have one z (zi:z∈I):|φ (k*m z)-(if P z then φ (k*m z) else 0)|≤(L*k)*n z:=by
    by_cases h:P z
    · simp only [ite_eq_left h,sub_self,abs_zero]
      exact mul_nonneg (mul_nonneg lp kp) (nn z)
    · rw [ite_eq_right h,sub_zero]
      have sub:W.filter (fun y=>y∈sitePiece U z)⊆(D z).filter (fun y=>ω∈sameClusterPair z y):=by
        intro y yy
        obtain ⟨yw,conn⟩:=Finset.mem_filter.mp yy
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨yw,short z zi h y conn⟩,conn.mono op⟩
      have count:m z≤n z:=by
        have E:(((D z).filter (fun y=>ω∈sameClusterPair z y)).card:ℝ)=n z:=by
          change _=∑y∈D z,if ω∈sameClusterPair z y then (1:ℝ) else 0
          rw [←Finset.sum_filter];simp
        exact (Nat.cast_le.mpr (Finset.card_le_card sub)).trans_eq E
      have H:=lip (k*m z) 0
      rw [zero,sub_zero,sub_zero,abs_of_nonneg (mul_nonneg kp (Nat.cast_nonneg _)),←mul_assoc] at H
      exact H.trans (mul_le_mul_of_nonneg_left count (mul_nonneg lp kp))
  rw [←mul_sub,abs_mul,abs_of_nonneg kp,←Finset.sum_sub_distrib]
  calc _≤k*∑z∈I,|φ (k*m z)-(if P z then φ (k*m z) else 0)|:=mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) kp
       _≤k*∑z∈I,(L*k)*n z:=mul_le_mul_of_nonneg_left (Finset.sum_le_sum one) kp
       _= _:=by rw [←Finset.mul_sum];change k*((L*k)*nearRootPairs I W M ω)=_;ring

#print axioms missed_rim_has_short_piece
#print axioms cost_of_missing_root_guard
end KiwiLean.R404.Triangular.RecordCross
end
