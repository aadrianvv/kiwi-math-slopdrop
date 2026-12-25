import KiwiLean.R007.ExactTrueFullGrid
import KiwiLean.R007.ExactFourWingMesh
import KiwiLean.R007.ExactFiveEarlySuffice
/-! Genuine finite-size price bracket for the full late comparison:
both exact lattice atoms remain in the cost for discarding all missed
grid cuts. The bracket holds pointwise at every realizable early data
pair and never loses a factor for the number of cuts. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal
theorem priced_true_grid {i:Type*}{M a η B ε ξ r:ℝ}(mp:0<M)(ap:0<a)(ep:0<ε)(C D:ℝ)
    (L N K w v n J m:ℕ)(lp:0<L)(Np:1≤N)(Kp:1≤K)(cut:a*M≤(L:ℝ)+1)
    (eN:((L+2*N:ℕ):ℝ)≤C*M)(eK:((L+2*K:ℕ):ℝ)≤D*M)
    (small:(m:ℝ)≤η*M)(time:(J:ℝ)≤B*M)(dy:((2*N+w:ℕ):ℝ)≤B*M)(dz:((2*K+v:ℕ):ℝ)≤B*M)
    (x y:ArrayPair L)(t:i→ℝ)(mesh:CutMesh M ξ L (min (L+(2*N+w)) (L+(2*K+v))) J m t)
    (rn:0≤r)(fee:2*ε+ξ*|sideOffset (boltzTilt M mp) L (2*N+w) (2*K+v)/sqrt M|≤r)
    (fee':2*ε+ξ*|sideOffset (boltzTilt M mp) L (2*K+v) (2*N+w)/sqrt M|≤r):
    let q:=boltzTilt M mp;let μ:=(tailPairLaw q L (2*N+w)).prod (tailPairLaw q L (2*K+v))
    let S:=(@lateFiber L (2*N+w) n x)×ˢ(@lateFiber L (2*K+v) n y)
    let G:=fun h:ℝ=>S∩{z|twoTrueGrid M q lp x y z.1 z.2 t h}
    let P:=μ (late5Event n L (earlyFive lp x y))
    let bill:=(atomFee C N*atomFee D K)*(4*ENNReal.ofReal (η*B^2/((1-exp (-a))^2*ε^2)))
    μ (G r)≤P+bill ∧ P≤μ (G (-r))+bill:=by
  intro q μ S G P bill
  let bad:=fun j=>meshBad (@genuineWing j q L) L J m (ε*(M*sqrt M))
  let Z:Set (ArrayPair (2*N+w)×ArrayPair (2*K+v)):= {z|
    ((z.1.1∈bad _ ∨ z.1.2∈bad _) ∨ (z.2.1∈bad _ ∨ z.2.2∈bad _)) ∧ z.1∈lateFiber n x ∧ z.2∈lateFiber n y ∧ z∈univ}
  have zb:μ Z≤bill:=true_four_mesh_price mp ap ep C D L N K w v n J m Np Kp cut eN eK small time dy dz x y univ
  let E:=S∩{z|rawAccept x y z.1 z.2}
  have eq:P=μ E:=congrArg μ (actual_five_marks n lp x y)
  have incl (z:ArrayPair (2*N+w)×ArrayPair (2*K+v)) (hz:z∈S) (good:z∉Z):
       (twoTrueGrid M q lp x y z.1 z.2 t r→ rawAccept x y z.1 z.2) ∧
       (rawAccept x y z.1 z.2→ twoTrueGrid M q lp x y z.1 z.2 t (-r)):=by
    have nd:¬((z.1.1∈bad _ ∨ z.1.2∈bad _) ∨ (z.2.1∈bad _ ∨ z.2.2∈bad _)):=
      fun b=>good ⟨b,hz.1,hz.2,mem_univ _⟩
    exact true_original_grid_sandwich mp q lp x y z.1 z.2 mesh (fun a=>nd (.inl (.inl a))) (fun a=>nd (.inl (.inr a)))
      (fun a=>nd (.inr (.inl a))) (fun a=>nd (.inr (.inr a))) rn fee fee'
  have bot:G r⊆E∪Z:=by
    intro z hz;by_cases b:z∈Z
    · exact Or.inr b
    · exact Or.inl ⟨hz.1,(incl z hz.1 b).1 hz.2⟩
  have top:E⊆G (-r)∪Z:=by
    intro z hz;by_cases b:z∈Z
    · exact Or.inr b
    · exact Or.inl ⟨hz.1,(incl z hz.1 b).2 hz.2⟩
  rw [eq]
  exact ⟨(measure_mono bot).trans (((measure_union_le _ _).trans (add_le_add le_rfl zb))),
         (measure_mono top).trans (((measure_union_le _ _).trans (add_le_add le_rfl zb)))⟩
#print axioms priced_true_grid
end KiwiLean.R007.BlockFourier.MacroBridge

