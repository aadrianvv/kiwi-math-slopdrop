import KiwiLean.R007.FiberBallotMass
import KiwiLean.R007.IndependentSizeReserve
/-! An actual sign-rerandomization theorem under uniform *exact*
area and side. The entire unordered pair profile can be retained
jointly. Hence a reference Gaussian used to supply the signs can be
chosen independently of the original partition (in particular its
area), rather than at an unproved conditional invariance principle. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch
open Finset BlockFourier

def unsigned {d:ℕ} (v:ArrayPair d):ArrayPair d:=
  (fun i=>min (v.1 i) (v.2 i),fun i=>max (v.1 i) (v.2 i))
def flipD {d:ℕ} (b:Fin d→Bool) (x:Fin d→ℤ):Fin d→ℤ:=
  fun i=>if b i.rev then x i else -x i
theorem entire_unsigned_fixed {d:ℕ} (v:ArrayPair d) (b:Fin d→Bool):
    unsigned (spins v b)=unsigned v:=by
  apply Prod.ext <;> funext i <;> cases H:b i.rev <;> simp [unsigned,spins,H,min_comm,max_comm]
theorem contrast_rerandomized {d:ℕ} (v:ArrayPair d) (b:Fin d→Bool):
    contrastRow (spins v b)=flipD b (contrastRow v) := by
  funext i;cases H:b i.rev <;> simp [contrastRow,flipD,spins,H]

local instance fixedFinite (n d:ℕ):Finite (AFiber n d):=Finite.of_equiv _ (sizedSideArrays n d)
local instance fixedFintype (n d:ℕ):Fintype (AFiber n d):=Fintype.ofFinite _

theorem fixed_mask_exact_law {A:Type*} [AddCommMonoid A] (n d:ℕ)
    (F:ArrayPair d→(Fin d→ℤ)→A) (b:Fin d→Bool) :
    (∑v:AFiber n d,F (unsigned v.val) (flipD b (contrastRow v.val))) =
       ∑v:AFiber n d,F (unsigned v.val) (contrastRow v.val) := by
  calc _ = ∑v:AFiber n d,F (unsigned ((spinPerm n d b) v).val) (contrastRow ((spinPerm n d b) v).val) := by
         apply sum_congr rfl;intro v _
         change _=F (unsigned (spins v.val b)) (contrastRow (spins v.val b))
         rw [entire_unsigned_fixed,contrast_rerandomized]
       _ = _ := Equiv.sum_comp (spinPerm n d b) (fun v=>F (unsigned v.val) (contrastRow v.val))

/-- The fair-sign mixture generates exactly the physical law of all
signed contrasts jointly with every unordered coordinate. No
exception for ties, no independence of geometric wings after area,
and no lower-bound stratification of the conditional probability. -/
theorem fair_sign_exact_area {A:Type*} [AddCommMonoid A] (n d:ℕ)
    (F:ArrayPair d→(Fin d→ℤ)→A):
    (∑v:AFiber n d, ∑b:Fin d→Bool,F (unsigned v.val) (flipD b (contrastRow v.val))) =
        (2^d:ℕ) • ∑v:AFiber n d,F (unsigned v.val) (contrastRow v.val) := by
  rw [sum_comm]
  simp only [fixed_mask_exact_law,sum_const,card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]

#print axioms fixed_mask_exact_law
#print axioms fair_sign_exact_area
end KiwiLean.R007.Switch
