import KiwiLean.AuditC3FastBetaTrial
import KiwiLean.AuditC3FastPolyTrial

namespace KiwiLean.AuditC3
set_option exponentiation.threshold 1024
open Finset Polynomial
open scoped Polynomial

def packedGeomProd (es : List ℕ) : ℕ :=
  (es.map (fun e => (packedBase^e-1)/(packedBase-1))).prod

def packedDegree (es : List ℕ) : ℕ := (es.map (·-1)).sum

def packedDigit (x i : ℕ) : ℕ :=
  (x >>> (640*i)) &&& (packedBase-1)

theorem packedDigit_spec (x i : ℕ) :
    packedDigit x i = (x/packedBase^i) % packedBase := by
  unfold packedDigit
  rw [packedBase, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, pow_mul]

def fastPackedMoment (es : List ℕ) (D maxN : ℕ) : ℕ → ℕ :=
  let j := packedDegree es
  let product := packedGeomProd es * (foldedBeta D (j+maxN+1)).1
  fun n => packedDigit product (j+n)

theorem fastPackedMoment_spec (d l : ℕ) (ref : List ℕ)
    (hd : 0 < d) (hd' : d < 40) (hlen : ref.length = d-l)
    (href : ref.toFinset ⊆ mediumDegrees) (D maxN n : ℕ) (hn : n ≤ maxN) :
    fastPackedMoment (ref ++ (if l=0 then [d] else [])) D maxN n =
      replayMomentLower (mediumReferencePoly d l ref) D n := by
  let es := ref ++ (if l=0 then [d] else [])
  let P := mediumReferencePoly d l ref
  have hes : ∀ e ∈ es, 0 < e := by
    intro e he
    obtain hr | hr := List.mem_append.mp he
    · have h := (mem_Icc.mp (href (List.mem_toFinset.mpr hr))).1
      omega
    · split_ifs at hr
      · simpa only [List.mem_singleton.mp hr] using hd
      · exact (List.not_mem_nil hr).elim
  have hP : P = (es.map geometricPolynomial).prod := mediumReferencePoly_eq_replayProd d l ref
  have hdeg : packedDegree es = P.natDegree := by rw [hP, reference_degree es hes]; rfl
  have hB : 1 < packedBase := by decide +kernel
  have hgeom : packedGeomProd es =
      packCoeffs packedBase (P.natDegree+1) (fun i => P.coeff (P.natDegree+1-1-i)) := by
    rw [hP, pack_reference_reverse packedBase es]
    exact (packed_ref_eval hB es).symm
  obtain ⟨_,hC⟩ := referencePoly_fits d l ref hd' hlen href
  change fastPackedMoment es D maxN n = replayMomentLower P D n
  unfold fastPackedMoment
  rw [packedDigit_spec, foldedBeta_spec, hdeg, hgeom]
  have h :=
    packedMoments_digit (B:=packedBase) (len:=P.natDegree+1)
      (size:=P.natDegree+maxN+1) (n:=n) (M:=mediumScale)
      (by omega) (by omega) (fun i => P.coeff i) (fun i => packedScale/betaDenominator D i)
      (by omega) (fun i _ => Nat.div_le_self _ _)
      (replay_carry_bound hC)
  have hscale : packedScale = mediumScale := rfl
  simpa only [Nat.add_sub_cancel, replayMomentLower, hscale] using h

#print axioms fastPackedMoment_spec
end KiwiLean.AuditC3
