import KiwiLean.S0047.Middle27AlignedRows0
import KiwiLean.S0047.Middle27AlignedRows1
import KiwiLean.S0047.Middle27AlignedRows2
import KiwiLean.S0047.Middle27AlignedRows3
import KiwiLean.S0047.Middle27AlignedRows4
import KiwiLean.S0047.Middle27AlignedRows5
import KiwiLean.S0047.Middle27AlignedRows6
namespace KiwiLean.S0047.FiniteCore.Slim27.TwentySeven
open Seven
set_option maxHeartbeats 1500000
set_option maxRecDepth 35000
/-- There are no trailing hints in any of the original 42 bands; the
fixed row prefixes are distinct, and within each band no tail is repeated. -/
theorem physical_band_inventory :
    (literalBands.map widthKey).Nodup ∧ literalBands.map (fun b => b.2.2) = auditedBands ∧
    ∀ b ∈ literalBands, NoUnused b := by
  refine ⟨by decide +kernel,rfl,?_⟩
  simp only [literalBands,List.forall_mem_cons]
  exact ⟨aligned201,aligned202,aligned301,aligned302,aligned303,aligned401,aligned402,aligned403,aligned404,aligned501,aligned502,aligned503,aligned504,aligned505,aligned603,aligned604,aligned605,aligned606,aligned704,aligned705,aligned706,aligned707,aligned805,aligned806,aligned807,aligned808,aligned906,aligned907,aligned908,aligned909,aligned1007,aligned1008,aligned1009,aligned1010,aligned1108,aligned1109,aligned1110,aligned1111,aligned1209,aligned1210,aligned1211,aligned1212,by simp⟩

theorem every_band_passes : ∀ b∈literalBands, checked b.1 b.2.1 b.2.2 = true := by
  simp only [literalBands,List.forall_mem_cons]
  exact ⟨band_ok201,band_ok202,band_ok301,band_ok302,band_ok303,band_ok401,band_ok402,band_ok403,band_ok404,band_ok501,band_ok502,band_ok503,band_ok504,band_ok505,band_ok603,band_ok604,band_ok605,band_ok606,band_ok704,band_ok705,band_ok706,band_ok707,band_ok805,band_ok806,band_ok807,band_ok808,band_ok906,band_ok907,band_ok908,band_ok909,band_ok1007,band_ok1008,band_ok1009,band_ok1010,band_ok1108,band_ok1109,band_ok1110,band_ok1111,band_ok1209,band_ok1210,band_ok1211,band_ok1212,by simp⟩

theorem every_band_is_wide : ∀ b∈literalBands, 2 ≤ b.1 := by decide +kernel

theorem every_hint_really_read (b : CertificateBand) (mem : b∈literalBands) :
    ((rowTail b).zip b.2.2).map Prod.snd = b.2.2 :=
  zip_right_exact _ _ (physical_band_inventory.2.2 b mem).1

#print axioms physical_band_inventory
#print axioms every_hint_really_read

end KiwiLean.S0047.FiniteCore.Slim27.TwentySeven
