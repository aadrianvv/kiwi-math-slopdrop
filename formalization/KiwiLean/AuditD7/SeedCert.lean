import KiwiLean.AuditD7.SeedSound
import KiwiLean.AuditD7.SeedCount5
import KiwiLean.AuditD7.SeedCount6

namespace KiwiLean.AuditD7

theorem slab_seed_5 :
    (GoodSeedRows 5).card = 952 ∧ ((GoodSeedRows 5).filter (0 ∈ ·)).card = 244 := by
  have ha := congrArg Prod.fst seed_count_5
  have hb := congrArg Prod.snd seed_count_5
  have ht : (((List.finRange 15).sublistsLen 5).take 3003) =
      (List.finRange 15).sublistsLen 5 := by
    apply List.take_of_length_le
    rw [List.length_sublistsLen, List.length_finRange]
    decide
  simp only [slabCounts, slab, List.drop_zero, ht, List.countP_eq_length_filter] at ha hb
  exact ⟨(good_seed_card 5).trans ha, (marked_seed_card 5).trans hb⟩

theorem slab_seed_6 :
    (GoodSeedRows 6).card = 476 ∧ ((GoodSeedRows 6).filter (0 ∈ ·)).card = 120 := by
  have ha := congrArg Prod.fst seed_count_6
  have hb := congrArg Prod.snd seed_count_6
  have ht : (((List.finRange 15).sublistsLen 6).take 5005) =
      (List.finRange 15).sublistsLen 6 := by
    apply List.take_of_length_le
    rw [List.length_sublistsLen, List.length_finRange]
    decide
  simp only [slabCounts, slab, List.drop_zero, ht, List.countP_eq_length_filter] at ha hb
  exact ⟨(good_seed_card 6).trans ha, (marked_seed_card 6).trans hb⟩

#print axioms slab_seed_5
#print axioms slab_seed_6
end KiwiLean.AuditD7
