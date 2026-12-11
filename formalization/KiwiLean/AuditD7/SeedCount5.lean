import KiwiLean.AuditD7.Slabs5_0
import KiwiLean.AuditD7.Slabs5_1
import KiwiLean.AuditD7.Slabs5_2
import KiwiLean.AuditD7.Slabs5_3
import KiwiLean.AuditD7.Slabs5_4

namespace KiwiLean.AuditD7

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem join_5_0_128 : slabCounts 5 0 128 = (0,0) := by
  rw [show (128:ℕ) = 64+64 by decide, slab_split 5 0 64, slab_5_0]
  rw [show (0:ℕ)+64 = 64 by decide, slab_5_64]
  rfl

private theorem join_5_192_128 : slabCounts 5 192 128 = (0,0) := by
  rw [show (128:ℕ) = 64+64 by decide, slab_split 5 192 64, slab_5_192]
  rw [show (192:ℕ)+64 = 256 by decide, slab_5_256]
  rfl

private theorem join_5_128_192 : slabCounts 5 128 192 = (0,0) := by
  rw [show (192:ℕ) = 64+128 by decide, slab_split 5 128 64, slab_5_128]
  rw [show (128:ℕ)+64 = 192 by decide, join_5_192_128]
  rfl

private theorem join_5_0_320 : slabCounts 5 0 320 = (0,0) := by
  rw [show (320:ℕ) = 128+192 by decide, slab_split 5 0 128, join_5_0_128]
  rw [show (0:ℕ)+128 = 128 by decide, join_5_128_192]
  rfl

private theorem join_5_384_128 : slabCounts 5 384 128 = (37,0) := by
  rw [show (128:ℕ) = 64+64 by decide, slab_split 5 384 64, slab_5_384]
  rw [show (384:ℕ)+64 = 448 by decide, slab_5_448]
  rfl

private theorem join_5_320_192 : slabCounts 5 320 192 = (59,0) := by
  rw [show (192:ℕ) = 64+128 by decide, slab_split 5 320 64, slab_5_320]
  rw [show (320:ℕ)+64 = 384 by decide, join_5_384_128]
  rfl

private theorem join_5_576_128 : slabCounts 5 576 128 = (48,0) := by
  rw [show (128:ℕ) = 64+64 by decide, slab_split 5 576 64, slab_5_576]
  rw [show (576:ℕ)+64 = 640 by decide, slab_5_640]
  rfl

private theorem join_5_512_192 : slabCounts 5 512 192 = (59,0) := by
  rw [show (192:ℕ) = 64+128 by decide, slab_split 5 512 64, slab_5_512]
  rw [show (512:ℕ)+64 = 576 by decide, join_5_576_128]
  rfl

private theorem join_5_320_384 : slabCounts 5 320 384 = (118,0) := by
  rw [show (384:ℕ) = 192+192 by decide, slab_split 5 320 192, join_5_320_192]
  rw [show (320:ℕ)+192 = 512 by decide, join_5_512_192]
  rfl

private theorem join_5_0_704 : slabCounts 5 0 704 = (118,0) := by
  rw [show (704:ℕ) = 320+384 by decide, slab_split 5 0 320, join_5_0_320]
  rw [show (0:ℕ)+320 = 320 by decide, join_5_320_384]
  rfl

private theorem join_5_768_128 : slabCounts 5 768 128 = (21,0) := by
  rw [show (128:ℕ) = 64+64 by decide, slab_split 5 768 64, slab_5_768]
  rw [show (768:ℕ)+64 = 832 by decide, slab_5_832]
  rfl

private theorem join_5_704_192 : slabCounts 5 704 192 = (38,0) := by
  rw [show (192:ℕ) = 64+128 by decide, slab_split 5 704 64, slab_5_704]
  rw [show (704:ℕ)+64 = 768 by decide, join_5_768_128]
  rfl

private theorem join_5_960_128 : slabCounts 5 960 128 = (71,0) := by
  rw [show (128:ℕ) = 64+64 by decide, slab_split 5 960 64, slab_5_960]
  rw [show (960:ℕ)+64 = 1024 by decide, slab_5_1024]
  rfl

private theorem join_5_896_192 : slabCounts 5 896 192 = (94,0) := by
  rw [show (192:ℕ) = 64+128 by decide, slab_split 5 896 64, slab_5_896]
  rw [show (896:ℕ)+64 = 960 by decide, join_5_960_128]
  rfl

private theorem join_5_704_384 : slabCounts 5 704 384 = (132,0) := by
  rw [show (384:ℕ) = 192+192 by decide, slab_split 5 704 192, join_5_704_192]
  rw [show (704:ℕ)+192 = 896 by decide, join_5_896_192]
  rfl

private theorem join_5_1152_128 : slabCounts 5 1152 128 = (89,0) := by
  rw [show (128:ℕ) = 64+64 by decide, slab_split 5 1152 64, slab_5_1152]
  rw [show (1152:ℕ)+64 = 1216 by decide, slab_5_1216]
  rfl

private theorem join_5_1088_192 : slabCounts 5 1088 192 = (126,0) := by
  rw [show (192:ℕ) = 64+128 by decide, slab_split 5 1088 64, slab_5_1088]
  rw [show (1088:ℕ)+64 = 1152 by decide, join_5_1152_128]
  rfl

private theorem join_5_1344_128 : slabCounts 5 1344 128 = (44,0) := by
  rw [show (128:ℕ) = 64+64 by decide, slab_split 5 1344 64, slab_5_1344]
  rw [show (1344:ℕ)+64 = 1408 by decide, slab_5_1408]
  rfl

private theorem join_5_1280_192 : slabCounts 5 1280 192 = (50,0) := by
  rw [show (192:ℕ) = 64+128 by decide, slab_split 5 1280 64, slab_5_1280]
  rw [show (1280:ℕ)+64 = 1344 by decide, join_5_1344_128]
  rfl

private theorem join_5_1088_384 : slabCounts 5 1088 384 = (176,0) := by
  rw [show (384:ℕ) = 192+192 by decide, slab_split 5 1088 192, join_5_1088_192]
  rw [show (1088:ℕ)+192 = 1280 by decide, join_5_1280_192]
  rfl

private theorem join_5_704_768 : slabCounts 5 704 768 = (308,0) := by
  rw [show (768:ℕ) = 384+384 by decide, slab_split 5 704 384, join_5_704_384]
  rw [show (704:ℕ)+384 = 1088 by decide, join_5_1088_384]
  rfl

private theorem join_5_0_1472 : slabCounts 5 0 1472 = (426,0) := by
  rw [show (1472:ℕ) = 704+768 by decide, slab_split 5 0 704, join_5_0_704]
  rw [show (0:ℕ)+704 = 704 by decide, join_5_704_768]
  rfl

private theorem join_5_1536_128 : slabCounts 5 1536 128 = (78,0) := by
  rw [show (128:ℕ) = 64+64 by decide, slab_split 5 1536 64, slab_5_1536]
  rw [show (1536:ℕ)+64 = 1600 by decide, slab_5_1600]
  rfl

private theorem join_5_1472_192 : slabCounts 5 1472 192 = (101,0) := by
  rw [show (192:ℕ) = 64+128 by decide, slab_split 5 1472 64, slab_5_1472]
  rw [show (1472:ℕ)+64 = 1536 by decide, join_5_1536_128]
  rfl

private theorem join_5_1728_128 : slabCounts 5 1728 128 = (48,0) := by
  rw [show (128:ℕ) = 64+64 by decide, slab_split 5 1728 64, slab_5_1728]
  rw [show (1728:ℕ)+64 = 1792 by decide, slab_5_1792]
  rfl

private theorem join_5_1664_192 : slabCounts 5 1664 192 = (97,0) := by
  rw [show (192:ℕ) = 64+128 by decide, slab_split 5 1664 64, slab_5_1664]
  rw [show (1664:ℕ)+64 = 1728 by decide, join_5_1728_128]
  rfl

private theorem join_5_1472_384 : slabCounts 5 1472 384 = (198,0) := by
  rw [show (384:ℕ) = 192+192 by decide, slab_split 5 1472 192, join_5_1472_192]
  rw [show (1472:ℕ)+192 = 1664 by decide, join_5_1664_192]
  rfl

private theorem join_5_1920_128 : slabCounts 5 1920 128 = (54,0) := by
  rw [show (128:ℕ) = 64+64 by decide, slab_split 5 1920 64, slab_5_1920]
  rw [show (1920:ℕ)+64 = 1984 by decide, slab_5_1984]
  rfl

private theorem join_5_1856_192 : slabCounts 5 1856 192 = (84,0) := by
  rw [show (192:ℕ) = 64+128 by decide, slab_split 5 1856 64, slab_5_1856]
  rw [show (1856:ℕ)+64 = 1920 by decide, join_5_1920_128]
  rfl

private theorem join_5_2112_128 : slabCounts 5 2112 128 = (0,0) := by
  rw [show (128:ℕ) = 64+64 by decide, slab_split 5 2112 64, slab_5_2112]
  rw [show (2112:ℕ)+64 = 2176 by decide, slab_5_2176]
  rfl

private theorem join_5_2048_192 : slabCounts 5 2048 192 = (0,0) := by
  rw [show (192:ℕ) = 64+128 by decide, slab_split 5 2048 64, slab_5_2048]
  rw [show (2048:ℕ)+64 = 2112 by decide, join_5_2112_128]
  rfl

private theorem join_5_1856_384 : slabCounts 5 1856 384 = (84,0) := by
  rw [show (384:ℕ) = 192+192 by decide, slab_split 5 1856 192, join_5_1856_192]
  rw [show (1856:ℕ)+192 = 2048 by decide, join_5_2048_192]
  rfl

private theorem join_5_1472_768 : slabCounts 5 1472 768 = (282,0) := by
  rw [show (768:ℕ) = 384+384 by decide, slab_split 5 1472 384, join_5_1472_384]
  rw [show (1472:ℕ)+384 = 1856 by decide, join_5_1856_384]
  rfl

private theorem join_5_2304_128 : slabCounts 5 2304 128 = (36,36) := by
  rw [show (128:ℕ) = 64+64 by decide, slab_split 5 2304 64, slab_5_2304]
  rw [show (2304:ℕ)+64 = 2368 by decide, slab_5_2368]
  rfl

private theorem join_5_2240_192 : slabCounts 5 2240 192 = (51,51) := by
  rw [show (192:ℕ) = 64+128 by decide, slab_split 5 2240 64, slab_5_2240]
  rw [show (2240:ℕ)+64 = 2304 by decide, join_5_2304_128]
  rfl

private theorem join_5_2496_128 : slabCounts 5 2496 128 = (30,30) := by
  rw [show (128:ℕ) = 64+64 by decide, slab_split 5 2496 64, slab_5_2496]
  rw [show (2496:ℕ)+64 = 2560 by decide, slab_5_2560]
  rfl

private theorem join_5_2432_192 : slabCounts 5 2432 192 = (39,39) := by
  rw [show (192:ℕ) = 64+128 by decide, slab_split 5 2432 64, slab_5_2432]
  rw [show (2432:ℕ)+64 = 2496 by decide, join_5_2496_128]
  rfl

private theorem join_5_2240_384 : slabCounts 5 2240 384 = (90,90) := by
  rw [show (384:ℕ) = 192+192 by decide, slab_split 5 2240 192, join_5_2240_192]
  rw [show (2240:ℕ)+192 = 2432 by decide, join_5_2432_192]
  rfl

private theorem join_5_2688_128 : slabCounts 5 2688 128 = (36,36) := by
  rw [show (128:ℕ) = 64+64 by decide, slab_split 5 2688 64, slab_5_2688]
  rw [show (2688:ℕ)+64 = 2752 by decide, slab_5_2752]
  rfl

private theorem join_5_2624_192 : slabCounts 5 2624 192 = (82,82) := by
  rw [show (192:ℕ) = 64+128 by decide, slab_split 5 2624 64, slab_5_2624]
  rw [show (2624:ℕ)+64 = 2688 by decide, join_5_2688_128]
  rfl

private theorem join_5_2880_123 : slabCounts 5 2880 123 = (32,32) := by
  rw [show (123:ℕ) = 64+59 by decide, slab_split 5 2880 64, slab_5_2880]
  rw [show (2880:ℕ)+64 = 2944 by decide, slab_5_2944]
  rfl

private theorem join_5_2816_187 : slabCounts 5 2816 187 = (72,72) := by
  rw [show (187:ℕ) = 64+123 by decide, slab_split 5 2816 64, slab_5_2816]
  rw [show (2816:ℕ)+64 = 2880 by decide, join_5_2880_123]
  rfl

private theorem join_5_2624_379 : slabCounts 5 2624 379 = (154,154) := by
  rw [show (379:ℕ) = 192+187 by decide, slab_split 5 2624 192, join_5_2624_192]
  rw [show (2624:ℕ)+192 = 2816 by decide, join_5_2816_187]
  rfl

private theorem join_5_2240_763 : slabCounts 5 2240 763 = (244,244) := by
  rw [show (763:ℕ) = 384+379 by decide, slab_split 5 2240 384, join_5_2240_384]
  rw [show (2240:ℕ)+384 = 2624 by decide, join_5_2624_379]
  rfl

private theorem join_5_1472_1531 : slabCounts 5 1472 1531 = (526,244) := by
  rw [show (1531:ℕ) = 768+763 by decide, slab_split 5 1472 768, join_5_1472_768]
  rw [show (1472:ℕ)+768 = 2240 by decide, join_5_2240_763]
  rfl

theorem seed_count_5 : slabCounts 5 0 3003 = (952,244) := by
  rw [show (3003:ℕ) = 1472+1531 by decide, slab_split 5 0 1472, join_5_0_1472]
  rw [show (0:ℕ)+1472 = 1472 by decide, join_5_1472_1531]
  rfl

#print axioms seed_count_5
end KiwiLean.AuditD7
