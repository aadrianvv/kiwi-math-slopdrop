import KiwiLean.AuditD7.Slabs6_0
import KiwiLean.AuditD7.Slabs6_1
import KiwiLean.AuditD7.Slabs6_2
import KiwiLean.AuditD7.Slabs6_3
import KiwiLean.AuditD7.Slabs6_4
import KiwiLean.AuditD7.Slabs6_5
import KiwiLean.AuditD7.Slabs6_6
import KiwiLean.AuditD7.Slabs6_7

namespace KiwiLean.AuditD7

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem join_6_0_128 : slabCounts 6 0 128 = (0,0) := by
  rw [show (128:ℕ) = 64+64 by decide, slab_split 6 0 64, slab_6_0]
  rw [show (0:ℕ)+64 = 64 by decide, slab_6_64]
  rfl

private theorem join_6_128_128 : slabCounts 6 128 128 = (0,0) := by
  rw [show (128:ℕ) = 64+64 by decide, slab_split 6 128 64, slab_6_128]
  rw [show (128:ℕ)+64 = 192 by decide, slab_6_192]
  rfl

private theorem join_6_0_256 : slabCounts 6 0 256 = (0,0) := by
  rw [show (256:ℕ) = 128+128 by decide, slab_split 6 0 128, join_6_0_128]
  rw [show (0:ℕ)+128 = 128 by decide, join_6_128_128]
  rfl

private theorem join_6_256_128 : slabCounts 6 256 128 = (0,0) := by
  rw [show (128:ℕ) = 64+64 by decide, slab_split 6 256 64, slab_6_256]
  rw [show (256:ℕ)+64 = 320 by decide, slab_6_320]
  rfl

private theorem join_6_448_128 : slabCounts 6 448 128 = (0,0) := by
  rw [show (128:ℕ) = 64+64 by decide, slab_split 6 448 64, slab_6_448]
  rw [show (448:ℕ)+64 = 512 by decide, slab_6_512]
  rfl

private theorem join_6_384_192 : slabCounts 6 384 192 = (0,0) := by
  rw [show (192:ℕ) = 64+128 by decide, slab_split 6 384 64, slab_6_384]
  rw [show (384:ℕ)+64 = 448 by decide, join_6_448_128]
  rfl

private theorem join_6_256_320 : slabCounts 6 256 320 = (0,0) := by
  rw [show (320:ℕ) = 128+192 by decide, slab_split 6 256 128, join_6_256_128]
  rw [show (256:ℕ)+128 = 384 by decide, join_6_384_192]
  rfl

private theorem join_6_0_576 : slabCounts 6 0 576 = (0,0) := by
  rw [show (576:ℕ) = 256+320 by decide, slab_split 6 0 256, join_6_0_256]
  rw [show (0:ℕ)+256 = 256 by decide, join_6_256_320]
  rfl

private theorem join_6_576_128 : slabCounts 6 576 128 = (0,0) := by
  rw [show (128:ℕ) = 64+64 by decide, slab_split 6 576 64, slab_6_576]
  rw [show (576:ℕ)+64 = 640 by decide, slab_6_640]
  rfl

private theorem join_6_768_128 : slabCounts 6 768 128 = (0,0) := by
  rw [show (128:ℕ) = 64+64 by decide, slab_split 6 768 64, slab_6_768]
  rw [show (768:ℕ)+64 = 832 by decide, slab_6_832]
  rfl

private theorem join_6_704_192 : slabCounts 6 704 192 = (0,0) := by
  rw [show (192:ℕ) = 64+128 by decide, slab_split 6 704 64, slab_6_704]
  rw [show (704:ℕ)+64 = 768 by decide, join_6_768_128]
  rfl

private theorem join_6_576_320 : slabCounts 6 576 320 = (0,0) := by
  rw [show (320:ℕ) = 128+192 by decide, slab_split 6 576 128, join_6_576_128]
  rw [show (576:ℕ)+128 = 704 by decide, join_6_704_192]
  rfl

private theorem join_6_896_128 : slabCounts 6 896 128 = (0,0) := by
  rw [show (128:ℕ) = 64+64 by decide, slab_split 6 896 64, slab_6_896]
  rw [show (896:ℕ)+64 = 960 by decide, slab_6_960]
  rfl

private theorem join_6_1088_128 : slabCounts 6 1088 128 = (0,0) := by
  rw [show (128:ℕ) = 64+64 by decide, slab_split 6 1088 64, slab_6_1088]
  rw [show (1088:ℕ)+64 = 1152 by decide, slab_6_1152]
  rfl

private theorem join_6_1024_192 : slabCounts 6 1024 192 = (0,0) := by
  rw [show (192:ℕ) = 64+128 by decide, slab_split 6 1024 64, slab_6_1024]
  rw [show (1024:ℕ)+64 = 1088 by decide, join_6_1088_128]
  rfl

private theorem join_6_896_320 : slabCounts 6 896 320 = (0,0) := by
  rw [show (320:ℕ) = 128+192 by decide, slab_split 6 896 128, join_6_896_128]
  rw [show (896:ℕ)+128 = 1024 by decide, join_6_1024_192]
  rfl

private theorem join_6_576_640 : slabCounts 6 576 640 = (0,0) := by
  rw [show (640:ℕ) = 320+320 by decide, slab_split 6 576 320, join_6_576_320]
  rw [show (576:ℕ)+320 = 896 by decide, join_6_896_320]
  rfl

private theorem join_6_0_1216 : slabCounts 6 0 1216 = (0,0) := by
  rw [show (1216:ℕ) = 576+640 by decide, slab_split 6 0 576, join_6_0_576]
  rw [show (0:ℕ)+576 = 576 by decide, join_6_576_640]
  rfl

private theorem join_6_1216_128 : slabCounts 6 1216 128 = (31,0) := by
  rw [show (128:ℕ) = 64+64 by decide, slab_split 6 1216 64, slab_6_1216]
  rw [show (1216:ℕ)+64 = 1280 by decide, slab_6_1280]
  rfl

private theorem join_6_1408_128 : slabCounts 6 1408 128 = (26,0) := by
  rw [show (128:ℕ) = 64+64 by decide, slab_split 6 1408 64, slab_6_1408]
  rw [show (1408:ℕ)+64 = 1472 by decide, slab_6_1472]
  rfl

private theorem join_6_1344_192 : slabCounts 6 1344 192 = (54,0) := by
  rw [show (192:ℕ) = 64+128 by decide, slab_split 6 1344 64, slab_6_1344]
  rw [show (1344:ℕ)+64 = 1408 by decide, join_6_1408_128]
  rfl

private theorem join_6_1216_320 : slabCounts 6 1216 320 = (85,0) := by
  rw [show (320:ℕ) = 128+192 by decide, slab_split 6 1216 128, join_6_1216_128]
  rw [show (1216:ℕ)+128 = 1344 by decide, join_6_1344_192]
  rfl

private theorem join_6_1536_128 : slabCounts 6 1536 128 = (35,0) := by
  rw [show (128:ℕ) = 64+64 by decide, slab_split 6 1536 64, slab_6_1536]
  rw [show (1536:ℕ)+64 = 1600 by decide, slab_6_1600]
  rfl

private theorem join_6_1728_128 : slabCounts 6 1728 128 = (0,0) := by
  rw [show (128:ℕ) = 64+64 by decide, slab_split 6 1728 64, slab_6_1728]
  rw [show (1728:ℕ)+64 = 1792 by decide, slab_6_1792]
  rfl

private theorem join_6_1664_192 : slabCounts 6 1664 192 = (28,0) := by
  rw [show (192:ℕ) = 64+128 by decide, slab_split 6 1664 64, slab_6_1664]
  rw [show (1664:ℕ)+64 = 1728 by decide, join_6_1728_128]
  rfl

private theorem join_6_1536_320 : slabCounts 6 1536 320 = (63,0) := by
  rw [show (320:ℕ) = 128+192 by decide, slab_split 6 1536 128, join_6_1536_128]
  rw [show (1536:ℕ)+128 = 1664 by decide, join_6_1664_192]
  rfl

private theorem join_6_1216_640 : slabCounts 6 1216 640 = (148,0) := by
  rw [show (640:ℕ) = 320+320 by decide, slab_split 6 1216 320, join_6_1216_320]
  rw [show (1216:ℕ)+320 = 1536 by decide, join_6_1536_320]
  rfl

private theorem join_6_1856_128 : slabCounts 6 1856 128 = (0,0) := by
  rw [show (128:ℕ) = 64+64 by decide, slab_split 6 1856 64, slab_6_1856]
  rw [show (1856:ℕ)+64 = 1920 by decide, slab_6_1920]
  rfl

private theorem join_6_2048_128 : slabCounts 6 2048 128 = (59,0) := by
  rw [show (128:ℕ) = 64+64 by decide, slab_split 6 2048 64, slab_6_2048]
  rw [show (2048:ℕ)+64 = 2112 by decide, slab_6_2112]
  rfl

private theorem join_6_1984_192 : slabCounts 6 1984 192 = (59,0) := by
  rw [show (192:ℕ) = 64+128 by decide, slab_split 6 1984 64, slab_6_1984]
  rw [show (1984:ℕ)+64 = 2048 by decide, join_6_2048_128]
  rfl

private theorem join_6_1856_320 : slabCounts 6 1856 320 = (59,0) := by
  rw [show (320:ℕ) = 128+192 by decide, slab_split 6 1856 128, join_6_1856_128]
  rw [show (1856:ℕ)+128 = 1984 by decide, join_6_1984_192]
  rfl

private theorem join_6_2176_128 : slabCounts 6 2176 128 = (22,0) := by
  rw [show (128:ℕ) = 64+64 by decide, slab_split 6 2176 64, slab_6_2176]
  rw [show (2176:ℕ)+64 = 2240 by decide, slab_6_2240]
  rfl

private theorem join_6_2368_128 : slabCounts 6 2368 128 = (43,0) := by
  rw [show (128:ℕ) = 64+64 by decide, slab_split 6 2368 64, slab_6_2368]
  rw [show (2368:ℕ)+64 = 2432 by decide, slab_6_2432]
  rfl

private theorem join_6_2304_192 : slabCounts 6 2304 192 = (65,0) := by
  rw [show (192:ℕ) = 64+128 by decide, slab_split 6 2304 64, slab_6_2304]
  rw [show (2304:ℕ)+64 = 2368 by decide, join_6_2368_128]
  rfl

private theorem join_6_2176_320 : slabCounts 6 2176 320 = (87,0) := by
  rw [show (320:ℕ) = 128+192 by decide, slab_split 6 2176 128, join_6_2176_128]
  rw [show (2176:ℕ)+128 = 2304 by decide, join_6_2304_192]
  rfl

private theorem join_6_1856_640 : slabCounts 6 1856 640 = (146,0) := by
  rw [show (640:ℕ) = 320+320 by decide, slab_split 6 1856 320, join_6_1856_320]
  rw [show (1856:ℕ)+320 = 2176 by decide, join_6_2176_320]
  rfl

private theorem join_6_1216_1280 : slabCounts 6 1216 1280 = (294,0) := by
  rw [show (1280:ℕ) = 640+640 by decide, slab_split 6 1216 640, join_6_1216_640]
  rw [show (1216:ℕ)+640 = 1856 by decide, join_6_1856_640]
  rfl

private theorem join_6_0_2496 : slabCounts 6 0 2496 = (294,0) := by
  rw [show (2496:ℕ) = 1216+1280 by decide, slab_split 6 0 1216, join_6_0_1216]
  rw [show (0:ℕ)+1216 = 1216 by decide, join_6_1216_1280]
  rfl

private theorem join_6_2496_128 : slabCounts 6 2496 128 = (2,0) := by
  rw [show (128:ℕ) = 64+64 by decide, slab_split 6 2496 64, slab_6_2496]
  rw [show (2496:ℕ)+64 = 2560 by decide, slab_6_2560]
  rfl

private theorem join_6_2688_128 : slabCounts 6 2688 128 = (19,0) := by
  rw [show (128:ℕ) = 64+64 by decide, slab_split 6 2688 64, slab_6_2688]
  rw [show (2688:ℕ)+64 = 2752 by decide, slab_6_2752]
  rfl

private theorem join_6_2624_192 : slabCounts 6 2624 192 = (19,0) := by
  rw [show (192:ℕ) = 64+128 by decide, slab_split 6 2624 64, slab_6_2624]
  rw [show (2624:ℕ)+64 = 2688 by decide, join_6_2688_128]
  rfl

private theorem join_6_2496_320 : slabCounts 6 2496 320 = (21,0) := by
  rw [show (320:ℕ) = 128+192 by decide, slab_split 6 2496 128, join_6_2496_128]
  rw [show (2496:ℕ)+128 = 2624 by decide, join_6_2624_192]
  rfl

private theorem join_6_2816_128 : slabCounts 6 2816 128 = (37,0) := by
  rw [show (128:ℕ) = 64+64 by decide, slab_split 6 2816 64, slab_6_2816]
  rw [show (2816:ℕ)+64 = 2880 by decide, slab_6_2880]
  rfl

private theorem join_6_3008_128 : slabCounts 6 3008 128 = (0,0) := by
  rw [show (128:ℕ) = 64+64 by decide, slab_split 6 3008 64, slab_6_3008]
  rw [show (3008:ℕ)+64 = 3072 by decide, slab_6_3072]
  rfl

private theorem join_6_2944_192 : slabCounts 6 2944 192 = (4,0) := by
  rw [show (192:ℕ) = 64+128 by decide, slab_split 6 2944 64, slab_6_2944]
  rw [show (2944:ℕ)+64 = 3008 by decide, join_6_3008_128]
  rfl

private theorem join_6_2816_320 : slabCounts 6 2816 320 = (41,0) := by
  rw [show (320:ℕ) = 128+192 by decide, slab_split 6 2816 128, join_6_2816_128]
  rw [show (2816:ℕ)+128 = 2944 by decide, join_6_2944_192]
  rfl

private theorem join_6_2496_640 : slabCounts 6 2496 640 = (62,0) := by
  rw [show (640:ℕ) = 320+320 by decide, slab_split 6 2496 320, join_6_2496_320]
  rw [show (2496:ℕ)+320 = 2816 by decide, join_6_2816_320]
  rfl

private theorem join_6_3136_128 : slabCounts 6 3136 128 = (0,0) := by
  rw [show (128:ℕ) = 64+64 by decide, slab_split 6 3136 64, slab_6_3136]
  rw [show (3136:ℕ)+64 = 3200 by decide, slab_6_3200]
  rfl

private theorem join_6_3328_128 : slabCounts 6 3328 128 = (0,0) := by
  rw [show (128:ℕ) = 64+64 by decide, slab_split 6 3328 64, slab_6_3328]
  rw [show (3328:ℕ)+64 = 3392 by decide, slab_6_3392]
  rfl

private theorem join_6_3264_192 : slabCounts 6 3264 192 = (0,0) := by
  rw [show (192:ℕ) = 64+128 by decide, slab_split 6 3264 64, slab_6_3264]
  rw [show (3264:ℕ)+64 = 3328 by decide, join_6_3328_128]
  rfl

private theorem join_6_3136_320 : slabCounts 6 3136 320 = (0,0) := by
  rw [show (320:ℕ) = 128+192 by decide, slab_split 6 3136 128, join_6_3136_128]
  rw [show (3136:ℕ)+128 = 3264 by decide, join_6_3264_192]
  rfl

private theorem join_6_3456_128 : slabCounts 6 3456 128 = (0,0) := by
  rw [show (128:ℕ) = 64+64 by decide, slab_split 6 3456 64, slab_6_3456]
  rw [show (3456:ℕ)+64 = 3520 by decide, slab_6_3520]
  rfl

private theorem join_6_3648_128 : slabCounts 6 3648 128 = (0,0) := by
  rw [show (128:ℕ) = 64+64 by decide, slab_split 6 3648 64, slab_6_3648]
  rw [show (3648:ℕ)+64 = 3712 by decide, slab_6_3712]
  rfl

private theorem join_6_3584_192 : slabCounts 6 3584 192 = (0,0) := by
  rw [show (192:ℕ) = 64+128 by decide, slab_split 6 3584 64, slab_6_3584]
  rw [show (3584:ℕ)+64 = 3648 by decide, join_6_3648_128]
  rfl

private theorem join_6_3456_320 : slabCounts 6 3456 320 = (0,0) := by
  rw [show (320:ℕ) = 128+192 by decide, slab_split 6 3456 128, join_6_3456_128]
  rw [show (3456:ℕ)+128 = 3584 by decide, join_6_3584_192]
  rfl

private theorem join_6_3136_640 : slabCounts 6 3136 640 = (0,0) := by
  rw [show (640:ℕ) = 320+320 by decide, slab_split 6 3136 320, join_6_3136_320]
  rw [show (3136:ℕ)+320 = 3456 by decide, join_6_3456_320]
  rfl

private theorem join_6_2496_1280 : slabCounts 6 2496 1280 = (62,0) := by
  rw [show (1280:ℕ) = 640+640 by decide, slab_split 6 2496 640, join_6_2496_640]
  rw [show (2496:ℕ)+640 = 3136 by decide, join_6_3136_640]
  rfl

private theorem join_6_3776_128 : slabCounts 6 3776 128 = (0,0) := by
  rw [show (128:ℕ) = 64+64 by decide, slab_split 6 3776 64, slab_6_3776]
  rw [show (3776:ℕ)+64 = 3840 by decide, slab_6_3840]
  rfl

private theorem join_6_3968_128 : slabCounts 6 3968 128 = (15,15) := by
  rw [show (128:ℕ) = 64+64 by decide, slab_split 6 3968 64, slab_6_3968]
  rw [show (3968:ℕ)+64 = 4032 by decide, slab_6_4032]
  rfl

private theorem join_6_3904_192 : slabCounts 6 3904 192 = (15,15) := by
  rw [show (192:ℕ) = 64+128 by decide, slab_split 6 3904 64, slab_6_3904]
  rw [show (3904:ℕ)+64 = 3968 by decide, join_6_3968_128]
  rfl

private theorem join_6_3776_320 : slabCounts 6 3776 320 = (15,15) := by
  rw [show (320:ℕ) = 128+192 by decide, slab_split 6 3776 128, join_6_3776_128]
  rw [show (3776:ℕ)+128 = 3904 by decide, join_6_3904_192]
  rfl

private theorem join_6_4096_128 : slabCounts 6 4096 128 = (35,35) := by
  rw [show (128:ℕ) = 64+64 by decide, slab_split 6 4096 64, slab_6_4096]
  rw [show (4096:ℕ)+64 = 4160 by decide, slab_6_4160]
  rfl

private theorem join_6_4288_128 : slabCounts 6 4288 128 = (0,0) := by
  rw [show (128:ℕ) = 64+64 by decide, slab_split 6 4288 64, slab_6_4288]
  rw [show (4288:ℕ)+64 = 4352 by decide, slab_6_4352]
  rfl

private theorem join_6_4224_192 : slabCounts 6 4224 192 = (10,10) := by
  rw [show (192:ℕ) = 64+128 by decide, slab_split 6 4224 64, slab_6_4224]
  rw [show (4224:ℕ)+64 = 4288 by decide, join_6_4288_128]
  rfl

private theorem join_6_4096_320 : slabCounts 6 4096 320 = (45,45) := by
  rw [show (320:ℕ) = 128+192 by decide, slab_split 6 4096 128, join_6_4096_128]
  rw [show (4096:ℕ)+128 = 4224 by decide, join_6_4224_192]
  rfl

private theorem join_6_3776_640 : slabCounts 6 3776 640 = (60,60) := by
  rw [show (640:ℕ) = 320+320 by decide, slab_split 6 3776 320, join_6_3776_320]
  rw [show (3776:ℕ)+320 = 4096 by decide, join_6_4096_320]
  rfl

private theorem join_6_4416_128 : slabCounts 6 4416 128 = (0,0) := by
  rw [show (128:ℕ) = 64+64 by decide, slab_split 6 4416 64, slab_6_4416]
  rw [show (4416:ℕ)+64 = 4480 by decide, slab_6_4480]
  rfl

private theorem join_6_4608_128 : slabCounts 6 4608 128 = (32,32) := by
  rw [show (128:ℕ) = 64+64 by decide, slab_split 6 4608 64, slab_6_4608]
  rw [show (4608:ℕ)+64 = 4672 by decide, slab_6_4672]
  rfl

private theorem join_6_4544_192 : slabCounts 6 4544 192 = (60,60) := by
  rw [show (192:ℕ) = 64+128 by decide, slab_split 6 4544 64, slab_6_4544]
  rw [show (4544:ℕ)+64 = 4608 by decide, join_6_4608_128]
  rfl

private theorem join_6_4416_320 : slabCounts 6 4416 320 = (60,60) := by
  rw [show (320:ℕ) = 128+192 by decide, slab_split 6 4416 128, join_6_4416_128]
  rw [show (4416:ℕ)+128 = 4544 by decide, join_6_4544_192]
  rfl

private theorem join_6_4736_128 : slabCounts 6 4736 128 = (0,0) := by
  rw [show (128:ℕ) = 64+64 by decide, slab_split 6 4736 64, slab_6_4736]
  rw [show (4736:ℕ)+64 = 4800 by decide, slab_6_4800]
  rfl

private theorem join_6_4928_77 : slabCounts 6 4928 77 = (0,0) := by
  rw [show (77:ℕ) = 64+13 by decide, slab_split 6 4928 64, slab_6_4928]
  rw [show (4928:ℕ)+64 = 4992 by decide, slab_6_4992]
  rfl

private theorem join_6_4864_141 : slabCounts 6 4864 141 = (0,0) := by
  rw [show (141:ℕ) = 64+77 by decide, slab_split 6 4864 64, slab_6_4864]
  rw [show (4864:ℕ)+64 = 4928 by decide, join_6_4928_77]
  rfl

private theorem join_6_4736_269 : slabCounts 6 4736 269 = (0,0) := by
  rw [show (269:ℕ) = 128+141 by decide, slab_split 6 4736 128, join_6_4736_128]
  rw [show (4736:ℕ)+128 = 4864 by decide, join_6_4864_141]
  rfl

private theorem join_6_4416_589 : slabCounts 6 4416 589 = (60,60) := by
  rw [show (589:ℕ) = 320+269 by decide, slab_split 6 4416 320, join_6_4416_320]
  rw [show (4416:ℕ)+320 = 4736 by decide, join_6_4736_269]
  rfl

private theorem join_6_3776_1229 : slabCounts 6 3776 1229 = (120,120) := by
  rw [show (1229:ℕ) = 640+589 by decide, slab_split 6 3776 640, join_6_3776_640]
  rw [show (3776:ℕ)+640 = 4416 by decide, join_6_4416_589]
  rfl

private theorem join_6_2496_2509 : slabCounts 6 2496 2509 = (182,120) := by
  rw [show (2509:ℕ) = 1280+1229 by decide, slab_split 6 2496 1280, join_6_2496_1280]
  rw [show (2496:ℕ)+1280 = 3776 by decide, join_6_3776_1229]
  rfl

theorem seed_count_6 : slabCounts 6 0 5005 = (476,120) := by
  rw [show (5005:ℕ) = 2496+2509 by decide, slab_split 6 0 2496, join_6_0_2496]
  rw [show (0:ℕ)+2496 = 2496 by decide, join_6_2496_2509]
  rfl

#print axioms seed_count_6
end KiwiLean.AuditD7
