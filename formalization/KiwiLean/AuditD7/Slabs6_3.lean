import KiwiLean.AuditD7.Numeric
namespace KiwiLean.AuditD7
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem slab_6_1920 : slabCounts 6 1920 64 = (0,0) := by decide +kernel
theorem slab_6_1984 : slabCounts 6 1984 64 = (0,0) := by decide +kernel
theorem slab_6_2048 : slabCounts 6 2048 64 = (24,0) := by decide +kernel
theorem slab_6_2112 : slabCounts 6 2112 64 = (35,0) := by decide +kernel
theorem slab_6_2176 : slabCounts 6 2176 64 = (0,0) := by decide +kernel
theorem slab_6_2240 : slabCounts 6 2240 64 = (22,0) := by decide +kernel
theorem slab_6_2304 : slabCounts 6 2304 64 = (22,0) := by decide +kernel
theorem slab_6_2368 : slabCounts 6 2368 64 = (15,0) := by decide +kernel
theorem slab_6_2432 : slabCounts 6 2432 64 = (28,0) := by decide +kernel
theorem slab_6_2496 : slabCounts 6 2496 64 = (2,0) := by decide +kernel
end KiwiLean.AuditD7
