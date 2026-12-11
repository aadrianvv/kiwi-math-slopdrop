import KiwiLean.AuditD7.Numeric
namespace KiwiLean.AuditD7
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem slab_5_1920 : slabCounts 5 1920 64 = (47,0) := by decide +kernel
theorem slab_5_1984 : slabCounts 5 1984 64 = (7,0) := by decide +kernel
theorem slab_5_2048 : slabCounts 5 2048 64 = (0,0) := by decide +kernel
theorem slab_5_2112 : slabCounts 5 2112 64 = (0,0) := by decide +kernel
theorem slab_5_2176 : slabCounts 5 2176 64 = (0,0) := by decide +kernel
theorem slab_5_2240 : slabCounts 5 2240 64 = (15,15) := by decide +kernel
theorem slab_5_2304 : slabCounts 5 2304 64 = (15,15) := by decide +kernel
theorem slab_5_2368 : slabCounts 5 2368 64 = (21,21) := by decide +kernel
theorem slab_5_2432 : slabCounts 5 2432 64 = (9,9) := by decide +kernel
theorem slab_5_2496 : slabCounts 5 2496 64 = (0,0) := by decide +kernel
end KiwiLean.AuditD7
