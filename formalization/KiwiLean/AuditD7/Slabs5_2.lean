import KiwiLean.AuditD7.Numeric
namespace KiwiLean.AuditD7
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem slab_5_1280 : slabCounts 5 1280 64 = (6,0) := by decide +kernel
theorem slab_5_1344 : slabCounts 5 1344 64 = (18,0) := by decide +kernel
theorem slab_5_1408 : slabCounts 5 1408 64 = (26,0) := by decide +kernel
theorem slab_5_1472 : slabCounts 5 1472 64 = (23,0) := by decide +kernel
theorem slab_5_1536 : slabCounts 5 1536 64 = (48,0) := by decide +kernel
theorem slab_5_1600 : slabCounts 5 1600 64 = (30,0) := by decide +kernel
theorem slab_5_1664 : slabCounts 5 1664 64 = (49,0) := by decide +kernel
theorem slab_5_1728 : slabCounts 5 1728 64 = (40,0) := by decide +kernel
theorem slab_5_1792 : slabCounts 5 1792 64 = (8,0) := by decide +kernel
theorem slab_5_1856 : slabCounts 5 1856 64 = (30,0) := by decide +kernel
end KiwiLean.AuditD7
