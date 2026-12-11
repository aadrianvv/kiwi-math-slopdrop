import KiwiLean.AuditD7.Numeric
namespace KiwiLean.AuditD7
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem slab_6_3840 : slabCounts 6 3840 64 = (0,0) := by decide +kernel
theorem slab_6_3904 : slabCounts 6 3904 64 = (0,0) := by decide +kernel
theorem slab_6_3968 : slabCounts 6 3968 64 = (0,0) := by decide +kernel
theorem slab_6_4032 : slabCounts 6 4032 64 = (15,15) := by decide +kernel
theorem slab_6_4096 : slabCounts 6 4096 64 = (15,15) := by decide +kernel
theorem slab_6_4160 : slabCounts 6 4160 64 = (20,20) := by decide +kernel
theorem slab_6_4224 : slabCounts 6 4224 64 = (10,10) := by decide +kernel
theorem slab_6_4288 : slabCounts 6 4288 64 = (0,0) := by decide +kernel
theorem slab_6_4352 : slabCounts 6 4352 64 = (0,0) := by decide +kernel
theorem slab_6_4416 : slabCounts 6 4416 64 = (0,0) := by decide +kernel
end KiwiLean.AuditD7
