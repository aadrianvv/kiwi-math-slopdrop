import KiwiLean.AuditD7.Numeric
namespace KiwiLean.AuditD7
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem slab_6_2560 : slabCounts 6 2560 64 = (0,0) := by decide +kernel
theorem slab_6_2624 : slabCounts 6 2624 64 = (0,0) := by decide +kernel
theorem slab_6_2688 : slabCounts 6 2688 64 = (0,0) := by decide +kernel
theorem slab_6_2752 : slabCounts 6 2752 64 = (19,0) := by decide +kernel
theorem slab_6_2816 : slabCounts 6 2816 64 = (11,0) := by decide +kernel
theorem slab_6_2880 : slabCounts 6 2880 64 = (26,0) := by decide +kernel
theorem slab_6_2944 : slabCounts 6 2944 64 = (4,0) := by decide +kernel
theorem slab_6_3008 : slabCounts 6 3008 64 = (0,0) := by decide +kernel
theorem slab_6_3072 : slabCounts 6 3072 64 = (0,0) := by decide +kernel
theorem slab_6_3136 : slabCounts 6 3136 64 = (0,0) := by decide +kernel
end KiwiLean.AuditD7
