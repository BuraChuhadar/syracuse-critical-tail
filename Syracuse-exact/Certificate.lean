import Table

namespace Syracuse

set_option maxHeartbeats 0 in
/-- Native replay of the integer comparisons, containing no assumptions on the law. -/
theorem checked17 : passes 16 = true := by native_decide

#print axioms checked17
end Syracuse

