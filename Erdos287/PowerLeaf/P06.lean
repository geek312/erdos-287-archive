import Erdos287.PowerTest

namespace Erdos287.Power
set_option maxRecDepth 40000

def row3888_6 : Row :=   ⟨18677522953,183,[(3,2,[2]),(5,2,[2,2]),(11,2,[2,5]),(541,2,[2,2,3,3,3,5]),(1453,2,[2,2,3,11,11]),(43591,11,[2,3,5,1453]),(18677522953,5,[2,2,2,3,3,11,541,43591])]⟩
theorem single3888_6 : test (271*(6*18576401471^183)/100) (271*(6*18677522953^183)/100) [row3888_6] = true := by decide +kernel
end Erdos287.Power
