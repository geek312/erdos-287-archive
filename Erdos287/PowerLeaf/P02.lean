import Erdos287.PowerTest

namespace Erdos287.Power
set_option maxRecDepth 40000

def row3888_2 : Row :=   ⟨18276384391,183,[(3,2,[2]),(5,2,[2,2]),(11,2,[2,5]),(73,5,[2,2,2,3,3]),(19,2,[2,3,3]),(758671,6,[2,3,5,11,11,11,19]),(18276384391,6,[2,3,5,11,73,758671])]⟩
theorem single3888_2 : test (271*(6*18177444127^183)/100) (271*(6*18276384391^183)/100) [row3888_2] = true := by decide +kernel
end Erdos287.Power
