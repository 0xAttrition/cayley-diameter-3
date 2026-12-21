import Cay_12_3_684
import Cay_15_3_1176
import Cay_16_3_1458
import Cay_17_3_1650
import Cay_18_3_1911

open DD

/-- `HasCayley d k n` says that some group of order `n` has a `d`-regular Cayley graph of diameter `k`. -/
theorem five_cayley_graphs :
    HasCayley 12 3 684 ∧ HasCayley 15 3 1176 ∧ HasCayley 16 3 1458 ∧ HasCayley 17 3 1650 ∧ HasCayley 18 3 1911 :=
  ⟨Cay_12_3_684.main, Cay_15_3_1176.main, Cay_16_3_1458.main, Cay_17_3_1650.main, Cay_18_3_1911.main⟩

#print axioms five_cayley_graphs
