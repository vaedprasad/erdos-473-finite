module

public import Erdos473.PrimeCount.FloorTable

/-!
# The finite floor-sum calculation

The kernel checks 25 groups of 5,000 terms. Their cumulative total is `12368280909`,
which gives the upper bound used in the prime-count estimate.
-/

@[expose] public section

-- The proof-valued definitions keep each large kernel calculation synchronous.
set_option linter.defProp false
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

section

namespace Erdos473PackedCredit
open Finset Erdos473PackedFloor Erdos473FloorScan Erdos473RatioCoefficients
def c5 : cumulative 5 = 9886727794 := by
  rw [show 5=0+5 by decide,split_group,c0]
  decide +kernel
end Erdos473PackedCredit

end

section

namespace Erdos473PackedCredit
open Finset Erdos473PackedFloor Erdos473FloorScan Erdos473RatioCoefficients
theorem certified_of (h : cumulative 125 = 12368280909) : (∑ m∈Icc 1 125000,point K coeff m) ≤ 12400000000 := by
  have cc (k : ℕ) : cumulative k = ∑ m∈Ico 1 (1+1000*k),pointFast m :=
    Erdos473GroupedSum.cumulative_eq pointFast 1000 k
  have eq : (∑ m∈Icc 1 125000,point K coeff m) = cumulative 125 := by
    rw [cc,show Ico 1 (1+1000*125)=Icc 1 125000 by ext i; simp only [mem_Icc,mem_Ico]; omega]
    exact sum_congr rfl fun m hm => (point_fast_eq (mem_Icc.mp hm).2).symm
  rw [eq,h]
  decide
end Erdos473PackedCredit

end

section

namespace Erdos473PackedCredit
open Finset Erdos473PackedFloor Erdos473FloorScan Erdos473RatioCoefficients
def c10 : cumulative 10 = 11331056000 := by
  rw [show 10=5+5 by decide,split_group,c5]
  decide +kernel
def c15 : cumulative 15 = 11651415964 := by
  rw [show 15=10+5 by decide,split_group,c10]
  decide +kernel
def c20 : cumulative 20 = 11836703713 := by
  rw [show 20=15+5 by decide,split_group,c15]
  decide +kernel
def c25 : cumulative 25 = 11944671031 := by
  rw [show 25=20+5 by decide,split_group,c20]
  decide +kernel
def c30 : cumulative 30 = 12019506218 := by
  rw [show 30=25+5 by decide,split_group,c25]
  decide +kernel
def c35 : cumulative 35 = 12081225461 := by
  rw [show 35=30+5 by decide,split_group,c30]
  decide +kernel
def c40 : cumulative 40 = 12136523616 := by
  rw [show 40=35+5 by decide,split_group,c35]
  decide +kernel
def c45 : cumulative 45 = 12174933136 := by
  rw [show 45=40+5 by decide,split_group,c40]
  decide +kernel
def c50 : cumulative 50 = 12203531204 := by
  rw [show 50=45+5 by decide,split_group,c45]
  decide +kernel
def c55 : cumulative 55 = 12222321836 := by
  rw [show 55=50+5 by decide,split_group,c50]
  decide +kernel
def c60 : cumulative 60 = 12247499029 := by
  rw [show 60=55+5 by decide,split_group,c55]
  decide +kernel
def c65 : cumulative 65 = 12265968048 := by
  rw [show 65=60+5 by decide,split_group,c60]
  decide +kernel
def c70 : cumulative 70 = 12279393673 := by
  rw [show 70=65+5 by decide,split_group,c65]
  decide +kernel
def c75 : cumulative 75 = 12291921210 := by
  rw [show 75=70+5 by decide,split_group,c70]
  decide +kernel
def c80 : cumulative 80 = 12303129422 := by
  rw [show 80=75+5 by decide,split_group,c75]
  decide +kernel
def c85 : cumulative 85 = 12311879306 := by
  rw [show 85=80+5 by decide,split_group,c80]
  decide +kernel
def c90 : cumulative 90 = 12320167382 := by
  rw [show 90=85+5 by decide,split_group,c85]
  decide +kernel
def c95 : cumulative 95 = 12328667836 := by
  rw [show 95=90+5 by decide,split_group,c90]
  decide +kernel
def c100 : cumulative 100 = 12335935302 := by
  rw [show 100=95+5 by decide,split_group,c95]
  decide +kernel
def c105 : cumulative 105 = 12344107490 := by
  rw [show 105=100+5 by decide,split_group,c100]
  decide +kernel
def c110 : cumulative 110 = 12351638987 := by
  rw [show 110=105+5 by decide,split_group,c105]
  decide +kernel
def c115 : cumulative 115 = 12357080749 := by
  rw [show 115=110+5 by decide,split_group,c110]
  decide +kernel
def c120 : cumulative 120 = 12363573318 := by
  rw [show 120=115+5 by decide,split_group,c115]
  decide +kernel
def c125 : cumulative 125 = 12368280909 := by
  rw [show 125=120+5 by decide,split_group,c120]
  decide +kernel
theorem certified : (∑ m∈Icc 1 125000,point K coeff m) ≤ 12400000000 := certified_of c125
end Erdos473PackedCredit

end
