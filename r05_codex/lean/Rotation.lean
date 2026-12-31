import Init
namespace Shared

-- Rational comparisons used in the rotation argument. Continuous volume
-- and clipped-tube estimates are derived separately.
theorem parameter_ball : (7 + 22*20480)^120 ≤ 2^1917 * 7^120 := by decide +kernel

theorem clippedCap : 4*256*5040*16 < 3*2027025*15 := by decide +kernel

theorem exp_gap :
    2^(1917+3+3627) * (2*1000000 + 5*192019)^8192 <
    7^3627 * (2*1000000)^8192 := by decide +kernel

theorem forced_misses (hits : Nat) (h : hits < 3627) : 4566 ≤ 8192-hits := by omega

#print axioms parameter_ball
#print axioms clippedCap
#print axioms exp_gap
#print axioms forced_misses
end Shared
