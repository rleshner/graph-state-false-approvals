module

public import Proof.Amplification
import Mathlib.Tactic.NormNum

/-! Rational lower bound for the 5,134-player example at three-fifths retention. -/
@[expose] public section

namespace WheelSecretSharing.FalseApprovals

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
/-- The product of the probabilities of the explicit, disjoint witnesses is
at least 99.0028 percent. This inequality rounds the witness probability down. -/
theorem finite_witness_probability :
    (990028 : ℝ) / 1000000 ≤
      anchor (3/5) 4 * (1-(1-(3/5:ℝ)^2)^21) * (1-(3/5:ℝ)^18)^2 *
        readout (1-3/5) 18 68 := by
  norm_num [anchor, steane, readout]

end WheelSecretSharing.FalseApprovals
