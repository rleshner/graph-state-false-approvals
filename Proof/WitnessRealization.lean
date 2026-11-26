module
public import Proof.AnchorDevice
public import Proof.WheelReadout
public import Proof.TopWitness

/-! Every finite choice of the construction parameters gives a graph in the Challenge. -/
@[expose] public section
namespace WheelSecretSharing.SharpFalseApproval
open Blocks

theorem constructed_lower (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (k m s r : ℕ) (hm : 0 < m) :
    ∃ (n : ℕ) (G : SimpleGraph (Vertex n)), 0 < n ∧ eligible G ∧
      FalseApprovals.anchor p r * (1 - (1-p^2)^k) * (1-p^m)^2 *
        FalseApprovals.readout (1-p) m s ≤ falseApprovalMass G p := by
  let : NeZero m := ⟨hm.ne'⟩
  have suppliesX := anchorDevice_provides r X (by decide)
  have suppliesZ : Provides (WheelReadout.readDevice m s true) Z false :=
    WheelReadout.readDevice_provides m s true
  simpa only [anchorDevice_prob, yCopies_prob, sub_sub_cancel, WheelReadout.readDevice_prob]
    using TopWitness.false_approval_lower k (anchorDevice r) (yCopies m)
      (WheelReadout.readDevice m s true) p hp₀ hp₁ suppliesX (yCopies_provides m) suppliesZ

end WheelSecretSharing.SharpFalseApproval
