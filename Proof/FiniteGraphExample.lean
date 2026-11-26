module

public import Proof.WitnessRealization
public import Proof.FiniteExample
import Mathlib.Tactic.Ring

/-! A certified graph size and false-approval probability for retention 3/5. -/
@[expose] public section
namespace WheelSecretSharing
open Blocks

private theorem univ_six : (Finset.univ : Finset (Fin 6)) = {0,1,2,3,4,5} := by decide

private theorem single_card : Fintype.card single.Site = 1 := Fintype.card_fin _
private theorem yCopies_card (m : ℕ) [NeZero m] : Fintype.card (yCopies m).Site = m :=
  Fintype.card_fin _

private theorem combine_card {J : Type} [Fintype J] [Nonempty J] (outer : Block J)
    (ks : J → Device) (Q : BernoulliWitness.Event J) :
    Fintype.card (combine outer ks Q).Site = ∑ j, Fintype.card (ks j).Site :=
  Fintype.card_sigma

private theorem anchor_card (r : ℕ) : Fintype.card (anchorDevice r).Site = 7^r := by
  induction r with
  | zero => exact single_card
  | succ r ih => rw [anchorDevice, combine_card]; simp [ih, pow_succ, Nat.mul_comm]

private theorem readout_card (m : ℕ) [NeZero m] (s : ℕ) (z : Bool) :
    Fintype.card (WheelReadout.readDevice m s z).Site = 1+s*(3+2*m) := by
  induction s generalizing z with
  | zero => rw [WheelReadout.readDevice, Nat.zero_mul, Nat.add_zero]; exact single_card
  | succ s ih =>
    rw [WheelReadout.readDevice, combine_card]
    rw [univ_six]
    norm_num [WheelReadout.children, single_card, yCopies_card, ih, Finset.sum_insert]
    ring

private theorem top_card (k : ℕ) (a y r : Device) : Fintype.card (TopWitness.top k a y r).Site =
    Fintype.card a.Site + 2*Fintype.card y.Site + Fintype.card r.Site + 2 + 2*k := by
  rw [TopWitness.top, combine_card, Fintype.sum_sum_type]
  rw [univ_six]
  simp [TopWitness.kids, erased, Fintype.sum_sum_type]
  change Fintype.card a.Site + (Fintype.card y.Site + (Fintype.card r.Site +
    (Fintype.card y.Site + (Fintype.card single.Site + Fintype.card single.Site)))) +
    ((∑ _ : Fin k, Fintype.card single.Site) + (∑ _ : Fin k, Fintype.card single.Site)) = _
  simp [single_card]
  omega

/-- Each Steane level has seven copies. Each readout level adds three direct
shares and two groups of `m` shares. The top graph adds `2*k` arm sites. -/
theorem constructed_player_count (k m s r : ℕ) [NeZero m] :
    Fintype.card (TopWitness.top k (anchorDevice r) (yCopies m)
      (WheelReadout.readDevice m s true)).Site = 7^r + 2*m + (1+s*(3+2*m)) + 2 + 2*k := by
  rw [top_card, anchor_card, yCopies_card, readout_card]

/-- At 60 percent independent retention a connected 5,134-player graph has
unconditional false-approval probability at least 99.0028 percent. -/
theorem SharpFalseApproval.finite_graph_above_99_percent :
    ∃ G : SimpleGraph (SharpFalseApproval.Vertex 5134), SharpFalseApproval.eligible G ∧
      (990028 : ℝ) / 1000000 ≤ SharpFalseApproval.falseApprovalMass G (3/5) := by
  have hx := anchorDevice_provides 4 X (by decide)
  have hz : Provides (WheelReadout.readDevice 18 68 true) Z false :=
    WheelReadout.readDevice_provides 18 68 true
  have h := TopWitness.false_approval_lower_size 21 (anchorDevice 4) (yCopies 18)
    (WheelReadout.readDevice 18 68 true) (3/5) (by norm_num) (by norm_num)
    hx (yCopies_provides 18) hz
  rw [constructed_player_count] at h
  obtain ⟨G, he, hp⟩ := h
  refine ⟨G, he, FalseApprovals.finite_witness_probability.trans ?_⟩
  simpa only [anchorDevice_prob, yCopies_prob, sub_sub_cancel, WheelReadout.readDevice_prob] using hp

end WheelSecretSharing
