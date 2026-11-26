module

public import Proof.GateComposition
public import Proof.WheelSeed
public import Proof.SeedProbability
public import Proof.ReadoutLimit
import Mathlib.Tactic.FinCases

/-! Graph realization and exact probability of each recursive wheel readout. -/

@[expose] public section
namespace WheelSecretSharing.WheelReadout

open Blocks BernoulliWitness SeedProbability WheelSeed

/-- Each level uses three direct shares, two groups for Y and one earlier readout. -/
noncomputable def children (m : ℕ) [NeZero m] (last : Device) (i : Fin 6) : Device :=
  match i.val with
  | 0 | 1 | 2 => single
  | 3 | 4 => yCopies m
  | _ => last

/-- The port changes axis at each substitution because joining graph ports swaps X and Z. -/
noncomputable def readDevice (m : ℕ) [NeZero m] : ℕ → Bool → Device
  | 0, _ => single
  | s+1, z => combine (smallBlock z) (children m (readDevice m s (!z))) wheelRule

private theorem single_any (L : Pauli) : Provides single L false :=
  fun B h => offers_forget (single_provides L B h)

theorem readDevice_provides (m : ℕ) [NeZero m] (s : ℕ) (z : Bool) :
    Provides (readDevice m s z) (axis z) false := by
  induction s generalizing z with
  | zero => exact single_any _
  | succ s ih =>
    intro B h
    let D := children m (readDevice m s (!z))
    let M := markers (fun j => (D j).event) B
    change wheelRule M at h
    have lm {j : Fin 6} (hj : j ∈ M) : (D j).event (blockPart B j) := (marked_iff D B j).mp hj
    change Offers (combine (smallBlock z) D wheelRule).code.graph B (axis z) false
    rcases h with ⟨h0,h1,h2⟩ | ⟨h3,h4,h5⟩
    · have hd : Fusion.label (smallBlock z).graph (direct z) none = axis z := direct_labels z none
      rw [←hd]
      apply offer_lift (smallBlock z) D wheelRule B (direct z) false (by simp)
      intro j
      rw [direct_labels]
      fin_cases j
      · exact single_any _ _ (lm h0)
      · exact single_any _ _ (lm h1)
      · exact single_any _ _ (lm h2)
      all_goals exact offers_identity _ _ _
    · have hd : Fusion.label (smallBlock z).graph (alternate z) none = axis z := alternate_labels z none
      rw [←hd]
      apply offer_lift (smallBlock z) D wheelRule B (alternate z) false (by simp)
      intro j
      rw [alternate_labels]
      fin_cases j
      · exact offers_identity _ _ _
      · exact offers_identity _ _ _
      · exact offers_identity _ _ _
      · exact yCopies_provides m _ (lm h3)
      · exact yCopies_provides m _ (lm h4)
      · have he : (axis z).swap = axis (!z) := by cases z <;> rfl
        change Offers _ _ (axis z).swap false
        rw [he]
        exact ih (!z) _ (lm h5)

theorem readDevice_prob (m : ℕ) [NeZero m] (s : ℕ) (z : Bool) (q : ℝ) :
    (readDevice m s z).prob q = FalseApprovals.readout q m s := by
  induction s generalizing z with
  | zero => exact single_prob _
  | succ s ih =>
    let D := children m (readDevice m s (!z))
    change mass q (fun B => wheelRule (markers (fun j => (D j).event) B)) = _
    rw [mass_markers]
    apply wheel_probability
    · exact single_prob _
    · exact single_prob _
    · exact single_prob _
    · exact yCopies_prob m _
    · exact yCopies_prob m _
    · exact ih _

end WheelSecretSharing.WheelReadout
