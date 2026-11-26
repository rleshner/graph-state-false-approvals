module
public import Proof.GateComposition
public import Proof.SteaneGate
public import Proof.Amplification

/-! A concrete connected graph for each level of Steane encoding of the distinguished share. -/
@[expose] public section
namespace WheelSecretSharing.Blocks
open BernoulliWitness

noncomputable def anchorDevice : ℕ → Device
  | 0 => single
  | r+1 => combine SteaneGate.block (fun _ => anchorDevice r) SteaneGate.qualifies

theorem anchorDevice_prob (p : ℝ) (r : ℕ) :
    (anchorDevice r).prob p = FalseApprovals.anchor p r := by
  induction r with
  | zero => exact single_prob p
  | succ r ih =>
    let E := fun _ : Fin 7 => (anchorDevice r).event
    change mass p (fun B => SteaneGate.qualifies (markers E B)) = FalseApprovals.steane _
    rw [mass_markers_identical p (FalseApprovals.anchor p r) E SteaneGate.qualifies (fun _ => ih)]
    exact SteaneGate.mass_qualifies _

private theorem swap_clean (L : Pauli) (h : L ≠ Y) : L.swap ≠ Y := by
  rintro hh
  exact h (congrArg Prod.swap hh)

theorem anchorDevice_provides (r : ℕ) (L : Pauli) (hL : L ≠ Y) :
    Provides (anchorDevice r) L true := by
  induction r generalizing L with
  | zero =>
    have h := single_provides L
    simpa [hL, anchorDevice] using h
  | succ r ih =>
    let kids := fun _ : Fin 7 => anchorDevice r
    intro B hB
    let M := markers (fun i => (kids i).event) B
    have hm : SteaneGate.qualifies M := hB
    have hex : Offers SteaneGate.block.graph M L true := by
      have hh := SteaneGate.offers_XZ M hm
      obtain ⟨a,b⟩ := L
      cases a <;> cases b
      · exact offers_identity _ _ _
      · exact hh.2
      · exact hh.1
      · exact (hL rfl).elim
    obtain ⟨u,hu,us,uc⟩ := hex
    rw [←hu]
    apply offer_lift SteaneGate.block kids SteaneGate.qualifies B u true uc
    intro i
    let T := Fusion.label SteaneGate.block.graph u (some i)
    by_cases hi : i ∈ M
    · exact ih T.swap (swap_clean T (uc rfl _)) _ ((marked_iff kids B i).mp hi)
    · rw [us i hi]
      exact offers_identity _ _ _

end WheelSecretSharing.Blocks
