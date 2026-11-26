module

public import Proof.GateComposition
public import Proof.WheelSeed
public import Proof.SeedProbability
public import Proof.GraphTransport

/-! The physical false-approval event, with the erased and surviving block roles
tracked separately. Every probability below counts all physical coalitions. -/
@[expose] public section
namespace WheelSecretSharing.TopWitness

open Blocks BernoulliWitness WheelSeed SeedProbability
open scoped Classical

/-- The four active core players carry the distinguished surviving share and
three readouts on the lost shares. Remaining vertices carry single shares. -/
noncomputable def kids (k : ℕ) (anchor y read : Device) : SeedIndex k → Device
  | .inl j => match j.val with
      | 0 => anchor
      | 1 | 3 => erased y
      | 2 => erased read
      | _ => single
  | .inr _ => single

noncomputable def top (k : ℕ) (a y r : Device) : Device :=
  combine (outerBlock k) (kids k a y r) (outerRule k)

private theorem top_probability (k : ℕ) (a y r : Device) (p : ℝ) :
    (top k a y r).prob p = a.prob p * (1-(1-p^2)^k) * (y.prob (1-p))^2 * r.prob (1-p) := by
  change mass p (fun B => outerRule k (markers (fun j => (kids k a y r j).event) B)) = _
  rw [mass_markers]
  apply outer_probability
  · rfl
  · exact erased_prob _ _
  · exact erased_prob _ _
  · exact erased_prob _ _
  · intro _; exact single_prob _
  · intro _; exact single_prob _

private theorem approval (k : ℕ) (a y r : Device) (ha : Provides a X true) :
    Provides (top k a y r) X true := by
  intro B h
  let D := kids k a y r
  let M := markers (fun j => (D j).event) B
  change outerRule k M at h
  obtain ⟨h0,_,_,_,i,ht,hv⟩ := h
  have lm {j : SeedIndex k} (hj : j ∈ M) : (D j).event (blockPart B j) :=
    (marked_iff D B j).mp hj
  let u := outerTicket i
  have hd : Fusion.label (outerBlock k).graph u none = X := by rw [outer_ticket_labels]; rfl
  rw [←hd]
  apply offer_lift (outerBlock k) D (outerRule k) B u true
  · intro _ v
    rw [outer_ticket_labels]
    cases v with
    | none => change X ≠ (true,true); decide
    | some j =>
      rcases j with j|j
      · by_cases hj : j=0 <;> simp [outerTicketOut,hj,X,Z,I]
      · rcases j with t|v
        · by_cases hi : i=t <;> simp [outerTicketOut,hi,X,I]
        · by_cases hi : i=v <;> simp [outerTicketOut,hi,X,Z,I]
  · intro j
    rw [outer_ticket_labels]
    rcases j with j|(t|v)
    · fin_cases j
      · exact ha _ (lm h0)
      all_goals exact offers_identity _ _ _
    · by_cases he : i=t
      · subst t
        simp only [Option.elim_some, outerTicketOut, ite_true, eq_self]
        exact single_provides Z _ (lm ht)
      · simpa [he,outerTicketOut] using (offers_identity (D (.inr (.inl t))).code.graph _ true)
    · by_cases he : i=v
      · subst v
        simp only [Option.elim_some, outerTicketOut, ite_true, eq_self]
        exact single_provides X _ (lm hv)
      · simpa [he,outerTicketOut] using (offers_identity (D (.inr (.inr v))).code.graph _ true)

private theorem obstruction (k : ℕ) (a y r : Device)
    (hy : Provides y Y false) (hr : Provides r Z false) :
    ∀ B, (top k a y r).event B → Offers (top k a y r).code.graph Bᶜ X false := by
  intro B h
  let D := kids k a y r
  let M := markers (fun j => (D j).event) B
  change outerRule k M at h
  obtain ⟨_,h1,h2,h3,_⟩ := h
  have lm {j : SeedIndex k} (hj : j ∈ M) : (D j).event (blockPart B j) :=
    (marked_iff D B j).mp hj
  let u := outerHidden k
  have hd : Fusion.label (outerBlock k).graph u none = X := by rw [outer_hidden_labels]; rfl
  rw [←hd]
  let C : Finset (top k a y r).Site := Bᶜ
  apply offer_lift (outerBlock k) D (outerRule k) C u false (by simp)
  intro j
  have hc : blockPart C j = (blockPart B j)ᶜ := by
    ext c
    simp only [blockPart, Finset.mem_filter, Finset.mem_univ, true_and, C]
    simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (Finset.mem_compl (α := (top k a y r).Site))
  rw [outer_hidden_labels, hc]
  rcases j with j|j
  · fin_cases j
    · exact offers_identity _ _ _
    · exact hy _ (lm h1)
    · exact hr _ (lm h2)
    · exact hy _ (lm h3)
    · exact offers_identity _ _ _
    · exact offers_identity _ _ _
  · exact offers_identity _ _ _

/-- Unconditional false approvals in an actual connected finite graph, built
from any devices supplying the three specified physical readouts. -/
theorem false_approval_lower_size (k : ℕ) (a y r : Device) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha : Provides a X true)
    (hy : Provides y Y false) (hr : Provides r Z false) :
    ∃ G : SimpleGraph (SharpFalseApproval.Vertex (Fintype.card (top k a y r).Site)),
      SharpFalseApproval.eligible G ∧
      a.prob p * (1-(1-p^2)^k) * (y.prob (1-p))^2 * r.prob (1-p) ≤
        SharpFalseApproval.falseApprovalMass G p := by
  rw [←top_probability k a y r p]
  exact realize_false_event_size (top k a y r) p hp0 hp1 (approval k a y r ha) (obstruction k a y r hy hr)

theorem false_approval_lower (k : ℕ) (a y r : Device) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha : Provides a X true)
    (hy : Provides y Y false) (hr : Provides r Z false) :
    ∃ (n : ℕ) (G : SimpleGraph (SharpFalseApproval.Vertex n)),
      0 < n ∧ SharpFalseApproval.eligible G ∧
      a.prob p * (1-(1-p^2)^k) * (y.prob (1-p))^2 * r.prob (1-p) ≤
        SharpFalseApproval.falseApprovalMass G p := by
  obtain ⟨G, he, hp⟩ := false_approval_lower_size k a y r p hp0 hp1 ha hy hr
  exact ⟨_, G, Fintype.card_pos, he, hp⟩

end WheelSecretSharing.TopWitness
