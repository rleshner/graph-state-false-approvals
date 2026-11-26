module

public import Proof.WheelWithArms
public import Proof.GateLibrary

/-! Two orientations of the six-player wheel encoding. In either orientation
one triple can directly realize the port observable, while the alternate
triple carries two Y factors and one copy of the same observable. -/
@[expose] public section
namespace WheelSecretSharing.WheelSeed

open Blocks ArmedWheel

/-- The Challenge's intersecting coalition condition also gives intersection of words. -/
theorem intersecting_of_eligible {n} {G : SimpleGraph (SharpFalseApproval.Vertex n)}
    (h : SharpFalseApproval.eligible G) : Fusion.Intersecting G none := by
  classical
  intro x y xc yc xd yd
  let carriers (s : Finset (Option (Fin n))) := Finset.univ.filter fun i =>
    Fusion.label G s (some i) ≠ I
  have hcarrier {s} (cs : Fusion.Clean G s) (ds : Fusion.label G s none ≠ I) :
      SharpFalseApproval.approved G (carriers s) := by
    have eqL (u : Option (Fin n)) : SharpFalseApproval.label G s u = Fusion.label G s u := by
      unfold SharpFalseApproval.label Fusion.label
      congr 1
      by_cases h : u∈s <;> simp [h]
    refine ⟨s, ?_,eqL _ ▸ ds,fun u => eqL u ▸ cs u⟩
    intro i hi
    rw [eqL]
    simpa [carriers] using hi
  obtain ⟨i,hix,hiy⟩ := h.2.2 _ _ (hcarrier xc xd) (hcarrier yc yd)
  exact ⟨some i,by simp,(Finset.mem_filter.mp hix).2,(Finset.mem_filter.mp hiy).2⟩

/-- The unpermuted family as connected, intersecting replacement blocks. -/
def armedBlock (k : ℕ) : Block (Fin (6+(k+k))) :=
  ⟨wheel k,wheel_connected k,intersecting_of_eligible (wheel_eligible k)⟩

def oldPlayer (z : Bool) (i : Fin 6) : Fin 6 :=
  if z then #[0,1,5,3,4,2][i.val]! else #[0,4,5,1,3,2][i.val]!
def newPlayer (z : Bool) (i : Fin 6) : Fin 6 :=
  if z then #[0,1,5,3,4,2][i.val]! else #[0,3,5,4,1,2][i.val]!

def perm (z : Bool) : Fin 6 ≃ Fin 6 where
  toFun := oldPlayer z
  invFun := newPlayer z
  left_inv := (by decide : ∀ z i, newPlayer z (oldPlayer z i) = i) z
  right_inv := (by decide : ∀ z i, oldPlayer z (newPlayer z i) = i) z

def renumber (z : Bool) : Option (Fin 6) ≃ SharpFalseApproval.Vertex (6+(0+0)) :=
  (perm z).optionCongr

def smallGraph (z : Bool) : SimpleGraph (Option (Fin 6)) := (wheel 0).comap (renumber z)

private theorem pullLabel {A B : Type} (G : SimpleGraph B) (e : A ≃ B) (s : Finset A) (u : A) :
    Fusion.label (G.comap e) s u = Fusion.label G (s.map e.toEmbedding) (e u) := by
  classical
  simp [Fusion.label, SimpleGraph.comap, Finset.filter_map]
  congr 1

/-- Relabel the outputs of a block and preserve both of its properties. -/
def relabelBlock {A B : Type} (H : Block B) (e : Option A ≃ Option B) (hd : e none = none) : Block A where
  graph := H.graph.comap e
  connected := by
    let f : H.graph.comap e ≃g H.graph := { toEquiv := e, map_rel_iff' := Iff.rfl }
    exact f.connected_iff.mpr H.connected
  intersecting := by
    intro x y xc yc xd yd
    have transClean {s} (h : Fusion.Clean (H.graph.comap e) s) :
        Fusion.Clean H.graph (s.map e.toEmbedding) := by
      intro u; obtain ⟨u,rfl⟩ := e.surjective u; rw [←pullLabel]; exact h _
    obtain ⟨u,hu,hx,hy⟩ := H.intersecting (x.map e.toEmbedding) (y.map e.toEmbedding)
      (transClean xc) (transClean yc) (by simpa only [pullLabel,hd] using xd)
      (by simpa only [pullLabel,hd] using yd)
    obtain ⟨u,rfl⟩ := e.surjective u
    exact ⟨u,fun he => hu ((congrArg e he).trans hd),pullLabel _ _ x u ▸ hx, pullLabel _ _ y u ▸ hy⟩

def smallBlock (z : Bool) : Block (Fin 6) := relabelBlock (armedBlock 0) (renumber z) rfl

abbrev axis (z : Bool) : Pauli := if z then Z else X

def direct (z : Bool) : Finset (Option (Fin 6)) := if z then {some 0} else {none}
def alternate (z : Bool) : Finset (Option (Fin 6)) :=
  if z then {some 3,some 4} else {none,some 3,some 4,some 5}

/-- Direct output pattern in the original unencoded shares. -/
def directOut (z : Bool) (i : Fin 6) : Pauli :=
  if i.val < 3 then (if i=0 ∧ z then X else Z) else I

/-- Complementary output pattern with the two shareable Y factors. -/
def alternateOut (z : Bool) (i : Fin 6) : Pauli :=
  if i.val < 3 then I else if i=5 then axis z else Y

private def actual (z : Bool) (s : Finset (Option (Fin 6))) (u : Option (Fin 6)) : Pauli :=
  (decide (u∈s), decide ((s.filter fun w => adjacent ((numbering 0).symm (renumber z w))
    ((numbering 0).symm (renumber z u))=true).card % 2 = 1))

private theorem actual_eq (z : Bool) (s : Finset (Option (Fin 6))) (u : Option (Fin 6)) :
    Fusion.label (smallGraph z) s u = actual z s u := by
  classical
  unfold Fusion.label actual
  congr 1
  · by_cases h : u∈s <;> simp [h]
  · congr 3
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro i _
    rfl

theorem direct_labels (z : Bool) (u : Option (Fin 6)) :
    Fusion.label (smallBlock z).graph (direct z) u =
      u.elim (axis z) (directOut z) := by
  change Fusion.label (smallGraph z) _ _ = _
  rw [actual_eq]
  exact (by decide : ∀ z u, actual z (direct z) u = u.elim (axis z) (directOut z)) z u

theorem alternate_labels (z : Bool) (u : Option (Fin 6)) :
    Fusion.label (smallBlock z).graph (alternate z) u =
      u.elim (axis z) (alternateOut z) := by
  change Fusion.label (smallGraph z) _ _ = _
  rw [actual_eq]
  exact (by decide : ∀ z u, actual z (alternate z) u = u.elim (axis z) (alternateOut z)) z u


abbrev OuterPlayer (k : ℕ) := Fin 6 ⊕ (Fin k ⊕ Fin k)

/-- Pull the dealer out of the seven core vertices, leaving six core players. -/
def siteEquiv (k : ℕ) : Option (OuterPlayer k) ≃ Site k where
  toFun
    | none => core 0
    | some (.inl i) => core i.succ
    | some (.inr j) => .inr j
  invFun
    | .inl i => Fin.cases none (fun j => some (.inl j)) i
    | .inr j => some (.inr j)
  left_inv := by rintro (_|i|j) <;> simp
  right_inv := by
    rintro (i|j)
    · refine Fin.cases ?_ (fun j => ?_) i <;> simp [core]
    · rfl

def outerEquiv (k : ℕ) := (siteEquiv k).trans (numbering k)

def outerBlock (k : ℕ) : Block (OuterPlayer k) :=
  relabelBlock (armedBlock k) (outerEquiv k) (number_dealer k)

def outerTicket {k} (i : Fin k) : Finset (Option (OuterPlayer k)) :=
  (ticketSelector i).map (siteEquiv k).symm.toEmbedding

def outerHidden (k : ℕ) : Finset (Option (OuterPlayer k)) :=
  (hiddenSelector k).map (siteEquiv k).symm.toEmbedding

def outerTicketOut {k} (i : Fin k) : OuterPlayer k → Pauli
  | .inl j => if j=0 then Z else I
  | .inr (.inl j) => if i=j then X else I
  | .inr (.inr j) => if i=j then Z else I

def outerHiddenOut (k : ℕ) : OuterPlayer k → Pauli
  | .inl j => if j=2 then X else if j=1 ∨ j=3 then Y else I
  | .inr _ => I

private theorem sameLabel {n : ℕ} (G : SimpleGraph (SharpFalseApproval.Vertex n))
    (s : Finset (SharpFalseApproval.Vertex n)) (u : SharpFalseApproval.Vertex n) :
    Fusion.label G s u = SharpFalseApproval.label G s u := by
  classical
  unfold SharpFalseApproval.label Fusion.label
  congr 1
  by_cases h : u∈s <;> simp [h]

private theorem outerLabel {k} (x : Finset (Site k)) (u : Option (OuterPlayer k)) :
    Fusion.label (outerBlock k).graph (x.map (siteEquiv k).symm.toEmbedding) u =
    rawLabel x (siteEquiv k u) := by
  change Fusion.label ((wheel k).comap (outerEquiv k)) _ _ = _
  rw [pullLabel,sameLabel]
  have he : (x.map (siteEquiv k).symm.toEmbedding).map (outerEquiv k).toEmbedding =
      x.map (numbering k).toEmbedding := by
    ext w
    simp only [Finset.mem_map,Equiv.toEmbedding_apply,outerEquiv,Equiv.trans_apply]
    constructor
    · rintro ⟨_,⟨a, ha, rfl⟩, rfl⟩
      exact ⟨a,ha,by simp⟩
    · rintro ⟨a,ha,rfl⟩; exact ⟨_,⟨a,ha,rfl⟩,by simp⟩
  rw [he]
  exact label_numbered x _

theorem outer_ticket_labels {k} (i : Fin k) (u : Option (OuterPlayer k)) :
    Fusion.label (outerBlock k).graph (outerTicket i) u = u.elim X (outerTicketOut i) := by
  unfold outerTicket
  rw [outerLabel,ticket_word]
  rcases u with _|j|j|j
  · simp [siteEquiv,ticketLabel,X]
  · fin_cases j <;> simp +decide [siteEquiv,ticketLabel,outerTicketOut,X,Z,I]
  · by_cases h : i=j <;> simp [siteEquiv,ticketLabel,outerTicketOut,h,X,I]
  · by_cases h : i=j <;> simp [siteEquiv,ticketLabel,outerTicketOut,h,Z,I]

theorem outer_hidden_labels (k : ℕ) (u : Option (OuterPlayer k)) :
    Fusion.label (outerBlock k).graph (outerHidden k) u = u.elim X (outerHiddenOut k) := by
  unfold outerHidden
  rw [outerLabel,hidden_word]
  rcases u with _|j|j|j
  · simp [siteEquiv,hiddenLabel,X]
  · fin_cases j <;> simp +decide [siteEquiv,hiddenLabel,outerHiddenOut,X,Y,I]
  · simp [siteEquiv,hiddenLabel,outerHiddenOut,I]
  · simp [siteEquiv,hiddenLabel,outerHiddenOut,I]

end WheelSecretSharing.WheelSeed
