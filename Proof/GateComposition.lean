module
public import Proof.GateLibrary
public import Proof.BlockEncoding
public import Proof.BernoulliWitness

/-! A physical graph block equipped with an event on independently sampled shares. -/
@[expose] public section
namespace WheelSecretSharing.Blocks
open BernoulliWitness
open scoped Classical

structure Device where
  Site : Type
  finite : Fintype Site
  inhabited : Nonempty Site
  code : Block Site
  event : Event Site

attribute [instance] Device.finite Device.inhabited

noncomputable def Device.prob (D : Device) (p : ℝ) : ℝ := mass p D.event

def Provides (D : Device) (L : Pauli) (c : Bool) : Prop :=
  ∀ B, D.event B → Offers D.code.graph B L c

noncomputable def single : Device where
  Site := Fin 1
  finite := inferInstance
  inhabited := inferInstance
  code := complete _
  event := fun B => B = Finset.univ

theorem single_prob (p : ℝ) : single.prob p = p := by
  change mass p (fun B : Finset (Fin 1) => B = Finset.univ) = p
  rw [mass_full]
  simp

theorem single_provides (L : Pauli) : Provides single L (decide (L ≠ Y)) :=
  fun B h => singleton_all B h L

noncomputable def yCopies (m : ℕ) [NeZero m] : Device where
  Site := Fin m
  finite := inferInstance
  inhabited := inferInstance
  code := complete _
  event := Finset.Nonempty

theorem yCopies_prob (m : ℕ) [NeZero m] (p : ℝ) :
    (yCopies m).prob p = 1-(1-p)^m := by
  change mass p (fun B : Finset (Fin m) => B.Nonempty) = _
  rw [mass_nonempty]
  simp

theorem yCopies_provides (m : ℕ) [NeZero m] : Provides (yCopies m) Y false :=
  fun _ h => complete_Y h

/-- The graph is unchanged, and the event now tests the lost shares. -/
noncomputable def erased (D : Device) : Device :=
  {D with event := fun B => D.event Bᶜ}

theorem erased_prob (D : Device) (p : ℝ) : (erased D).prob p = D.prob (1-p) :=
  mass_erased p D.event

noncomputable def combine {J : Type} [Fintype J] [Nonempty J] (outer : Block J)
    (kids : J → Device) (rule : Event J) : Device where
  Site := Σ j, (kids j).Site
  finite := inferInstance
  inhabited := ⟨⟨Classical.choice ‹Nonempty J›, Classical.choice (kids _).inhabited⟩⟩
  code := ⟨BlockEncoding.graph outer.graph (fun j => (kids j).code.graph),
    BlockEncoding.connected _ _ outer.connected (fun j => (kids j).code.connected),
    BlockEncoding.intersecting _ _ outer.intersecting (fun j => (kids j).code.intersecting)⟩
  event := fun B => rule (markers (fun j => (kids j).event) B)

theorem marked_iff {J : Type} [Fintype J] (kids : J → Device)
    (B : Finset (Σ j, (kids j).Site)) (i : J) :
    i ∈ markers (fun j => (kids j).event) B ↔ (kids i).event (blockPart B i) := by
  simp [markers]

theorem blockPart_compl {J : Type} [Fintype J] (kids : J → Device)
    (B : Finset (Σ j, (kids j).Site)) (i : J) :
    blockPart Bᶜ i = (blockPart B i)ᶜ := by ext; simp [blockPart]

/-- Lift a specified outer word using representations supported on each physical slice. -/
theorem offer_lift {J : Type} [Fintype J] [Nonempty J] (outer : Block J)
    (kids : J → Device) (rule : Event J) (B : Finset (Σ j, (kids j).Site))
    (u : Finset (Option J)) (c : Bool) (hc : c = true → Fusion.Clean outer.graph u)
    (supply : ∀ j, Offers (kids j).code.graph (blockPart B j)
      (Fusion.label outer.graph u (some j)).swap c) :
    Offers (combine outer kids rule).code.graph B (Fusion.label outer.graph u none) c := by
  classical
  change Offers (BlockEncoding.graph outer.graph (fun i => (kids i).code.graph)) B _ c
  choose v port inside clean using supply
  obtain ⟨s,hs,hs'⟩ := BlockEncoding.lift_words outer.graph (fun i => (kids i).code.graph)
    u v (fun i => by rw [port i]; rfl)
  refine ⟨s,hs,?_,?_⟩
  · rintro ⟨i,j⟩ hj
    exact (hs' i j).trans (inside i j (by simpa [blockPart] using hj))
  · intro hc' x
    rcases x with _|⟨i,j⟩
    · exact hs ▸ hc hc' none
    · rw [hs' i j]
      exact clean i hc' _

end WheelSecretSharing.Blocks
