module
public import Proof.GateComposition
public import Proof.WheelSeed
public import Proof.SharpBounds

/-! A graph with named physical shares gives an instance of the labeled Challenge. -/
@[expose] public section
namespace WheelSecretSharing.Blocks
open BernoulliWitness SharpFalseApproval
open scoped Classical

theorem relabel_word {V W : Type} (e : V ≃ W) (G : SimpleGraph V) (x : Finset V) (v : V) :
    Fusion.label (G.comap e.symm) (x.map e.toEmbedding) (e v) = Fusion.label G x v := by
  classical
  simp [Fusion.label, SimpleGraph.comap, Finset.filter_map]

noncomputable def relabelBlock {A B : Type} (e : A ≃ B) (C : Block A) : Block B :=
  WheelSeed.relabelBlock C e.optionCongr.symm rfl

private theorem model_label {n} (G : SimpleGraph (Vertex n)) (x : Finset (Vertex n)) (v : Vertex n) :
    label G x v = Fusion.label G x v := by
  unfold label Fusion.label
  congr 1
  by_cases h : v ∈ x <;> simp [h]

theorem offers_relabel {A B : Type} (e : A ≃ B) (C : Block A) (T : Finset A) (L : Pauli)
    (c : Bool) (h : Offers C.graph T L c) :
    Offers (relabelBlock e C).graph (T.map e.toEmbedding) L c := by
  classical
  obtain ⟨s,hd,hs,hc⟩ := h
  let f := e.optionCongr
  refine ⟨s.map f.toEmbedding, (relabel_word f C.graph s none).trans hd, ?_, ?_⟩
  · intro i hi
    obtain ⟨j,rfl⟩ := e.surjective i
    exact (relabel_word f C.graph s (some j)).trans (hs j (by simpa using hi))
  · intro htrue i
    obtain ⟨j,rfl⟩ := f.surjective i
    exact fun hbad => hc htrue j ((relabel_word f C.graph s j).symm.trans hbad)

theorem eligible_of_block {n : ℕ} (C : Block (Fin n)) : eligible C.graph := by
  classical
  refine ⟨C.connected, ⟨_,approved_univ _ _⟩, ?_⟩
  intro B D hB hD
  obtain ⟨x,hx,dx,cx⟩ := hB
  obtain ⟨y,hy,dy,cy⟩ := hD
  simp only [model_label] at dx dy cx cy
  obtain ⟨_ | j,ne,hx',hy'⟩ := C.intersecting x y cx cy dx dy
  · exact (ne rfl).elim
  refine ⟨j,?_,?_⟩
  · by_contra hn; exact hx' (by simpa only [←model_label] using hx j hn)
  · by_contra hn; exact hy' (by simpa only [←model_label] using hy j hn)

private theorem mass_subset {A : Type} [Fintype A] {E H : Event A} (p : ℝ)
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (h : ∀ B, E B → H B) : mass p E ≤ mass p H := by
  classical
  unfold mass
  apply Finset.sum_le_sum
  intro B _
  by_cases he : E B
  · simp [he,h B he]
  · by_cases hh : H B <;> simp [he,hh,atom]
    exact mul_nonneg (pow_nonneg hp₀ _) (pow_nonneg (sub_nonneg.mpr hp₁) _)

theorem realize_false_event_size (D : Device) (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (positive : Provides D X true)
    (negative : ∀ B, D.event B → Offers D.code.graph Bᶜ X false) :
    ∃ G : SimpleGraph (Vertex (Fintype.card D.Site)), eligible G ∧ D.prob p ≤ falseApprovalMass G p := by
  classical
  let e := Fintype.equivFin D.Site
  let C := relabelBlock e D.code
  refine ⟨C.graph, eligible_of_block C, ?_⟩
  let H : Event (Fin (Fintype.card D.Site)) := fun B => approved C.graph B ∧ ¬ recovers C.graph B
  have implies (B : Finset D.Site) (h : D.event B) : H (B.map e.toEmbedding) := by
    obtain ⟨x,hx,sx,cx⟩ := offers_relabel e D.code B X true (positive B h)
    obtain ⟨y,hy,sy,-⟩ := offers_relabel e D.code Bᶜ X false (negative B h)
    have hds : label C.graph x none = X := (model_label _ _ _).trans hx
    have hde : label C.graph y none = X := (model_label _ _ _).trans hy
    refine ⟨⟨x,fun i hi => (model_label _ _ _).trans (sx i hi),by rw [hds]; decide,
      fun i => by rw [model_label]; exact cx rfl _⟩, ?_⟩
    apply ArmedWheel.nonrecovery_of_disjoint_signal C.graph (B:=B.map e.toEmbedding)
      (D:=Bᶜ.map e.toEmbedding) (y:=y) (fun i hi => (model_label _ _ _).trans (sy i hi))
      (by rw [hde]; decide)
    exact (Finset.disjoint_map ..).mpr disjoint_compl_right
  calc
    _ ≤ mass p (fun B => H (B.map e.toEmbedding)) := mass_subset p hp₀ hp₁ implies
    _ = mass p H := mass_relabel e p H
    _ = _ := by
      simp [mass, atom, H, falseApprovalMass, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro B _
      split_ifs <;> rfl

theorem realize_false_event (D : Device) (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (positive : Provides D X true)
    (negative : ∀ B, D.event B → Offers D.code.graph Bᶜ X false) :
    ∃ (n : ℕ) (G : SimpleGraph (Vertex n)), 0 < n ∧ eligible G ∧ D.prob p ≤ falseApprovalMass G p := by
  obtain ⟨G, he, hp⟩ := realize_false_event_size D p hp₀ hp₁ positive negative
  exact ⟨_, G, Fintype.card_pos, he, hp⟩

end WheelSecretSharing.Blocks
