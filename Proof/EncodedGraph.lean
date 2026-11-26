module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Finset.Option

/-!
# Fusion of graph-state encoders

Both graphs have a port at `none`. Delete both ports and join their former
neighbours by a complete bipartite graph. The stabilizer labels at the two
ports are swapped on contraction. All remaining physical labels agree with
the corresponding graph words.
-/

@[expose] public section
namespace WheelSecretSharing.Fusion

variable {A B : Type*}

open scoped Classical

def joinedAdj (G : SimpleGraph (Option A)) (H : SimpleGraph (Option B)) :
    A ⊕ B → A ⊕ B → Prop
  | .inl a, .inl a' => G.Adj (some a) (some a')
  | .inl a, .inr b => G.Adj none (some a) ∧ H.Adj none (some b)
  | .inr b, .inl a => G.Adj none (some a) ∧ H.Adj none (some b)
  | .inr b, .inr b' => H.Adj (some b) (some b')

/-- Delete the two ports, joining all pairs of former neighbours across the two sides. -/
def joinPorts (G : SimpleGraph (Option A)) (H : SimpleGraph (Option B)) : SimpleGraph (A ⊕ B) where
  Adj := joinedAdj G H
  symm := by
    constructor
    rintro (a|b) (a'|b') h
    · exact G.adj_symm h
    · exact h
    · exact h
    · exact H.adj_symm h
  loopless := by
    constructor
    rintro (a|b)
    · exact G.loopless.irrefl _
    · exact H.loopless.irrefl _

/-- The splice is connected when the factors are connected and both ports have neighbours. -/
theorem connected (G : SimpleGraph (Option A)) (H : SimpleGraph (Option B))
    (hG : G.Connected) (hH : H.Connected) {a : A} {b : B}
    (ha : G.Adj none (some a)) (hb : H.Adj none (some b)) : (joinPorts G H).Connected := by
  let f : G →g joinPorts G H := {
    toFun := Option.elim' (.inr b) Sum.inl
    map_rel' := by
      rintro (⟨⟩|x) (⟨⟩|y) h
      · exact (G.loopless.irrefl _ h).elim
      · exact ⟨h, hb⟩
      · exact ⟨G.adj_symm h, hb⟩
      · exact h }
  let g : H →g joinPorts G H := {
    toFun := Option.elim' (.inl a) Sum.inr
    map_rel' := by
      rintro (⟨⟩|x) (⟨⟩|y) h
      · exact (H.loopless.irrefl _ h).elim
      · exact ⟨ha, h⟩
      · exact ⟨ha, H.adj_symm h⟩
      · exact h }
  have h : ∀ z, (joinPorts G H).Reachable (.inl a) z := by
    rintro (x|y)
    · exact (hG (some a) (some x)).map f
    · exact (hH none (some y)).map g
  let : Nonempty (A ⊕ B) := ⟨.inl a⟩
  exact ⟨fun u v => (h u).symm.trans (h v)⟩

/-- Number of selected neighbours is taken modulo two, as in the Challenge. -/
noncomputable def label {V : Type*} (G : SimpleGraph V) (x : Finset V) (v : V) : Bool × Bool := by
  classical
  exact (decide (v ∈ x), decide ((x.filter (fun u => G.Adj u v)).card % 2 = 1))

/-- Lift a selector on the remaining sites, specifying independently whether the port was selected. -/
def withPort (x : Finset A) (a : Bool) : Finset (Option A) :=
  if a then x.insertNone else x.map Function.Embedding.some

noncomputable def portBit (G : SimpleGraph (Option A)) (x : Finset A) : Bool := by
  classical
  exact decide ((x.filter (fun i => G.Adj none (some i))).card % 2 = 1)

theorem label_port (G : SimpleGraph (Option A)) (x : Finset A) (a : Bool) :
    label G (withPort x a) none = (a, portBit G x) := by
  classical
  have aux : ∀ a : Bool, ((withPort x a).filter (fun u => G.Adj u none)) =
      (x.filter (fun u => G.Adj none (some u))).map Function.Embedding.some := by
    intro a
    ext u
    cases u with
    | none => simp
    | some v => cases a <;> simp [withPort, G.adj_comm]
  unfold label
  rw [aux a, Finset.card_map]
  cases a <;> simp [withPort, portBit]

private theorem oddBool_add (n m : ℕ) :
    decide ((n + m) % 2 = 1) = (decide (n % 2 = 1) ^^ decide (m % 2 = 1)) := by
  by_cases hn : n % 2 = 1 <;> by_cases hm : m % 2 = 1 <;> simp [hn, hm] <;> omega

noncomputable def internalBit (G : SimpleGraph (Option A)) (x : Finset A) (a : A) : Bool := by
  classical
  exact decide ((x.filter (fun u => G.Adj (some u) (some a))).card % 2 = 1)

/-- The label on a retained site has one contribution from the deleted port. -/
theorem label_some (G : SimpleGraph (Option A)) (x : Finset A) (b : Bool) (a : A) :
    label G (withPort x b) (some a) =
      (decide (a ∈ x), internalBit G x a ^^ (b && decide (G.Adj none (some a)))) := by
  classical
  let s := x.filter (fun u => G.Adj (some u) (some a))
  have hp : ((withPort x b).filter (fun u => G.Adj u (some a))) =
      withPort s (b && decide (G.Adj none (some a))) := by
    ext u
    cases u <;> cases b <;> by_cases h : G.Adj none (some a) <;> simp [withPort, h, s]
  unfold label
  rw [hp]
  change (_, decide ((withPort s _).card % 2 = 1)) = (_, decide (s.card % 2 = 1) ^^ _)
  cases b <;> by_cases h : G.Adj none (some a) <;> simp [h, withPort, oddBool_add]

private theorem count_join_left (G : SimpleGraph (Option A)) (H : SimpleGraph (Option B))
    (x : Finset A) (y : Finset B) (a : A) :
    let K := joinPorts G H
    (letI := Classical.propDecidable; ((x.disjSum y).filter (fun u => K.Adj u (.inl a))).card) =
      (letI := Classical.propDecidable; (x.filter (fun u => G.Adj (some u) (some a))).card +
        (if G.Adj none (some a) then (y.filter (fun v => H.Adj none (some v))).card else 0)) := by
  classical
  dsimp only
  have he : ((x.disjSum y).filter (fun u => (joinPorts G H).Adj u (.inl a))) =
      (x.filter (fun u => G.Adj (some u) (some a))).disjSum
        (if G.Adj none (some a) then y.filter (fun v => H.Adj none (some v)) else ∅) := by
    ext i
    cases i <;> by_cases h : G.Adj none (some a) <;> simp only [Finset.mem_filter, h, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] <;> simp [joinPorts, joinedAdj, h]
  rw [he, Finset.card_disjSum]
  split <;> simp_all

private theorem count_join_right (G : SimpleGraph (Option A)) (H : SimpleGraph (Option B))
    (x : Finset A) (y : Finset B) (b : B) :
    let K := joinPorts G H
    (letI := Classical.propDecidable; ((x.disjSum y).filter (fun u => K.Adj u (.inr b))).card) =
      (letI := Classical.propDecidable; (y.filter (fun v => H.Adj (some v) (some b))).card +
        (if H.Adj none (some b) then (x.filter (fun u => G.Adj none (some u))).card else 0)) := by
  classical
  dsimp only
  have he : ((x.disjSum y).filter (fun u => (joinPorts G H).Adj u (.inr b))) =
      (if H.Adj none (some b) then x.filter (fun u => G.Adj none (some u)) else ∅).disjSum
        (y.filter (fun v => H.Adj (some v) (some b))) := by
    ext i
    cases i <;> by_cases h : H.Adj none (some b) <;> simp only [Finset.mem_filter, h, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] <;> simp [joinPorts, joinedAdj, h]
  rw [he, Finset.card_disjSum]
  split <;> simp_all [Nat.add_comm]

/-- Projection of fused graph words to the outer graph. -/
theorem label_inl (G : SimpleGraph (Option A)) (H : SimpleGraph (Option B))
    (x : Finset A) (y : Finset B) (a : A) :
    label (joinPorts G H) (x.disjSum y) (.inl a) =
      label G (withPort x (portBit H y)) (some a) := by
  classical
  rw [label_some]
  unfold label
  rw [count_join_left, oddBool_add]
  by_cases h : G.Adj none (some a) <;> simp [h, internalBit, portBit]

/-- Projection of fused graph words to the inner graph. -/
theorem label_inr (G : SimpleGraph (Option A)) (H : SimpleGraph (Option B))
    (x : Finset A) (y : Finset B) (b : B) :
    label (joinPorts G H) (x.disjSum y) (.inr b) =
      label H (withPort y (portBit G x)) (some b) := by
  classical
  rw [label_some]
  unfold label
  rw [count_join_right, oddBool_add]
  by_cases h : H.Adj none (some b) <;> simp [h, internalBit, portBit]

/-- A word has no Y on any site. -/
def Clean {V : Type*} (G : SimpleGraph V) (x : Finset V) : Prop :=
  ∀ v, label G x v ≠ (true, true)

/-- All pairs of clean words through the designated vertex meet at another site. -/
def Intersecting {V : Type*} (G : SimpleGraph V) (d : V) : Prop :=
  ∀ x y, Clean G x → Clean G y →
    label G x d ≠ (false, false) → label G y d ≠ (false, false) →
    ∃ i, i ≠ d ∧ label G x i ≠ (false, false) ∧ label G y i ≠ (false, false)

private theorem withPort_erase (u : Finset (Option A)) :
    withPort u.eraseNone (decide (none ∈ u)) = u := by
  classical
  ext a
  cases a <;> by_cases h : none ∈ u <;> simp [withPort, h]

/-- Every pair of compatible words gives one fused word with precisely the old
physical labels at every remaining vertex. -/
theorem lift_words (G : SimpleGraph (Option A)) (H : SimpleGraph (Option B))
    (u : Finset (Option A)) (v : Finset (Option B))
    (h : label G u none = (label H v none).swap) :
    let w := u.eraseNone.disjSum v.eraseNone
    (∀ a, label (joinPorts G H) w (.inl a) = label G u (some a)) ∧
    (∀ b, label (joinPorts G H) w (.inr b) = label H v (some b)) := by
  classical
  dsimp only
  have h' := h
  rw [← withPort_erase u, ← withPort_erase v, label_port, label_port] at h'
  have ha := congrArg Prod.fst h'
  have hb := congrArg Prod.snd h'
  change decide (none ∈ u) = portBit H v.eraseNone at ha
  change portBit G u.eraseNone = decide (none ∈ v) at hb
  exact ⟨fun a => by rw [label_inl, ← ha, withPort_erase],
    fun b => by rw [label_inr, hb, withPort_erase]⟩

private theorem selected_degree {V : Type*} (G : SimpleGraph V) (x : Finset V) (v : x) :
    (G.induce (x : Set V)).degree v = (x.filter (fun u => G.Adj u v.val)).card := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  change (x.attach.filter (fun t : x => G.Adj v.val t.val)).card = _
  rw [Finset.filter_attach (fun u => G.Adj v.val u) x]
  simp [G.adj_comm]

/-- Every graph word has an even number of Y labels. In particular, if its
possible Y's are confined to one port, it is clean there too. -/
theorem clean_of_clean_off {V : Type*} (G : SimpleGraph V) (x : Finset V) (p : V)
    (h : ∀ v, v ≠ p → label G x v ≠ (true,true)) : Clean G x := by
  classical
  intro v hv
  have vp : v = p := by by_contra hn; exact h v hn hv
  have hx : v ∈ x := by simpa [label] using congrArg Prod.fst hv
  let u : x := ⟨v, hx⟩
  let J := G.induce (x : Set V)
  have odd_u : Odd (J.degree u) := by
    rw [Nat.odd_iff, selected_degree]
    simpa [label, u] using congrArg Prod.snd hv
  have odd_others : Odd (Finset.univ.filter (fun t : x => t ≠ u ∧ Odd (J.degree t))).card :=
    J.odd_card_odd_degree_vertices_ne u odd_u
  have pos : 0 < (Finset.univ.filter (fun t : x => t ≠ u ∧ Odd (J.degree t))).card := by
    obtain ⟨c, hc⟩ := odd_others
    omega
  obtain ⟨t, ht⟩ := Finset.card_pos.mp pos
  obtain ⟨hne, htdeg⟩ := Finset.mem_filter.mp ht |>.2
  have hp : t.val ≠ p := by
    intro eq
    exact hne (Subtype.ext (eq.trans vp.symm))
  apply h t.val hp
  rw [Nat.odd_iff, selected_degree] at htdeg
  simp [label, t.property, htdeg]

/-- Project both physical parts of a clean fused word. Neither removed port
can carry Y, by the graph handshaking lemma. -/
theorem project_clean (G : SimpleGraph (Option A)) (H : SimpleGraph (Option B))
    (x : Finset A) (y : Finset B) (h : Clean (joinPorts G H) (x.disjSum y)) :
    Clean G (withPort x (portBit H y)) ∧ Clean H (withPort y (portBit G x)) := by
  constructor
  · apply clean_of_clean_off G _ none
    rintro (_|a) ha
    · exact (ha rfl).elim
    · rw [← label_inl]; exact h _
  · apply clean_of_clean_off H _ none
    rintro (_|b) hb
    · exact (hb rfl).elim
    · rw [← label_inr]; exact h _

private theorem swap_ne_identity {a b : Bool} (h : (a,b) ≠ (false,false)) :
    (b,a) ≠ (false,false) := by
  intro e
  exact h (congrArg Prod.swap e)

/-- Encoding a player by an intersecting block preserves the outer dealer's
intersection condition on every physical coalition. -/
theorem joinPorts_intersecting (G : SimpleGraph (Option A)) (H : SimpleGraph (Option B))
    (d : A) (outer : Intersecting G (some d)) (inner : Intersecting H none) :
    Intersecting (joinPorts G H) (.inl d) := by
  intro u v
  obtain ⟨x₁, y₁, rfl⟩ : ∃ x y, Finset.disjSum x y = u :=
    ⟨_, _, Finset.toLeft_disjSum_toRight⟩
  obtain ⟨x₂, y₂, rfl⟩ : ∃ x y, Finset.disjSum x y = v :=
    ⟨_, _, Finset.toLeft_disjSum_toRight⟩
  intro hc₁ hc₂ hd₁ hd₂
  obtain ⟨ho₁, hi₁⟩ := project_clean _ _ _ _ hc₁
  obtain ⟨ho₂, hi₂⟩ := project_clean _ _ _ _ hc₂
  rw [label_inl] at hd₁ hd₂
  obtain ⟨i, hid, hp₁, hp₂⟩ := outer _ _ ho₁ ho₂ hd₁ hd₂
  cases i with
  | some a =>
    exact ⟨.inl a, by simpa using hid,
      by rwa [label_inl], by rwa [label_inl]⟩
  | none =>
    rw [label_port] at hp₁ hp₂
    obtain ⟨j, hj, h₁, h₂⟩ := inner _ _ hi₁ hi₂
      (by rw [label_port]; exact swap_ne_identity hp₁)
      (by rw [label_port]; exact swap_ne_identity hp₂)
    cases j with
    | none => exact (hj rfl).elim
    | some b =>
      exact ⟨.inr b, by simp, by rwa [label_inr], by rwa [label_inr]⟩

end WheelSecretSharing.Fusion
