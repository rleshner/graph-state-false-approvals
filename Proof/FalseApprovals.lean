module

public import Std

@[expose] public section

/-!
Intersection of admissible dealer words in a wheel with any number of arms.
At each of the additional pairs (t,v), t is adjacent to sites 5,6 and v.
Vertex v is adjacent to sites 1,2,3,6, to t, and to all other v's.
The dealer is site 0. A nibble records the (t,v) selectors for each of two
candidate words. Their list may have any length, including zero.
-/
namespace WheelSecretSharing.FalseApprovals

abbrev Nibble := Fin 16
/-- Seven wheel X selectors (high bits) and the total t and v parities (low bits). -/
abbrev State := Fin 512

def bit (n i : Nat) := n.testBit i

def parity (n : Nat) : Bool := (List.range 7).foldl (fun a i => xor a (bit n i)) false

def add (u v : Nibble) : Nibble := Fin.ofNat 16 (u.val ^^^ v.val)

def dot (u v : Nibble) : Bool := parity (u.val &&& v.val)

def sum : List Nibble → Nibble
  | [] => 0
  | u :: us => add u (sum us)

private theorem linear : ∀ u v k : Nibble, dot k (add u v) = xor (dot k u) (dot k v) := by decide

private theorem orthogonal (k : Nibble) (arms : List Nibble)
    (h : ∀ a ∈ arms, dot k a = false) : dot k (sum arms) = false := by
  induction arms with
  | nil => simp [sum, dot, parity]; rfl
  | cons u us ih =>
    rw [sum, linear, h u (by simp), ih (fun a ha => h a (by simp [ha]))]
    rfl

/-- Adjacency on the six-cycle and the hub, with the rim dealer at vertex 0. -/
def row (i : Nat) : Nat :=
  if i = 6 then 63 else 64 ||| (1 <<< ((i+1)%6)) ||| (1 <<< ((i+5)%6))

def baseX (s : State) : Nat := s.val / 4

/-- The t and v boundary vectors attach to vertices {5,6} and {1,2,3,6}. -/
def baseZ (s : State) : Nat :=
  (List.range 7).foldl (fun z i => if bit (baseX s) i then z ^^^ row i else z)
    ((if bit s.val 0 then 96 else 0) ^^^ (if bit s.val 1 then 78 else 0))

def footprint (s : State) : Nat := baseX s ||| baseZ s

def valid (s : State) : Bool := baseX s &&& baseZ s == 0 && bit (footprint s) 0

/-- Compute admissibility and both site supports on an arm. The other v selectors
contribute their total parity with the current v selector removed. -/
def side (s : State) (u v : Bool) : Bool × (Bool × Bool) :=
  let zt := xor (parity (baseX s &&& 96)) v
  let zv := xor (xor (parity (baseX s &&& 78)) (bit s.val 1)) (xor u v)
  (!(u && zt || v && zv), (u || zt, v || zv))

def compatible (s t : State) (a : Nibble) : Bool :=
  let w := side s (bit a.val 0) (bit a.val 1)
  let y := side t (bit a.val 2) (bit a.val 3)
  w.1 && y.1 && !(w.2.1 && y.2.1 || w.2.2 && y.2.2)

def joint (s t : State) : Nibble := Fin.ofNat 16 (s.val % 4 + 4*(t.val % 4))

def candidateStates : List State := (List.finRange 512).filter valid

/-- A separating functional is odd on the proposed total but vanishes on every
arm pattern compatible with these two base configurations. -/
def separates (s t : State) (k : Nibble) : Bool :=
  dot k (joint s t) && (List.finRange 16).all (fun a => !compatible s t a || !dot k a)

def intersects (s t : State) : Bool := (footprint s &&& footprint t)/2 != 0

/- Every eligible boundary pair overlaps or admits a separating functional.
The closed calculation is checked by kernel reduction. -/
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem separation_certificate : candidateStates.all (fun s => candidateStates.all (fun t =>
    intersects s t || (List.finRange 16).any (separates s t))) = true := by decide

private theorem in_range {n : Nat} (v : Fin n) : v ∈ List.finRange n := by
  change v ∈ List.ofFn (fun x : Fin n => x)
  exact List.mem_ofFn.mpr ⟨v, rfl⟩

/-- In a pair of real graph words the first seven X selectors and the arm
parity pair determine every base label. The two selectors of a particular arm
then determine both its labels. Two admissible dealer words cannot have
disjoint player supports on the seven original sites and on every arm. -/
theorem no_disjoint_approvals (s t : State) (arms : List Nibble)
    (hs : valid s = true) (ht : valid t = true) (hpar : sum arms = joint s t)
    (hdis : ∀ a ∈ arms, compatible s t a = true) : intersects s t = true := by
  have hs' : s ∈ candidateStates := List.mem_filter.mpr ⟨in_range _, hs⟩
  have ht' : t ∈ candidateStates := List.mem_filter.mpr ⟨in_range _, ht⟩
  have h := (List.all_eq_true.mp ((List.all_eq_true.mp separation_certificate) s hs')) t ht'
  cases hbase : intersects s t with
  | true => rfl
  | false =>
    have hAny : (List.finRange 16).any (separates s t) = true := by
      simpa only [hbase, Bool.false_or] using h
    obtain ⟨k, _, hk⟩ := List.any_eq_true.mp hAny
    simp only [separates, Bool.and_eq_true, List.all_eq_true] at hk
    obtain ⟨hj, hkill⟩ := hk
    have hz := orthogonal k arms (fun a ha => by
      have := hkill a (in_range _)
      simpa [hdis a ha] using this)
    rw [hpar, hj] at hz
    exact Bool.noConfusion hz
end WheelSecretSharing.FalseApprovals
