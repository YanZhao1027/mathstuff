import Std

/-!
Core lemmas for the random-wall grid walk in paper.tex.
-/
namespace GridWalls

/-- Select the first edge unless it is the unique forbidden edge. -/
def chooseWall {Edge : Type} [DecidableEq Edge] (forbidden : Option Edge)
    (first second : Edge) : Edge :=
  if some first = forbidden then second else first

theorem chooseWall_no_forbidden {Edge : Type} [DecidableEq Edge]
    (first second : Edge) :
    chooseWall none first second = first := by
  simp [chooseWall]

/-- Every pair producing a legal edge is either an ordinary first draw or the
single additional pair that draws the forbidden edge first. -/
theorem chooseWall_fiber {Edge : Type} [DecidableEq Edge]
    {forbidden target first second : Edge}
    (legal : target ≠ forbidden) (distinct : first ≠ second) :
    chooseWall (some forbidden) first second = target ↔
      (first = target ∧ second ≠ target) ∨
      (first = forbidden ∧ second = target) := by
  by_cases firstForbidden : first = forbidden
  · subst first
    simp [chooseWall, Ne.symm legal]
  · have forbiddenPair :
        (first = target ∧ second ≠ target) ↔ first = target := by
      constructor
      · exact And.left
      · intro same
        exact ⟨same, fun both => distinct (same.trans both.symm)⟩
    simp [chooseWall, firstForbidden, forbiddenPair]

/-- Enumerate all ordered pairs that select the target in the unique-forbidden
case. The open-edge list contains each edge at most once. -/
def wallFiberPairs {Edge : Type} [DecidableEq Edge] (edges : List Edge)
    (forbidden target : Edge) : List (Edge × Edge) :=
  ((edges.erase target).map fun second => (target, second)) ++ [(forbidden, target)]

theorem mem_wallFiberPairs {Edge : Type} [DecidableEq Edge]
    {edges : List Edge} {forbidden target first second : Edge}
    (unique : edges.Nodup) (forbiddenOpen : forbidden ∈ edges)
    (targetOpen : target ∈ edges) (legal : target ≠ forbidden) :
    (first, second) ∈ wallFiberPairs edges forbidden target ↔
      first ∈ edges ∧ second ∈ edges ∧ first ≠ second ∧
        chooseWall (some forbidden) first second = target := by
  constructor
  · intro member
    simp only [wallFiberPairs, List.mem_append, List.mem_map, List.mem_singleton] at member
    rcases member with ⟨edge, edgeMem, eq⟩ | eq
    · cases eq
      obtain ⟨different, original⟩ := unique.mem_erase_iff.mp edgeMem
      exact ⟨targetOpen, original, Ne.symm different,
        (chooseWall_fiber legal (Ne.symm different)).mpr (Or.inl ⟨rfl, different⟩)⟩
    · cases eq
      exact ⟨forbiddenOpen, targetOpen, Ne.symm legal,
        (chooseWall_fiber legal (Ne.symm legal)).mpr (Or.inr ⟨rfl, rfl⟩)⟩
  · rintro ⟨firstOpen, secondOpen, distinct, selects⟩
    rcases (chooseWall_fiber legal distinct).mp selects with ⟨rfl, different⟩ | ⟨rfl, rfl⟩
    · simp only [wallFiberPairs, List.mem_append, List.mem_map]
      exact Or.inl ⟨second, unique.mem_erase_iff.mpr
        ⟨different, secondOpen⟩, rfl⟩
    · simp [wallFiberPairs]

theorem nodup_wallFiberPairs {Edge : Type} [DecidableEq Edge]
    {edges : List Edge} {forbidden target : Edge} (unique : edges.Nodup)
    (legal : target ≠ forbidden) : (wallFiberPairs edges forbidden target).Nodup := by
  change List.Pairwise (· ≠ ·) _
  rw [wallFiberPairs, List.pairwise_append]
  refine ⟨?_, by simp, ?_⟩
  · rw [List.pairwise_map]
    exact (unique.erase target).imp (fun different eq => different (congrArg Prod.snd eq))
  · intro a ha b hb eq
    obtain ⟨edge, _, rfl⟩ := List.mem_map.mp ha
    have same : b = (forbidden, target) := List.mem_singleton.mp hb
    exact legal (congrArg Prod.fst (eq.trans same))

theorem length_wallFiberPairs {Edge : Type} [DecidableEq Edge]
    {edges : List Edge} {forbidden target : Edge} (targetOpen : target ∈ edges) :
    (wallFiberPairs edges forbidden target).length = edges.length := by
  simp only [wallFiberPairs, List.length_append, List.length_map, List.length_erase_of_mem targetOpen,
    List.length_cons, List.length_nil]
  have positive : 0 < edges.length := List.length_pos_of_mem targetOpen
  omega

/-- Even in the last padded round, two distinct open edges remain. -/
theorem two_edges_remain {n used : Nat} (board : 2 ≤ n)
    (round : used < n * n - 1) :
    2 ≤ 2 * n * (n - 1) - used := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have shift : k + 2 - 1 = k + 1 := by omega
  rw [shift, Nat.mul_assoc 2 (k + 2) (k + 1)]
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one] at *
  omega

/-- Adding walls or painted vertices cannot create an exit at a stuck square. -/
theorem no_exit_persists {Vertex : Type}
    {openBefore openAfter : Vertex → Vertex → Prop}
    {unpaintedBefore unpaintedAfter : Vertex → Prop} {current : Vertex}
    (walls : ∀ u v, openAfter u v → openBefore u v)
    (painted : ∀ v, unpaintedAfter v → unpaintedBefore v)
    (stuck : ¬ ∃ v, openBefore current v ∧ unpaintedBefore v) :
    ¬ ∃ v, openAfter current v ∧ unpaintedAfter v := by
  rintro ⟨v, edge, fresh⟩
  exact stuck ⟨v, walls current v edge, painted v fresh⟩

/-- The state sequence includes the initial state and one state after each
choice. The transition can include the stay-put rule after stopping. -/
def trace {State Choice : Type} (step : State → Choice → State)
    (initial : State) : List Choice → List State
  | [] => [initial]
  | choice :: choices => initial :: trace step (step initial choice) choices

/-- Check the initial state, each consecutive transition, and the length. -/
def ValidTrace {State Choice : Type} (step : State → Choice → State)
    (initial : State) : List Choice → List State → Prop
  | [], states => states = [initial]
  | choice :: choices, state :: states =>
    state = initial ∧ ValidTrace step (step initial choice) choices states
  | _ :: _, [] => False

/-- Each complete choice record admits exactly one valid state sequence. -/
theorem validTrace_iff {State Choice : Type} (step : State → Choice → State)
    (initial : State) (choices : List Choice) (states : List State) :
    ValidTrace step initial choices states ↔ states = trace step initial choices := by
  induction choices generalizing initial states with
  | nil => rfl
  | cons choice choices ih =>
    cases states with
    | nil => simp [ValidTrace, trace]
    | cons state states => simp [ValidTrace, trace, ih]

/-- Record flags stored in base q, lowest digit first. -/
def packFlags (q : Nat) : List Bool → Nat
  | [] => 0
  | flag :: flags => flag.toNat + q * packFlags q flags

/-- Number of accepted records. -/
def countFlags : List Bool → Nat
  | [] => 0
  | flag :: flags => flag.toNat + countFlags flags

/-- The weighted encoding and flag count differ by a multiple of q minus one. -/
theorem packFlags_difference (d : Nat) (flags : List Bool) :
    ∃ k, packFlags (d + 1) flags = countFlags flags + d * k := by
  induction flags with
  | nil => exact ⟨0, by simp [packFlags, countFlags]⟩
  | cons flag flags ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨packFlags (d + 1) flags + k, ?_⟩
    simp only [packFlags, countFlags, Nat.add_mul, Nat.mul_add, Nat.one_mul]
    omega

/-- Reduction modulo q minus one recovers the exact count below the modulus. -/
theorem unpack_exact (d : Nat) (flags : List Bool) (bound : countFlags flags < d) :
    packFlags (d + 1) flags % d = countFlags flags := by
  obtain ⟨k, hk⟩ := packFlags_difference d flags
  rw [hk, Nat.add_mod, Nat.mul_mod_right, Nat.add_zero]
  rw [Nat.mod_mod, Nat.mod_eq_of_lt bound]

/-- The exact-count identity for both arrays of flags used in the paper. -/
theorem terminal_ratio_inputs (d : Nat) (accepted target : List Bool)
    (acceptedBound : countFlags accepted < d) (targetBound : countFlags target < d) :
    (packFlags (d + 1) target % d, packFlags (d + 1) accepted % d) =
      (countFlags target, countFlags accepted) := by
  rw [unpack_exact d target targetBound, unpack_exact d accepted acceptedBound]

end GridWalls

#print axioms GridWalls.mem_wallFiberPairs
#print axioms GridWalls.length_wallFiberPairs
#print axioms GridWalls.two_edges_remain
#print axioms GridWalls.no_exit_persists
#print axioms GridWalls.validTrace_iff
#print axioms GridWalls.terminal_ratio_inputs
