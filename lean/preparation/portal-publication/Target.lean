import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.OfFn
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Bounds.Basic

/-!
The decision-tree definitions follow Hussain, arXiv:2611.27454v1, §2,
and are adapted from TrureTuring (Apache-2.0), revision
837f9c718ae0607cf45876459311ba4677717d22.
-/

universe u v w

/-- The subtree below the unique unlabeled edge of the root. Each internal
node has a coordinate and a nonempty set of distinct letter branches. -/
inductive HussainQuestionThree.Tree (Alphabet : Type u) (Query : Type v) (State : Type w)
  | terminal (label : State)
  | query (coordinate : Query) (letters : Set Alphabet) (present : letters.Nonempty)
      (next : letters → Tree Alphabet Query State)

open HussainQuestionThree

/-- The ordered query-answer pairs and the leaf label along a complete path. -/
inductive HussainQuestionThree.CompletePath {Alphabet : Type u} {Query : Type v} {State : Type w} :
    Tree Alphabet Query State → List (Query × Alphabet) → State → Prop
  | terminal (label : State) : CompletePath (.terminal label) [] label
  | step {coordinate : Query} {letters : Set Alphabet} {present : letters.Nonempty}
      {next : letters → Tree Alphabet Query State} {tail : List (Query × Alphabet)}
      {label : State} (answer : letters) (path : CompletePath (next answer) tail label) :
      CompletePath (.query coordinate letters present next) ((coordinate, answer.val) :: tail) label

/-- Compatibility requires every edge answer to agree with the input word. -/
def HussainQuestionThree.Compatible {Alphabet : Type u} {Query : Type v} {State : Type w}
    (readout : Query → State → Alphabet) (state : State) (path : List (Query × Alphabet)) : Prop :=
  ∀ edge ∈ path, readout edge.1 state = edge.2

/-- The depth bound applies to every complete path. -/
def HussainQuestionThree.DepthLE {Alphabet : Type u} {Query : Type v} {State : Type w}
    (tree : Tree Alphabet Query State) (depth : ℕ) : Prop :=
  ∀ ⦃path label⦄, CompletePath tree path label → path.length ≤ depth

/-- Every input has a compatible complete path, and each such path identifies that input. -/
def HussainQuestionThree.Recognizes {Alphabet : Type u} {Query : Type v} {State : Type w}
    (readout : Query → State → Alphabet) (tree : Tree Alphabet Query State) : Prop :=
  (∀ state, ∃ path label, CompletePath tree path label ∧ Compatible readout state path) ∧
  ∀ state path label, CompletePath tree path label → Compatible readout state path → label = state

/-- All budgets are feasible when the promise is empty, giving minimum zero. -/
def HussainQuestionThree.FeasibleDepth {Alphabet : Type u} {Query : Type v} {State : Type w}
    (readout : Query → State → Alphabet) (depth : ℕ) : Prop :=
  IsEmpty State ∨ ∃ tree, DepthLE tree depth ∧ Recognizes readout tree

/-- The inputs of length `n`, indexed by their query coordinates. -/
def HussainQuestionThree.Promise {Alphabet : Type u} (language : Set (List Alphabet)) (n : ℕ) :=
  {word : Fin n → Alphabet // List.ofFn word ∈ language}

def HussainQuestionThree.coordinateReadout {Alphabet : Type u}
    {language : Set (List Alphabet)} {n : ℕ} (i : Fin n) (word : Promise language n) : Alphabet :=
  word.val i

def HussainQuestionThree.SubwordClosed {Alphabet : Type u} (language : Set (List Alphabet)) : Prop :=
  ∀ ⦃small large⦄, List.Sublist small large → large ∈ language → small ∈ language

def HussainQuestionThree.HomExponents {Alphabet : Type u} (language : Set (List Alphabet)) : Set ℕ :=
  {e | ∃ a b, a ≠ b ∧ (List.replicate e a ++ [b] ++ List.replicate e a) ∈ language}

def HussainQuestionThree.HetExponents {Alphabet : Type u} (language : Set (List Alphabet)) : Set ℕ :=
  {e | ∃ a b, a ≠ b ∧ (List.replicate e a ++ List.replicate e b) ∈ language}

/-- Hussain, §6 Question 3. A single depth is the attained minimum at each length on a tail. -/
def wishpool_target_prop : Prop :=
  ∀ (Alphabet : Type u) [Fintype Alphabet] (language : Set (List Alphabet)),
    2 ≤ Fintype.card Alphabet → SubwordClosed language →
    (HomExponents language).Finite → (HetExponents language).Finite →
    ∃ N d : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
      IsLeast {depth | FeasibleDepth (@coordinateReadout Alphabet language n) depth} d
