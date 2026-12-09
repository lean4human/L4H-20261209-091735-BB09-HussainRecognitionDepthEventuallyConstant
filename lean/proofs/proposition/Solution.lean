-- trureturing-ref: 837f9c718ae0607cf45876459311ba4677717d22
import Target
import D5.S3.Observer.Budget.HussainRecognitionDepth

open D5.S3.Observer.Budget
open HussainQuestionThree

universe u v w

/-- Translate the admitted tree using the same coordinates, branches and terminal labels. -/
private noncomputable def toUpstream {Alphabet : Type u} {Query : Type v} {State : Type w}
    (tree : Tree Alphabet Query State) : HussainRecognitionDepth.SourceTree Alphabet Query State := by
  induction tree with
  | terminal label => exact .terminal label
  | query coordinate letters present _ children =>
      exact .query coordinate letters present children

private theorem toUpstream_surjective {Alphabet : Type u} {Query : Type v} {State : Type w} :
    Function.Surjective (@toUpstream Alphabet Query State) := by
  classical
  intro tree
  induction tree with
  | terminal label => exact ⟨.terminal label, rfl⟩
  | query coordinate letters present next ih =>
      choose children maps using ih
      refine ⟨.query coordinate letters present children, ?_⟩
      change HussainRecognitionDepth.SourceTree.query coordinate letters present
        (fun answer => toUpstream (children answer)) = .query coordinate letters present next
      exact congrArg (HussainRecognitionDepth.SourceTree.query coordinate letters present)
        (funext maps)

private theorem toUpstream_completePath {Alphabet : Type u} {Query : Type v} {State : Type w}
    (tree : Tree Alphabet Query State) :
    ∀ (path : List (Query × Alphabet)) (label : State),
      HussainRecognitionDepth.CompletePath (toUpstream tree) path label ↔
        CompletePath tree path label := by
  induction tree with
  | terminal output =>
      intro path label
      change HussainRecognitionDepth.CompletePath (.terminal output) path label ↔
        CompletePath (.terminal output) path label
      constructor
      · intro complete
        cases complete
        exact .terminal _
      · intro complete
        cases complete
        exact .terminal _
  | query coordinate letters present next ih =>
      intro path label
      change HussainRecognitionDepth.CompletePath
        (.query coordinate letters present (fun answer => toUpstream (next answer))) path label ↔
          CompletePath (.query coordinate letters present next) path label
      constructor
      · intro complete
        cases complete with
        | step answer tail => exact .step answer ((ih answer _ _).mp tail)
      · intro complete
        cases complete with
        | step answer tail => exact .step answer ((ih answer _ _).mpr tail)

private theorem feasibleDepth_iff {Alphabet : Type u} {Query : Type v} {State : Type w}
    (readout : Query → State → Alphabet) (depth : ℕ) :
    FeasibleDepth readout depth ↔ HussainRecognitionDepth.SourceExactAtDepth readout depth := by
  have same (tree : Tree Alphabet Query State) :
      (HussainRecognitionDepth.DepthLE (toUpstream tree) depth ∧
        HussainRecognitionDepth.Recognizes readout (toUpstream tree)) ↔
      (DepthLE tree depth ∧ Recognizes readout tree) := by
    simp only [HussainRecognitionDepth.DepthLE, HussainRecognitionDepth.Recognizes,
      HussainRecognitionDepth.Compatible, DepthLE, Recognizes, Compatible, toUpstream_completePath]
  unfold FeasibleDepth HussainRecognitionDepth.SourceExactAtDepth
  constructor
  · rintro (empty | ⟨tree, spec⟩)
    · exact Or.inl empty
    · exact Or.inr ⟨toUpstream tree, (same tree).mpr spec⟩
  · rintro (empty | ⟨tree, spec⟩)
    · exact Or.inl empty
    · obtain ⟨localTree, rfl⟩ := toUpstream_surjective tree
      exact Or.inr ⟨localTree, (same localTree).mp spec⟩

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro Alphabet _ language alphabetSize closed finiteHom finiteHet
  have resolves : HussainRecognitionDepth.claim := HussainRecognitionDepth.result
  unfold HussainRecognitionDepth.claim at resolves
  obtain ⟨N, d, start, stable⟩ := resolves Alphabet language alphabetSize closed finiteHom finiteHet
  refine ⟨N, d, start, ?_⟩
  intro n hn
  rw [← stable n hn]
  unfold HussainRecognitionDepth.recognitionDepth
  have agrees := feasibleDepth_iff (@coordinateReadout Alphabet language n)
  refine ⟨(agrees _).mpr (Nat.find_spec _), ?_⟩
  intro depth feasible
  exact Nat.find_min' _ ((agrees depth).mp feasible)
