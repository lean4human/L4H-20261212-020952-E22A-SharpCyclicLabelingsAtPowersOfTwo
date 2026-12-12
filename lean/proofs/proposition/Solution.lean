-- trureturing-ref: b09136dcb709df97532d83220c06b34c2137fca2
import Target
import D5.S3.Combinatorics.Graph.GuptaSharpTwoPower.Classification

open D5.S3.Combinatorics.Graph.GuptaSharpTwoPower
open scoped Classical

private theorem guptaCriterionCorrespondence (r : ℕ)
    (A : Matrix (ZMod (2 ^ (r + 1))) (ZMod (2 ^ (r + 1))) ℚ) :
    PowerOfTwoClassification r A ↔ guptaPowerOfTwoCriterion r A := by
  cases r with
  | zero => rfl
  | succ r =>
    simp only [PowerOfTwoClassification, guptaPowerOfTwoCriterion]
    constructor
    · rintro ⟨P, hTests⟩
      exact ⟨P.U, P.V, P.X, P.Y, P.zero_not_mem_U, P.zero_not_mem_V, P.neg_mem_U, P.neg_mem_V,
        P.cross_parity, P.even_even, P.odd_odd, P.even_odd, P.odd_even, hTests⟩
    · rintro ⟨U, V, X, Y, hU0, hV0, hU, hV, hXY, hEE, hOO, hEO, hOE, hTests⟩
      let P : ParityStepSets r A := ⟨U, V, X, Y, hU0, hV0, hU, hV, hXY, hEE, hOO, hEO, hOE⟩
      exact ⟨P, hTests⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro V r G label hEdge
  obtain ⟨hFourier, hEnergy⟩ :=
    D5.S3.Combinatorics.Graph.GuptaSharpTwoPower.result r G label hEdge
  have hCriterion := guptaCriterionCorrespondence r (cyclicAdjacency G label)
  exact ⟨hFourier.trans hCriterion, hEnergy.trans hCriterion⟩
