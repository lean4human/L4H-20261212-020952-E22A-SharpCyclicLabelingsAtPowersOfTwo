import Mathlib

open scoped BigOperators Classical

def guptaTwoPowerEvenVertex (r : ℕ) : ZMod (2 ^ r) →+ ZMod (2 ^ (r + 1)) :=
  ZMod.lift (2 ^ r) ⟨(AddMonoidHom.mulLeft 2).comp (Int.castAddHom _), by
    change 2 * ((↑(2 ^ r : ℕ) : ℤ) : ZMod (2 ^ (r + 1))) = 0
    have hz : ((2 ^ r * 2 : ℕ) : ZMod (2 ^ (r + 1))) = 0 := by
      simpa only [← pow_succ] using ZMod.natCast_self (2 ^ (r + 1))
    simpa only [Int.cast_natCast, Nat.cast_mul, Nat.cast_two, mul_comm] using hz⟩

def guptaTwoPowerIndexParity (r : ℕ) : ZMod (2 ^ (r + 1)) →+* ZMod 2 :=
  ZMod.castHom (by rw [pow_succ]; exact dvd_mul_left _ _) _

def guptaTwoPowerStepIndicator {ι : Type*} [DecidableEq ι] (S : Finset ι) (t : ι) : ℚ :=
  if t ∈ S then 1 else 0

noncomputable def guptaTwoPowerStepTransform {r : ℕ} (S : Finset (ZMod (2 ^ (r + 1))))
    (k : ZMod (2 ^ (r + 1))) : ℂ :=
  ∑ t : ZMod (2 ^ (r + 1)), (guptaTwoPowerStepIndicator S t : ℂ) * ZMod.stdAddChar (-(k * t))

noncomputable def guptaTwoPowerWithinStep {r : ℕ} (X Y : Finset (ZMod (2 ^ (r + 1))))
    (k : ZMod (2 ^ (r + 1))) : ℂ :=
  guptaTwoPowerStepTransform (r := r) X k +
    if k = -k then guptaTwoPowerStepTransform (r := r) Y k else 0

def guptaTwoPowerScalarTests (r : ℕ) (U V X Y : Finset (ZMod (2 ^ (r + 1)))) : Prop :=
  ∀ k : ZMod (2 ^ (r + 1)),
    let a := guptaTwoPowerStepTransform (r := r) U k
    let b := guptaTwoPowerStepTransform (r := r) V k
    let x := guptaTwoPowerStepTransform (r := r) X k
    let y := guptaTwoPowerStepTransform (r := r) Y k
    if k ≠ -k ∧ y ≠ 0 then a = 0 ∧ b = 0 ∧ x = 0
    else
      let p : ZMod (2 ^ (r + 2)) := k.val
      let z : ℂ := ZMod.stdAddChar p * guptaTwoPowerWithinStep (r := r) X Y k
      (a = b ∧ z.im = 0) ∨ (a + b = 0 ∧ z.re = 0)

def guptaPowerOfTwoCriterion : (r : ℕ) →
    Matrix (ZMod (2 ^ (r + 1))) (ZMod (2 ^ (r + 1))) ℚ → Prop
  | 0, A => ∀ i j, A i j = if i = j then 0 else 1
  | r + 1, A =>
    let e := guptaTwoPowerEvenVertex (r + 1)
    ∃ U V X Y : Finset (ZMod (2 ^ (r + 1))),
      0 ∉ U ∧ 0 ∉ V ∧
      (∀ t, -t ∈ U ↔ t ∈ U) ∧ (∀ t, -t ∈ V ↔ t ∈ V) ∧
      (∀ x ∈ X, ∀ y ∈ Y, guptaTwoPowerIndexParity r x ≠ guptaTwoPowerIndexParity r y) ∧
      (∀ u v, A (e u) (e v) = guptaTwoPowerStepIndicator U (u - v)) ∧
      (∀ u v, A (e u + 1) (e v + 1) = guptaTwoPowerStepIndicator V (u - v)) ∧
      (∀ u v, A (e u) (e v + 1) =
        guptaTwoPowerStepIndicator X (u - v) + guptaTwoPowerStepIndicator Y (u + v)) ∧
      (∀ u v, A (e u + 1) (e v) =
        guptaTwoPowerStepIndicator X (v - u) + guptaTwoPowerStepIndicator Y (v + u)) ∧
      guptaTwoPowerScalarTests r U V X Y

noncomputable def guptaTwoPowerFourier (N : ℕ) [NeZero N] : Matrix (ZMod N) (ZMod N) ℂ :=
  fun i j => ZMod.stdAddChar (-(i * j)) / Real.sqrt N

noncomputable def guptaTwoPowerEdgeFourier {N : ℕ} [NeZero N]
    (H : SimpleGraph (ZMod N)) [DecidableRel H.Adj] : Matrix (ZMod N) (ZMod N) ℂ :=
  guptaTwoPowerFourier N * H.adjMatrix ℂ * guptaTwoPowerFourier N

def guptaTwoPowerSharp {N : ℕ} [NeZero N] (H : SimpleGraph (ZMod N)) [DecidableRel H.Adj] : Prop :=
  0 < H.edgeFinset.card ∧
    (∑ i, ∑ j, ‖guptaTwoPowerEdgeFourier H i j‖) /
        Real.sqrt (∑ i, ∑ j, ‖guptaTwoPowerEdgeFourier H i j‖ ^ 2) =
      (∑ i, |(H.isHermitian_adjMatrix ℂ).eigenvalues i|) /
        Real.sqrt (2 * H.edgeFinset.card)

def guptaTwoPowerDirectedEdges {N : ℕ} [NeZero N]
    (H : SimpleGraph (ZMod N)) [DecidableRel H.Adj] : Finset (ZMod N × ZMod N) :=
  Finset.univ.filter fun p => H.Adj p.1 p.2

def guptaTwoPowerEdgeEnergy {N : ℕ} [NeZero N]
    (H : SimpleGraph (ZMod N)) [DecidableRel H.Adj] : ℕ :=
  (guptaTwoPowerDirectedEdges H).addEnergy (guptaTwoPowerDirectedEdges H)

def wishpool_target_prop : Prop :=
  ∀ (V : Type*) (r : ℕ) (G : SimpleGraph V) (label : ZMod (2 ^ (r + 1)) ≃ V),
    (∃ x y, G.Adj x y) →
    let H := G.comap label
    let criterion := guptaPowerOfTwoCriterion r (H.adjMatrix ℚ)
    (guptaTwoPowerSharp H ↔ criterion) ∧
    (guptaTwoPowerEdgeEnergy H = (2 ^ (r + 1)) ^ 2 * ((H.adjMatrix ℕ) ^ 4).trace ↔ criterion)
