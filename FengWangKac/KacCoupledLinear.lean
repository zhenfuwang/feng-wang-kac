import FengWangKac.KacTestRestriction

/-! # Removing both energy cutoffs in the common family -/

noncomputable section
open MeasureTheory Filter Real Set
open scoped ContDiff Topology ENNReal

namespace FengWangKac.KacProcess
open ParticleFisher

variable {N : ℕ} {a : InitialBounds} {W R : RadialWeight N}
variable {f g φ : Configuration N → ℝ} {F G : ℝ → Configuration N → ℝ}
variable {μ ν : Measure (Configuration N)} {t s r c B : ℝ} {A D : Set (Configuration N)}
variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {X Y : ℝ → Ω → Configuration N}
variable {hn : 0 < N} {H : Ω → ℝ} {U : Set Ω}
open KacDiffusion Finset Metric Sharp.Difference
variable {z : Velocity} {V : Configuration N} {δ C K D : ℝ}
  {i j : Fin N} {k : Fin 3} {S : Set (Configuration N)}
variable {M : ℕ} {hm : 0 < M} {W' : RadialWeight M} {μ' : Measure (Configuration M)}
  {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ} {Z : ℝ → Ξ → Configuration M}
variable {h : Sample W hn μ Q X} {g : Sample W' hm μ' P Z}
    {S : Ito.Space (Ω × Ξ) (JointNoise N M)}

theorem Coupled.linear [IsFiniteMeasure Q] [IsFiniteMeasure P] (H : Coupled h g S)
    (hc : PairCost W) (hd : PairCost W') (L : Configuration N →L[ℝ] ℝ)
    (K : Configuration M →L[ℝ] ℝ) :
    Ito.combine (testPair X L) (testPair Z K) ∈ S := by
  let A := fun m => energyEvent X m ×ˢ energyEvent Z m
  have ha (m : ℕ) :
      MeasurableSet[Ito.joint h.filtration g.filtration 0] (A m) := by
    have h₁ := h.energyEvent_measurable m
    have h₂ := g.energyEvent_measurable m
    letI := h.filtration 0
    letI := g.filtration 0
    exact h₁.prod h₂
  have he (x : Ω × Ξ) : ∀ᶠ m in atTop, x ∈ A m :=
    (energyEvent_eventually X x.1).and (energyEvent_eventually Z x.2)
  refine H.maximal.localize ((h.linear_energy hc L).combine (g.linear_energy hd K))
    (Ito.Process.combine (p := testPair X L) (q := testPair Z K)
      (h.linear_process hc L) (g.linear_process hd K)) ha he ?_
  intro m
  refine ⟨_,H.tests _ (restrictEnergy_test m L.contDiff) _ (restrictEnergy_test m K.contDiff),
    fun x hx t => ?_⟩
  have hl := h.test_restriction hx.1 L t
  have hk := g.test_restriction hx.2 K t
  exact ⟨congrArg₂ Ito.block hl.1 hk.1,congrArg₂ (· + ·) hl.2 hk.2⟩

end FengWangKac.KacProcess
