import FengWangKac.KacProcessProductLaw

/-! # Continuous conservative particle dynamics under Assumption 1.2 -/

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

/-- The unique product-data master equation is the law of a continuous
Markov process solving the diffusion martingale problem. -/
theorem dynamics_from_initial {p : Velocity → ℝ} (hn : 0 < N) (hp : InitialDensity a p) :
    ∃ (F : ℝ → Configuration N → ℝ) (Q : Measure (Answers (Configuration N)))
        (X : ℝ → Answers (Configuration N) → Configuration N),
      IsWeakKacSolution F ∧ F 0 = tensorDensity p ∧ UniqueWeakKacFrom F ∧
      Dynamics (show PositiveDensity p from ⟨hp.pos,hp.mass⟩) F Q X := by
  obtain ⟨F,hF,hi,hu,_⟩ := hp.exists_unique_weak_kac hn
  obtain ⟨Q,X,h⟩ := dynamics_for_solution hn hp hF (EventuallyEq.of_eq hi)
  exact ⟨F,Q,X,hF,hi,hu,h⟩

end FengWangKac.KacProcess
