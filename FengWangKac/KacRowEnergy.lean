import FengWangKac.KacEmbeddedRows

/-! # Predictability and square integrability of each diffusion entry -/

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

def coefficient (X : ℝ → Ω → Configuration N) (r : Component N) (a : Channel N)
    (w : ℝ × Ω) : ℝ := rowField X r w a

theorem Sample.coefficient_measurable (h : Sample W hn μ Q X) (g : Sample W' hm μ' P Z)
    (r : Component N) (a : Channel N) :
    Measurable[Ito.predictable (Ito.joint h.filtration g.filtration)]
      (coefficient (primaryPath Ξ X) r a) :=
  (PiLp.continuous_apply 2 _ a).measurable.comp
    ((row_measurable r).comp (h.primary_state g))

theorem Coupled.coefficient_energy [IsFiniteMeasure Q] [IsFiniteMeasure P]
    (H : Coupled h g S) (hc : PairCost W) (hd : PairCost W') (r : Component N) (a : Channel N) :
    Ito.FiniteEnergy (Q.prod P) (coefficient (primaryPath Ξ X) r a) := by
  have hm := Ito.measurable_of_predictable (h.coefficient_measurable g r a)
  have he := (H.first_rows hc hd r).finite H.maximal.1
  refine ⟨hm,fun T ht => (he.integrable T ht).mono'
    (hm.norm.pow_const 2).aestronglyMeasurable ?_⟩
  filter_upwards with w
  unfold Ito.energy
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le _ a) 2

end FengWangKac.KacProcess
