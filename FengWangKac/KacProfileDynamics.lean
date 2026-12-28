import FengWangKac.KacProfileSample
import FengWangKac.KacPrimarySample

/-! # Identifying particle trajectories by uniqueness from the initial law -/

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

variable {p : Velocity → ℝ}

theorem Sample.dynamics_of_unique [IsProbabilityMeasure Q] (hp : PositiveDensity p)
    (hw : Packet W (tensorDensity p)) (h : Sample W hn (law (tensorDensity p)) Q X)
    (hu : UniqueWeakKacFrom F) (hi : F 0 =ᵐ[volume] tensorDensity p) :
    Dynamics hp F Q X := by
  obtain ⟨hf,he⟩ := hw.flow_weak (tensorDensity_mass_one hp.mass)
  exact ⟨inferInstance,h.process.start.trans (hp.tensor_law N),fun t ht =>
    (h.process.marginal ht).trans (law_congr (hu hf (hi.trans he.symm) t ht).symm),
    h.conservative,W,hn,h.process⟩

end FengWangKac.KacProcess
