import FengWangKac.KacStochasticSolution
import FengWangKac.KacProfileDynamics
import FengWangKac.KacPacketUniqueness

/-! # Brownian realization of all particle solutions for Gaussian dominated products -/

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

variable {p : Velocity → ℝ} {L : ℝ}

theorem gaussian_stochastic_law (hn : 0 < N) (hp : PositiveDensity p) (hL : 0 < L)
    (hg : ∀ v, p v ≤ L * exp (-‖v‖^2/L))
    (hF : IsWeakKacSolution F) (hi : F 0 =ᵐ[volume] tensorDensity p) :
    StochasticLaw hp F := by
  obtain ⟨W,Q,X,hQ,hw,hc,h⟩ := gaussian_sample hn hp hL hg
  obtain ⟨R,P,Z,hP,_,hd,g⟩ := gaussian_sample (show 0 < auxSize N from Nat.succ_pos _) hp hL hg
  obtain ⟨S,H⟩ := h.couple g
  obtain ⟨B,hb⟩ := H.driven hc hd
  have hu : UniqueWeakKacFrom F := hw.unique_solution hn hF hi
  exact ⟨Q.prod P,_,primaryPath _ X,B,(h.primary P).dynamics_of_unique hp hw hu hi,hb⟩

/-- No continuity assumption on the initial density is required. -/
theorem sde_of_gaussian (hn : 0 < N) (hp : PositiveDensity p) (hL : 0 < L)
    (hg : ∀ v, p v ≤ L * exp (-‖v‖^2/L)) :
    ∃ F : ℝ → Configuration N → ℝ, IsWeakKacSolution F ∧ F 0 = tensorDensity p ∧
      UniqueWeakKacFrom F ∧ EnergyLocallyBounded F ∧ StochasticLaw hp F := by
  obtain ⟨_,hw,_⟩ := gaussian_packet hp hL hg N
  obtain ⟨F,hF,h₀,hu,hb⟩ := hw.normalized_solution hn (tensorDensity_mass_one hp.mass)
  exact ⟨F,hF,h₀,hu,hb,gaussian_stochastic_law hn hp hL hg hF (EventuallyEq.of_eq h₀)⟩

end FengWangKac.KacProcess
