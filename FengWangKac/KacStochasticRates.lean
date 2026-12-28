import FengWangKac.KacStochasticSolution
import FengWangKac.OriginalFromInitial
import FengWangKac.SharpLocalFromInitial

/-! # Original and sharp rates for the laws of one Brownian particle system -/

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

/-- One choice of the particle solution and its driving motions works for
all horizons. Every rate constant is fixed before the datum and the
number of particles. -/
theorem stochastic_rates_from_initial (a : InitialBounds) :
    ∃ K > (0:ℝ), ∃ D > (0:ℝ), ∃ d > (0:ℝ), ∃ A > (0:ℝ), ∃ C > (0:ℝ),
    ∃ L : ℝ → ℝ, (∀ T, 0 ≤ T → 0 < L T) ∧
    ∀ {p : Velocity → ℝ} (hp : InitialDensity a p) {n : ℕ}, 0 < n →
      ∃ F : ℝ → Configuration n → ℝ,
        IsWeakKacSolution F ∧ F 0 = tensorDensity p ∧ UniqueWeakKacFrom F ∧
        StochasticLaw (show PositiveDensity p from ⟨hp.pos,hp.mass⟩) F ∧
        OriginalRates K D d (Landau.flow hp) F ∧
        ∀ T, 0 ≤ T → Sharp.FiniteRate (A * exp (C*T)) T (Landau.flow hp) F ∧
          Sharp.LocalRates (L T) T F (Landau.flow hp) := by
  obtain ⟨K,hK,D,hD,d,hd,_,_,_,_,ho⟩ := original_from_initial a
  obtain ⟨A,hA,C,hC,hr⟩ := Sharp.rates_from_initial a
  choose! L hL hr' using hr
  refine ⟨K,hK,D,hD,d,hd,A,hA,C,hC,L,hL,?_⟩
  intro p hp n hn
  obtain ⟨F,hF,h₀,hU,hs⟩ := sde_from_initial hn hp
  have he : F 0 =ᵐ[volume] tensorDensity p := EventuallyEq.of_eq h₀
  exact ⟨F,hF,h₀,hU,hs,((ho hp).2.2.2 hn).2 F hF he,
    fun T hT => (hr' T hT hp hn).2 F hF he⟩

end FengWangKac.KacProcess
