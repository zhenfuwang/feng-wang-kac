import FengWangKac.KacPrimarySample
import FengWangKac.KacDriven

/-! # The Kac particle SDE for every positive particle number and every original initial density -/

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

abbrev SampleSpace (N : ℕ) :=
  Answers (Configuration N) × Answers (Configuration (auxSize N))

/-- The same process realizes the Markov evolution, the master equation
marginals and the antisymmetric stochastic equation. -/
def StochasticLaw {p : Velocity → ℝ} (hp : PositiveDensity p)
    (F : ℝ → Configuration N → ℝ) : Prop :=
  ∃ (Q : Measure (SampleSpace N)) (ℱ : Filtration ℝ (inferInstance : MeasurableSpace (SampleSpace N)))
      (X : ℝ → SampleSpace N → Configuration N) (B : Channel N → ℝ → SampleSpace N → ℝ),
    Dynamics hp F Q X ∧ Driven Q ℱ X B

variable {p : Velocity → ℝ}

theorem stochastic_law (hn : 0 < N) (hp : InitialDensity a p)
    (hF : IsWeakKacSolution F) (hi : F 0 =ᵐ[volume] tensorDensity p) :
    StochasticLaw (show PositiveDensity p from ⟨hp.pos,hp.mass⟩) F := by
  obtain ⟨W,Q,X,hQ,hw,hc,h⟩ := sample_with_cost hn hp
  obtain ⟨R,P,Z,hP,_,hd,g⟩ := sample_with_cost (show 0 < auxSize N from Nat.succ_pos _) hp
  obtain ⟨S,H⟩ := h.couple g
  obtain ⟨B,hb⟩ := H.driven hc hd
  exact ⟨Q.prod P,_,primaryPath _ X,B,(h.primary P).dynamics hp hw hF hi,hb⟩

theorem sde_from_initial (hn : 0 < N) (hp : InitialDensity a p) :
    ∃ F : ℝ → Configuration N → ℝ, IsWeakKacSolution F ∧ F 0 = tensorDensity p ∧
      UniqueWeakKacFrom F ∧ StochasticLaw (show PositiveDensity p from ⟨hp.pos,hp.mass⟩) F := by
  obtain ⟨F,hF,h₀,hU,_⟩ := hp.exists_unique_weak_kac hn
  exact ⟨F,hF,h₀,hU,stochastic_law hn hp hF (EventuallyEq.of_eq h₀)⟩

end FengWangKac.KacProcess
