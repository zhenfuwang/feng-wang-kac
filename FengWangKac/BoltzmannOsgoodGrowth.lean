import FengWangKac.BoltzmannHSUbjTruncated
import FengWangKac.BoltzmannHSUbdChaos
import FengWangKac.BoltzmannHSUbiChaos

/-! # One-sided growth of the discrepancy from a tensor law -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ H I : ℝ}
variable {f g h ψ ϕ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {α q x y z F G r₀ : ℝ}
variable {X : Spin} {P : Spin × Velocity → ℝ} {p : Pair} {e : Event}
variable {Z Φ : ℝ → ℝ}
variable {J : ℝ} {W' : Rate} {E : Event → ℝ}

open ParticleFI ParticleFI.Marginal KacFisherPropagation
variable {seq : ℕ → Velocity → ℝ} {ρ₀ : ℝ}
variable {U₀ : ∀ k, ℝ → Configuration k → ℝ} {r₁ : ℕ → ℝ}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : ∀ k, Configuration k → ℝ}
variable {F₁ : ℕ → Configuration k → ℝ} {i j₁ : Fin k}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Λ₀ : DeFinetti Y I} {σ : Direction}
variable {P₁ : Configuration (k+1) → ℝ} {i₁ : Fin (k+1)} {V : Configuration k}

variable {Φ₁ Φ₂ Q Z₁ : ℝ → ℝ} {p₀ : Polynomial ℝ}
variable {A₀ : Mixture b γ f I U₀}
variable {τ₀ a₀ a₁ q₀ q₁ r₂ r₃ : ℝ}
variable {a₀' a₁' q₀' q₁' : Velocity → ℝ} {V₁ : ℝ → Velocity → ℝ}
variable {χ : ℝ → ℝ → ℝ}
variable {A₁ : Velocity → ℝ}

open Fluctuation

variable {K₀ K₁ L₁ B₁ E₁ : ℝ}
variable {D₀ : Parameters γ κ n} {D₁ : ℕ → Parameters γ κ n}
variable {B₂ E₂ : ℝ → ℝ} {X₁ : ℕ → ℝ → ℝ}
open Continuation.PairLimit
variable {T₀ f₀ L₂ R₁ r₀' α₀ Z₀ : ℝ}

theorem Mixture.growth (A₀ : Mixture b γ f I U₀) (H : S.Limit φ u) :
    ∃ C > 0, ∀ s t, 0 ≤ s → s ≤ t →
      mixtureGap A₀ u t - mixtureGap A₀ u s ≤ C*(t-s) := by
  obtain ⟨κ,hκ₀,h₀⟩ := exists_between S.soft.1
  have hκ : VerySoft κ := ⟨hκ₀,h₀.le.trans S.soft.2⟩
  obtain ⟨n,P,hd⟩ := diagonal hκ h₀
  obtain ⟨C,hc⟩ := approximable
  let X := fun i => derivativeAt A₀ (P i).smoother (P i).M (P i).τ u
  let U := 8 * boundedRate b γ 0 + 4 * fluxPrice b γ f +
    tailCost b γ κ (information f) C 0 * (1+I^2)
  refine ⟨max 1 U,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro s t hs ht
  have hi (i) : IntegrableOn (X i) (Ioc s t) := (A₀.interval (P i) H hs ht).1
  have hu : Tendsto (fun i => ∫ r in Ioc s t, X i r) atTop
      (𝓝 (mixtureGap A₀ u t - mixtureGap A₀ u s)) :=
    ((hd.distance (A₀.mix t) (H.density t (hs.trans ht))).sub
      (hd.distance (A₀.mix s) (H.density s hs))).congr fun i =>
        (A₀.interval (P i) H hs ht).2.symm
  refine le_of_tendsto' hu fun i => ?_
  have hj : IntegrableOn (fun _ => max 1 U) (Ioc s t) :=
    integrableOn_const measure_Ioc_lt_top.ne
  refine (integral_mono_ae (hi i) hj ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact (A₀.uniform_derivative H (P i) hκ h₀ hc (hs.trans hr.1.le)).trans (le_max_right _ _)
  rw [setIntegral_const,Real.volume_real_Ioc_of_le ht,smul_eq_mul,mul_comm]

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
