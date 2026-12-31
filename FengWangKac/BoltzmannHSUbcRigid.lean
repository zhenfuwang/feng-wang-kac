import FengWangKac.BoltzmannHSUbcVariance
import FengWangKac.BoltzmannHSUagVelocity

/-! # Factorization from vanishing mixed total variation or the first two tensor moments -/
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

theorem spread_rigid (Λ₀ : DeFinetti Y I) (hf : Density f) (he : TwoMoments Y f)
    (hd : 0 < δ) :
    ∀ᵐ ξ ∂Λ₀.μ, spread (kernel 1 δ) (Λ₀.f ξ) =ᵐ[volume] spread (kernel 1 δ) f := by
  obtain ⟨_,hg⟩ := kernel_localizer 0 hd
  have hm := (smoothing_kernel 1 hd).spread_meas hf.measurable
  exact TimeScore.flip_ae
    (P := fun z : Velocity × Sample =>
      spread (kernel 1 δ) (Λ₀.f z.2) z.1 = spread (kernel 1 δ) f z.1)
    (measurableSet_eq_fun (joint_spread Λ₀ hg.meas) (hm.comp measurable_fst))
    (ae_of_all _ fun y => scalar_rigid Λ₀ hf (hg.probe y) he)

theorem sample_rigid (Λ₀ : DeFinetti Y I) (hf : Density f) (he : TwoMoments Y f) :
    ∀ᵐ ξ ∂Λ₀.μ, Λ₀.f ξ =ᵐ[volume] f := by
  have ht : Tendsto fraction atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨fraction_limit,Eventually.of_forall fun n => (fraction_range n).1⟩
  filter_upwards [ae_all_iff.mpr fun n => spread_rigid Λ₀ hf he (fraction_range n).1]
    with ξ hξ
  filter_upwards [ae_all_iff.mpr hξ,spread_ae (Λ₀.density ξ).integrable 1,
    spread_ae hf.integrable 1] with y he' hl hr
  exact tendsto_nhds_unique ((hl.comp ht).congr he') (hr.comp ht)

theorem total_zero_of_tensor (Λ₀ : DeFinetti Y I) (hf : Density f) (he : TwoMoments Y f) :
    total Λ₀ f = 0 := by
  refine (integral_eq_zero_iff_of_nonneg (fun ξ => (positiveMass_range hf (Λ₀.density ξ)).1)
    (total_int Λ₀ hf)).mpr ?_
  filter_upwards [sample_rigid Λ₀ hf he] with ξ hξ
  have h := (distance_positiveMass hf (Λ₀.density ξ)).symm.trans (distance_zero_of_ae hξ.symm)
  exact (mul_eq_zero.mp h).resolve_left two_ne_zero

theorem sample_of_total_zero (Λ₀ : DeFinetti Y I) (hf : Density f) (he : total Λ₀ f = 0) :
    ∀ᵐ ξ ∂Λ₀.μ, Λ₀.f ξ =ᵐ[volume] f := by
  have hi := (integral_eq_zero_iff_of_nonneg (fun ξ => (positiveMass_range hf (Λ₀.density ξ)).1)
    (total_int Λ₀ hf)).mp he
  filter_upwards [hi] with ξ hξ
  have hu := Λ₀.density ξ
  have hv := distance_positiveMass hf hu
  rw [hξ,Pi.zero_apply,mul_zero] at hv
  exact (ae_of_distance_zero hf.integrable hu.integrable hv.le).symm

theorem tensor_of_total_zero (Λ₀ : DeFinetti Y I) (hf : Density f)
    (he : total Λ₀ f = 0) (k : ℕ) :
    Y k =ᵐ[volume] tensorDensity f := by
  have hm : Measurable (tensorDensity (N := k) f) := by
    unfold tensorDensity
    exact Finset.measurable_prod _ fun i _ => hf.measurable.comp (measurable_pi_apply i)
  have hh := TimeScore.flip_ae (μ := Λ₀.μ) (ν := volume)
    (P := fun z : Sample × Configuration k =>
      tensorDensity (Λ₀.f z.1) z.2 = tensorDensity f z.2)
    (measurableSet_eq_fun (tensor_measurable Λ₀ k) (hm.comp measurable_snd))
    ((sample_of_total_zero Λ₀ hf he).mono fun _ h => tensor_ae h k)
  filter_upwards [Λ₀.tensor k,hh] with V hV hV'
  exact hV.trans ((integral_congr_ae hV').trans (by simp))

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
