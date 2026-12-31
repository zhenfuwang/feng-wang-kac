import FengWangKac.BoltzmannHSUbaDistance

/-! # One-sided passage under integration without measuring the remainder -/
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

theorem upper_pass [IsFiniteMeasure μ] {F E : ℕ → Ω → ℝ} {G : Ω → ℝ}
    (hf : ∀ i, Integrable (F i) μ) (hg : Integrable G μ)
    (ht : Tendsto (fun i => ∫ ξ, F i ξ ∂μ) atTop (𝓝 x))
    (he : ∀ᵐ ξ ∂μ, (∀ i, F i ξ ≤ G ξ + E i ξ) ∧
      (∀ i, E i ξ ≤ C) ∧ Tendsto (fun i => E i ξ) atTop (𝓝 0)) :
    x ≤ ∫ ξ, G ξ ∂μ := by
  let H (i : ℕ) (ξ : Ω) := max 0 (F i ξ-G ξ)
  have hi (i : ℕ) : Integrable (H i) μ := (integrable_zero _ _ _).sup ((hf i).sub' hg)
  have hb : ∀ᵐ ξ ∂μ, ∀ i, H i ξ ≤ max 0 (E i ξ) :=
    he.mono fun ξ h i => max_le_max le_rfl (sub_le_iff_le_add'.mpr (h.1 i))
  have hn : Tendsto (fun i => ∫ ξ, H i ξ ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero (μ := μ) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence _
      (fun i => (hi i).aestronglyMeasurable)
      (integrable_const (max 0 C)) (fun i => ?_) ?_
    · filter_upwards [he,hb] with ξ h hξ
      exact (Real.norm_of_nonneg (show 0 ≤ H i ξ from le_max_left _ _)).le.trans
        ((hξ i).trans (max_le_max le_rfl (h.2.1 i)))
    filter_upwards [he,hb] with ξ h hξ
    exact squeeze_zero (fun i => le_max_left _ _) hξ
      (by simpa only [max_self] using (tendsto_const_nhds (x := (0:ℝ))).max h.2.2)
  have hh := ht.sub_const (∫ ξ, G ξ ∂μ)
  refine sub_nonpos.mp (le_of_tendsto_of_tendsto' hh hn fun i => ?_)
  rw [← integral_sub (hf i) hg]
  exact integral_mono ((hf i).sub' hg) (hi i) fun _ => le_max_right _ _

theorem Mixture.interval (A₀ : Mixture b γ f I U₀) (P : Parameters γ κ n)
    (H : S.Limit φ u) (hs : 0 ≤ s) (ht : s ≤ t) :
    IntegrableOn (derivativeAt A₀ P.smoother P.M P.τ u) (Ioc s t) ∧
      (∫ r in Ioc s t, derivativeAt A₀ P.smoother P.M P.τ u r) =
        variationAt A₀ P.smoother P.M P.τ u t - variationAt A₀ P.smoother P.M P.τ u s := by
  obtain ⟨K,hg⟩ := P.localizer
  have hi := (A₀.balance hg P.capPos P.widthPos H (hs.trans ht)).1.mono_set
    (Ioc_subset_Ioc_left hs)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    ((A₀.value_continuous hg P.capPos P.widthPos H).mono (fun _ hr => hs.trans hr.1))
    (fun r hr => (A₀.derivative hg P.capPos P.widthPos H (hs.trans hr.1.le)).hasDerivAt
      (Ici_mem_nhds (hs.trans_lt hr.1)))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr hi)
  rw [intervalIntegral.integral_of_le ht] at he
  exact ⟨hi,he⟩

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
