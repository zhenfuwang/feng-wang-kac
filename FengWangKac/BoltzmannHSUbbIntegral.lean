import FengWangKac.BoltzmannHSUbbPoint

/-! # The mixed total variation inequality on every controlled time interval -/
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

structure Control (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ)
    (B E : ℝ → ℝ) (s t : ℝ) : Prop where
  rate : IntegrableOn B (Ioc s t)
  remainder : IntegrableOn E (Ioc s t)
  row : ∀ᵐ r ∂volume.restrict (Ioc s t),
    0 ≤ B r ∧ 0 ≤ E r ∧ TransferAt b γ (u r) (B r) (E r)

theorem Control.restrict (h : Control b γ u B₂ E₂ s t)
    (h' : Ioc a A ⊆ Ioc s t) : Control b γ u B₂ E₂ a A :=
  ⟨h.rate.mono_set h',h.remainder.mono_set h',
    ae_restrict_of_ae_restrict_of_subset h' h.row⟩

theorem Mixture.comparison (A₀ : Mixture b γ f I U₀) (H : S.Limit φ u)
    (hs : 0 ≤ s) (ht : s ≤ t) (hr : Control b γ u B₂ E₂ s t) :
    mixtureGap A₀ u t - mixtureGap A₀ u s ≤
      ∫ r in Ioc s t, fixedPrice A₀ u B₂ E₂ r := by
  obtain ⟨κ,hκ₀,h₀⟩ := exists_between S.soft.1
  have hκ : VerySoft κ := ⟨hκ₀,h₀.le.trans S.soft.2⟩
  obtain ⟨n,P,hd⟩ := diagonal hκ h₀
  obtain ⟨C,hc⟩ := approximable
  let X := fun i => derivativeAt A₀ (P i).smoother (P i).M (P i).τ u
  let G := fixedPrice A₀ u B₂ E₂
  let U := 8 * boundedRate b γ 0 + 4 * fluxPrice b γ f +
    tailCost b γ κ (information f) C 0 * (1+I^2)
  have hi (i) : IntegrableOn (X i) (Ioc s t) := (A₀.interval (P i) H hs ht).1
  have hu : Tendsto (fun i => ∫ r in Ioc s t, X i r) atTop
      (𝓝 (mixtureGap A₀ u t - mixtureGap A₀ u s)) :=
    ((hd.distance (A₀.mix t) (H.density t (hs.trans ht))).sub
      (hd.distance (A₀.mix s) (H.density s hs))).congr fun i =>
        (A₀.interval (P i) H hs ht).2.symm
  have hg := A₀.fixed_int H hs hr.rate hr.remainder
  haveI : IsFiniteMeasure (volume.restrict (Ioc s t)) :=
    ⟨by simp⟩
  refine upper_pass (E := fun i r => max 0 (X i r-G r)) (C := max 0 U) hi hg hu ?_
  filter_upwards [hr.row,ae_restrict_mem measurableSet_Ioc] with r hrow hr'
  have hx := hs.trans hr'.1.le
  have hn : 0 ≤ G r := add_nonneg
    (mul_nonneg hrow.1 (A₀.gap_range H hx).1) (mul_nonneg hrow.2.1 (by positivity))
  refine ⟨fun i => ?_,fun i => ?_,positive_excess
    (A₀.eventual_drift H hd hκ h₀ hc hx hrow.2.2 hrow.2.1)⟩
  · exact sub_le_iff_le_add'.mp (le_max_right _ _)
  exact max_le_max le_rfl ((sub_le_self _ hn).trans
    (A₀.uniform_derivative H (P i) hκ h₀ hc hx))

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
