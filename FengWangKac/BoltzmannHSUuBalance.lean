import FengWangKac.BoltzmannHSUuEntropy

/-! # Exact Boltzmann entropy balance for every viscosity limit -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.StrongLimit
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P N G Z V σ d₀ p q τ₀ η₀ : ℝ}
variable {t Λ I : ℝ} {X₀ : Spin}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
open Fisher Fisher.Temporal
variable {K₀ D₀ : ℝ} {f₀ f₁ g₀ g₁ ψ : Velocity → ℝ} {W : Rate}
theorem entropy_balance_real (h : S.Limit φ u) (hs : 0 ≤ s) (ht : s ≤ t) :
    (∫ r in Ioc s t, (production b γ (u r)).toReal) =
      boltzmannEntropy (u s) - boltzmannEntropy (u t) := by
  have hi := h.dissipative.production_integrable hs ht
  have h₁ : IntervalIntegrable (fun r => -(production b γ (u r)).toReal) volume s t :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr hi).neg
  have he := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
    ((entropy_c1 h).continuousOn.mono (fun _ hr => hs.trans hr.1))
    (fun r hr => (entropy_derivative h (hs.trans hr.1.le)).mono (fun _ h' =>
      hs.trans (hr.1.le.trans (le_of_lt h')))) h₁
  rw [intervalIntegral.integral_of_le ht,integral_neg] at he
  linarith only [he]

theorem entropy_balance (h : S.Limit φ u) (hs : 0 ≤ s) (ht : s ≤ t) :
    (∫⁻ r in Ioc s t, production b γ (u r)) =
      ENNReal.ofReal (boltzmannEntropy (u s) - boltzmannEntropy (u t)) := by
  rw [← entropy_balance_real h hs ht,ofReal_integral_eq_lintegral_ofReal
    (h.dissipative.production_integrable hs ht) (ae_of_all _ fun r => ENNReal.toReal_nonneg)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact (ENNReal.ofReal_toReal (production_finite h (hs.trans hr.1.le)).ne).symm

end FengWangKac.Boltzmann.Continuation.Viscosity.StrongLimit

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation
open StrongLimit

variable {C a L γ l D ν₀ Λ : ℝ}
variable {f : Velocity → ℝ} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {φ : ℕ → ℕ} {S : Scheme b γ f}

/-- Global differential dynamics in the Banach space of integrable densities.
The first derivative uses the full signed original collision law. Entropy
production is finite and continuous even at the initial time. -/
structure DifferentialSolution (b : Angular) (γ : ℝ) (f : Velocity → ℝ)
    (u : ℝ → Velocity → ℝ) : Prop extends StrongInput b γ f u where
  quartic : ∃ K > (0:ℝ), ∀ t ≥ 0, Expected (full b γ).law
    (fun x => |difference (u t) x| * (1+‖(before x).1‖^2)^2) K
  increments : ∀ t ≥ 0,
    Tendsto (fun s => StrongLimit.gap b γ (u t) (u s)) (𝓝[Ici 0] t) (𝓝 0)
  smoothTime : ContDiffOn ℝ 1 (fun r => embed (u r)) (Ici 0)
  equation : ∀ t ≥ 0, HasDerivWithinAt (fun s => embed (u s))
    (embed (Q (full b γ) (u t) (u t))) (Ici 0) t
  entropyTime : ContDiffOn ℝ 1 (fun s => boltzmannEntropy (u s)) (Ici 0)
  entropyDerivative : ∀ t ≥ 0, HasDerivWithinAt (fun s => boltzmannEntropy (u s))
    (-(production b γ (u t)).toReal) (Ici 0) t
  finite : ∀ t ≥ 0, production b γ (u t) < ⊤
  continuity : ContinuousOn (fun s => production b γ (u s)) (Ici 0)
  equality : ∀ s ≥ 0, ∀ t ≥ s, (∫⁻ r in Ioc s t, production b γ (u r)) =
    ENNReal.ofReal (boltzmannEntropy (u s) - boltzmannEntropy (u t))

theorem Scheme.Limit.differential (h : S.Limit φ u) :
    DifferentialSolution b γ f u := by
  refine ⟨h.strong_input,quartic_bound h,fun _ => gap_zero h,differentiable h,?_,
    entropy_c1 h,fun _ => StrongLimit.entropy_derivative h,fun _ => production_finite h,
    production_continuous h,fun _ hs _ => StrongLimit.entropy_balance h hs⟩
  intro t ht
  rw [← flux_eq]
  exact StrongLimit.derivative h ht

theorem global_differential (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hc : γ + ν₀ ≤ -2) :
    ∃ u, DifferentialSolution b γ f u ∧ Relaxes u (equilibriumDensity f) := by
  obtain ⟨S⟩ := scheme_exists hf hb hγ hg hd hc
  obtain ⟨φ,u,h⟩ := S.limit_exists
  exact ⟨u,h.differential,h.relaxes hb⟩

end FengWangKac.Boltzmann.Continuation.Viscosity
