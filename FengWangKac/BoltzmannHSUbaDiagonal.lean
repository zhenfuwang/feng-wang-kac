import FengWangKac.BoltzmannHSUbaSigned

/-! # The diagonal scale and convergence of all spatial errors -/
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

structure Diagonal (P : ℕ → Parameters γ κ n) : Prop where
  height : Tendsto (fun j => (P j).M) atTop atTop
  width : Tendsto (fun j => (P j).τ) atTop (𝓝 0)
  radius : Tendsto (fun j => (P j).δ) atTop (𝓝 0)

theorem diagonal (hκ : VerySoft κ) (h₀ : κ < γ) :
    ∃ n : ℕ, ∃ P : ℕ → Parameters γ κ n, Diagonal P := by
  obtain ⟨n,P,h₁,h₂,h₃⟩ := parameters hκ h₀
  exact ⟨n,P,h₁,h₂,h₃⟩

theorem Diagonal.spatial (hd : Diagonal D₁) (hm : Measurable f) (hi : Integrable f) :
    Tendsto (fun j => spreadError (D₁ j).smoother f) atTop (𝓝 0) := by
  have ht : Tendsto (fun j => (D₁ j).δ) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hd.radius,Eventually.of_forall fun j => (D₁ j).radius⟩
  refine signed_limit (seq := fun j => spread (D₁ j).smoother f) hi
    (fun j => (D₁ j).smoothing.spread_int hm hi)
    (fun j => (D₁ j).smoothing.contraction hm hi) ?_
  filter_upwards [spread_ae hi (n+1)] with v hv
  exact hv.comp ht

theorem Diagonal.mixed (hd : Diagonal D₁) (Λ₀ : DeFinetti Y I) :
    Tendsto (fun j => smoothingLoss Λ₀ (D₁ j).smoother) atTop (𝓝 0) := by
  unfold smoothingLoss
  rw [← integral_zero (μ := Λ₀.μ) (G := ℝ)]
  exact tendsto_integral_of_dominated_convergence _ (fun j =>
    (loss_int Λ₀ (D₁ j).smoothing).aestronglyMeasurable)
    (integrable_const 2) (fun j => ae_of_all _ fun ξ =>
      loss_bound (D₁ j).smoothing (Λ₀.density ξ))
    (ae_of_all _ fun ξ => hd.spatial (Λ₀.density ξ).measurable (Λ₀.density ξ).integrable)

theorem Diagonal.regular (hd : Diagonal D₁) (hf : Density f) :
    Tendsto (fun j => regularError (D₁ j).M (D₁ j).τ f) atTop (𝓝 0) := by
  unfold regularError
  rw [← integral_zero (μ := (volume : Measure Velocity)) (G := ℝ)]
  refine tendsto_integral_of_dominated_convergence _ (fun j =>
    (regular_int (D₁ j).capPos (D₁ j).widthPos hf).aestronglyMeasurable)
    (hf.integrable.const_mul 2) (fun j => ae_of_all _ fun y => ?_) (ae_of_all _ fun y => ?_)
  · have h := regularization_range (D₁ j).capPos (D₁ j).widthPos (hf.nonneg y)
    exact (Real.norm_of_nonneg h.1).le.trans h.2
  have hh := hd.width.min (tendsto_const_nhds (x := f y))
  rw [min_eq_left (hf.nonneg y)] at hh
  refine hh.congr' ?_
  filter_upwards [hd.height.eventually (eventually_ge_atTop (f y))] with j hj
  rw [regularization,clipped_eq (D₁ j).capPos hj,sub_self,add_zero]

theorem Diagonal.gate (hd : Diagonal D₁) (hf : Measurable f) (hi : Integrable h) :
    Tendsto (fun j => gateError (D₁ j).M f h) atTop (𝓝 0) := by
  unfold gateError
  rw [← integral_zero (μ := (volume : Measure Velocity)) (G := ℝ)]
  refine tendsto_integral_of_dominated_convergence _ (fun j =>
    (gate_error_int _ hf hi).aestronglyMeasurable)
    hi.abs (fun j => ae_of_all _ fun y => ?_) (ae_of_all _ fun y => ?_)
  · rw [norm_mul,Real.norm_of_nonneg (abs_nonneg _),
      Real.norm_of_nonneg (sub_nonneg.mpr (gate_range _ _).2)]
    exact mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ (gate_range _ _).1)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hd.height.eventually (eventually_ge_atTop (f y))] with j hj
  rw [gate_eq (D₁ j).capPos hj,sub_self,mul_zero]

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
