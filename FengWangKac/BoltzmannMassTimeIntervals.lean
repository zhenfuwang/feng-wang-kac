import FengWangKac.BoltzmannMassTimeSchedule

/-! # A test involving only uninterrupted intervals of concentration -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace MassTime
open RightPeak CapMass LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ₀ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial Comparison
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F₁ G₁ : Ω → ℝ}
variable {p₁ p₂ α₁ θ₁ J₁ K₁ M₁ q₁ h δ₁ z₁ z₂ : ℝ} {Z₁ : ℝ → ℝ}
variable {χ η₁ a₁ ℓ z₀' X₁ J₂ θ₂ ι₁ ι₂ P₁ : ℝ} {ξ₁ : Velocity}
open Partial.Smoothing
variable {P₂ : RightPeak.Powers γ ν₀ A}
variable {P₃ : ℕ → ℝ} {d₂ b₁ V W₁ E Q Y₁ K₂ L₀ L₁ : ℝ}

/-- Uniform cost for intervals on which at each time some translated
exponential probe at the given radius has normalized mass at least X.
The center is allowed to change with time. -/
def Budget (u : ℝ → Velocity → ℝ) (A b₁ s T r P : ℝ) : Prop :=
  ∀ R ∈ Icc r (2*r), ∀ τ h X : ℝ, s ≤ τ → 0 < h → τ+h ≤ T → 0 < X →
    (∀ t ∈ Icc τ (τ+h), ∃ w, X*R^2 ≤ exp 1*Backward.average (u t) w R) →
    h*X^b₁ ≤ P*R^A

theorem pick_small (hd : 0 < d) (hb : b₁ < q) (hM : 0 < M) :
    ∃ η ∈ Ioc (0:ℝ) 1, ∀ X ∈ Ioc (0:ℝ) η,
      M*X^q < d*(X/2)^b₁ := by
  let Y := d/(2*M*2^b₁)
  have hy : 0 < Y := by unfold Y; positivity
  have hq := sub_pos.mpr hb
  refine ⟨min 1 (Y^((q-b₁)⁻¹)),⟨by positivity,min_le_left _ _⟩,fun X hx => ?_⟩
  have hp := hx.1
  have he := Real.rpow_le_rpow hp.le (hx.2.trans (min_le_right _ _)) hq.le
  rw [Real.rpow_inv_rpow hy.le hq.ne',Real.rpow_sub hp] at he
  rw [Real.div_rpow hp.le (by norm_num)]
  have hh := (div_le_div_iff₀ (by positivity : 0 < X^b₁)
    (by positivity : 0 < 2*M*2^b₁)).mp he
  rw [← mul_div_assoc,lt_div_iff₀ (by positivity)]
  linarith only [hh,show 0 < d*X^b₁ by positivity]

theorem detect (hl : S.Limit φ u) (ht : 0 ≤ t) (hf : PositiveDensity (u t))
    (hr : 0 < R) (hu : R ≤ 1)
    (hm : X*R^2 ≤ CapMass.peak (u t) R) :
    ∃ w, X*R^2 ≤ exp 1*Backward.average (u t) w R := by
  obtain ⟨w,hw⟩ := exists_peak hl ht hr hu
  exact ⟨w,((hm.trans_eq hw.eq).trans (sample_ball (hl.density _ ht) hr w)).trans
    (exp_ball hf hr le_rfl w)⟩

end MassTime
end FengWangKac.Boltzmann.Continuation.Viscosity
