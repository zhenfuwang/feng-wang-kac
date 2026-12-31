import FengWangKac.BoltzmannLogPeakScale

/-! # Integrability of truncated height profiles -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LogPeak
open RightPeak MassTime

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

def term (A b₁ : ℝ) (Z₁ : ℝ → ℝ) (n : ℕ) (t : ℝ) :=
  profile (increasing A) (decreasing A b₁) ((Z₁ t)^b₁) n

def trunc (A : ℝ) (Z₁ : ℝ → ℝ) (n : ℕ) (t : ℝ) :=
  min ((Z₁ t)^A) (increasing A ^ n)

theorem term_nn (hz : ∀ t, 0 < Z₁ t) (A b₁ : ℝ) (n : ℕ) (t : ℝ) :
    0 ≤ term A b₁ Z₁ n t := by
  have ht := hz t
  unfold term profile increasing decreasing
  exact le_min (by positivity) (by positivity)

theorem term_int (hm : Measurable Z₁) (hz : ∀ t, 0 < Z₁ t)
    (A b₁ s T : ℝ) (n : ℕ) :
    IntegrableOn (term A b₁ Z₁ n) (Ioc s T) := by
  have hh : Measurable (term A b₁ Z₁ n) :=
    measurable_const.min ((hm.pow_const b₁).mul measurable_const)
  refine (integrableOn_const (C := increasing A ^ n) measure_Ioc_lt_top.ne).mono'
    hh.aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [Real.norm_of_nonneg (term_nn hz _ _ _ _)]
  exact min_le_left _ _

theorem trunc_int (hm : Measurable Z₁) (hz : ∀ t, 0 < Z₁ t)
    (A s T : ℝ) (n : ℕ) :
    IntegrableOn (trunc A Z₁ n) (Ioc s T) := by
  have hh : Measurable (trunc A Z₁ n) := (hm.pow_const A).min measurable_const
  refine (integrableOn_const (C := increasing A ^ n) measure_Ioc_lt_top.ne).mono'
    hh.aestronglyMeasurable (ae_of_all _ fun y => ?_)
  have hy := hz y
  have hp : 0 ≤ trunc A Z₁ n y :=
    le_min (by positivity) (by unfold increasing; positivity)
  rw [Real.norm_of_nonneg hp]
  exact min_le_right _ _

end LogPeak
end FengWangKac.Boltzmann.Continuation.Viscosity
