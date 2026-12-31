import FengWangKac.BoltzmannRightCostBound

/-! # Conversion from time averages to concentration budgets -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace RightCost
open MassTime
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
variable {F₂ : ℝ → ℝ} {z₂ β₁' σ₁' γ₃ : ℝ}

theorem scale_upper (P₂ : RightPeak.Powers γ ν₀ A) :
    ∃ M > (0:ℝ), ∀ r > (0:ℝ), ∀ R ∈ Icc r (2*r), R ≤ 1 →
      span P₂ (2*r) ≤ M*R^ν₀ := by
  have h := exponent_pos P₂
  have hd : 0 < (2:ℝ)^MassTime.exponent P₂-1 :=
    sub_pos.mpr (Real.one_lt_rpow (by norm_num) h)
  refine ⟨4^MassTime.exponent P₂/(2^MassTime.exponent P₂-1),by positivity,fun r hr R hR hu => ?_⟩
  have hp := hr.trans_le hR.1
  have he : ν₀ < MassTime.exponent P₂ := by unfold MassTime.exponent; linarith only [index_gt P₂]
  rw [span,show 2*(2*r) = 4*r by ring,Real.mul_rpow (by norm_num) hr.le,
    div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow hr.le hR.1 h.le).trans
      (Real.rpow_le_rpow_of_exponent_ge hp hu he.le)) (by positivity)) hd.le

theorem Watch.supply (hw : Watch u s T δ α C)
    (P₂ : RightPeak.Powers γ ν₀ A) (hs : s < T) (ha : 0 ≤ α) (hc : 0 < C)
    (hb : b₁ ∈ Ioo (0:ℝ) 1) (he : A ≤ (δ+ν₀*α)*b₁) :
    ∃ M > (0:ℝ), ∀ n, s + span P₂ (MassTime.radius n) ≤ T →
      Budget u A b₁ s (s+span P₂ (MassTime.radius n)) (MassTime.radius (n+1)) M := by
  have ht := sub_pos.mpr hs
  obtain ⟨P,hP,hp⟩ := scale_upper P₂
  refine ⟨(T-s)^(1-b₁)*(C*P^α)^b₁,by positivity,?_⟩
  intro n hn R hr τ H X hτ hh hu hx hi
  have hd := span_pos P₂ (radius_pos n)
  have hr₁ := (radius_pos _).trans_le hr.1
  have hr₂ := hr.2.trans ((twice n).trans_le (radius_one n))
  have hl := hw _ ⟨hd,by linarith only [hn]⟩ R ⟨hr₁,hr₂⟩ τ H X hτ hh hu hx hi
  have hg := hp _ (radius_pos (n+1)) R hr hr₂
  rw [twice] at hg
  have h₁ : H*X ≤ C*P^α*R^(δ+ν₀*α) := by
    refine hl.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd.le hg ha)
      (by positivity)).trans_eq ?_)
    rw [Real.mul_rpow hP.le (by positivity),← Real.rpow_mul hr₁.le,Real.rpow_add hr₁]
    ring
  exact (split_duration (by positivity) hr₁ hh (by linarith only [hn,hu,hτ] : H ≤ T-s)
    hx hb h₁).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hr₁ hr₂ he) (by positivity))

end RightCost
end FengWangKac.Boltzmann.Continuation.Viscosity
