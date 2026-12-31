import FengWangKac.BoltzmannRightPeakLow
import FengWangKac.BoltzmannRightPeakHigh

/-! # A uniform power moment from two tail exponents -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace RightPeak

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

def price (a p b : ℝ) := lowPrice p a + highPrice p b

theorem price_pos (ha : a < p₁) (hb : p₁ < B) : 0 < price a p₁ B :=
  add_pos (low_pos ha) (high_pos hb)

theorem power (hm : Measurable G₁) (hG : ∀ x, 0 ≤ G₁ x)
    (hi : Integrable F₁ μ) (hF : ∀ x, 0 ≤ F₁ x) (hp : 0 < p₁)
    (hK : 0 ≤ K) (ha : a < p₁) (hb : p₁ < B)
    (hl : ∀ L ∈ Ioc (0:ℝ) 1, above μ G₁ F₁ L ≤ K*L^(-a))
    (hh : ∀ L ≥ (1:ℝ), above μ G₁ F₁ L ≤ K*L^(-B)) :
    Expected μ (fun x => (G₁ x)^p₁ * F₁ x) (price a p₁ B*K) := by
  rw [price,add_mul]
  exact (high hm hG hi hF hp hK hb hh).trans
    (add_le_add (low hm hG hi hF hp hK ha hl) le_rfl)

theorem scaled_moment (hm : Measurable Z₁) (hZ : ∀ t, 0 < Z₁ t)
    (hp : 0 < p₁) (ha : p₁ < A)
    (hK : 0 ≤ K) (hd : 0 < d) (ht : t-s ≤ K)
    (hh : TailBound s t (fun y => (d * Z₁ y)^A) K) :
    Expected (volume.restrict (Ioc s t)) (fun y => (d * Z₁ y)^p₁) (price 0 p₁ A*K) := by
  have hi : Integrable (fun _ => (1:ℝ)) (volume.restrict (Ioc s t)) :=
    integrableOn_const measure_Ioc_lt_top.ne
  have h (L : ℝ) : above (volume.restrict (Ioc s t)) (fun y => d*Z₁ y) (fun _ => 1) L =
      volume.real (Ioc s t ∩ {y | L < d*Z₁ y}) := by
    rw [above,setIntegral_const,smul_eq_mul,mul_one,measureReal_restrict_apply
      (measurableSet_lt measurable_const (measurable_const.mul hm)),inter_comm]
  change Expected _ (fun y => (d * Z₁ y)^p₁) _
  rw [show (fun y => (d * Z₁ y)^p₁) = (fun y => (d * Z₁ y)^p₁*1) by simp]
  refine power (measurable_const.mul hm) (fun y => (mul_pos hd (hZ y)).le)
    hi (fun _ => zero_le_one) hp hK hp ha ?_ ?_
  · intro L _
    rw [h,neg_zero,Real.rpow_zero,mul_one]
    refine (measureReal_mono inter_subset_left measure_Ioc_lt_top.ne).trans ?_
    rw [Real.volume_real_Ioc]
    exact max_le ht hK
  intro L hL
  have hx := one_pos.trans_le hL
  rw [h,Real.rpow_neg hx.le,← div_eq_mul_inv,le_div_iff₀' (by positivity)]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono (inter_subset_inter_right _ ?_)
    (measure_ne_top_of_subset inter_subset_left measure_Ioc_lt_top.ne)) (by positivity)).trans
    (hh (L^A) (by positivity))
  intro y hy
  exact Real.rpow_lt_rpow hx.le hy (hp.trans ha)

end RightPeak
end FengWangKac.Boltzmann.Continuation.Viscosity
