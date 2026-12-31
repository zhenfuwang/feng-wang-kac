import FengWangKac.BoltzmannRightCostGlobal
import FengWangKac.BoltzmannRightCostBill

/-! # Dissipation must accumulate on arbitrarily short right intervals at every singular time -/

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

open WeightedPotentials

theorem right_bound_of_cost (S : Scheme b γ f) (φ : ℕ → ℕ) (hn : 0 < ν₀)
    (he : -2 < γ+2*ν₀) (ha : (-2-γ-ν₀)/ν₀ < α) (hT : s < T) (hB : 0 < B)
    (h : ∀ d ∈ Ioc (0:ℝ) (T-s),
      (∫ t in Ioc s (s+d), (S.limitCost φ t).toReal) ≤ B*d^α) :
    RightBound S φ s ν₀ := by
  have ha' : (-2-γ-ν₀)/ν₀ < 1 := (div_lt_one hn).mpr (by linarith only [he])
  have hi := (S.time_budget φ).integrable
  refine ⟨min α 1,lt_min ha ha',min T (s+1),lt_min hT (lt_add_one _),
    B+2,by positivity,?_,fun t => zero_le_one.trans (bill_ge S φ t),?_⟩
  · exact (integrableOn_const measure_Ioc_lt_top.ne).add hi.integrableOn
  intro d hd
  have hd' := hd.1
  have hu : d ≤ 1 := by linarith only [hd.2,min_le_right T (s+1)]
  have h₁ := h d ⟨hd',by linarith only [hd.2,min_le_left T (s+1)]⟩
  have h₂ := Real.rpow_le_rpow_of_exponent_ge hd' hu (min_le_left α 1)
  have h₃ := Real.rpow_le_rpow_of_exponent_ge hd' hu (min_le_right α 1)
  rw [Real.rpow_one] at h₃
  have hci : Integrable (fun _ => (2:ℝ)) (volume.restrict (Ioc s (s+d))) :=
    integrableOn_const measure_Ioc_lt_top.ne
  unfold WeightedPotentials.bill
  rw [integral_add hci (hi.integrableOn (s := Ioc s (s+d))),
    setIntegral_const,Real.volume_real_Ioc_of_le (le_add_of_nonneg_right hd'.le),
    add_sub_cancel_left,smul_eq_mul,add_mul,add_comm]
  exact add_le_add (h₁.trans (mul_le_mul_of_nonneg_left h₂ hB.le))
    (by rw [mul_comm d]; exact mul_le_mul_of_nonneg_left h₃ (by norm_num))

theorem burst (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (he : -2 < γ+2*ν₀) (hs : s ∈ singular u)
    (ha : (-2-γ-ν₀)/ν₀ < α) (hT : s < T) (hB : 0 < B) :
    ∃ d ∈ Ioc (0:ℝ) (T-s),
      B*d^α < ∫ t in Ioc s (s+d), (S.limitCost φ t).toReal := by
  by_contra! h
  have hh := right_bound_of_cost S φ hb.exponent.1 he ha hT hB h
  exact ((test_at hl hb hc he hs.1).mp (of_right_bound hl hb hc hs.1.le hh)).2 hs

end RightCost
end FengWangKac.Boltzmann.Continuation.Viscosity
