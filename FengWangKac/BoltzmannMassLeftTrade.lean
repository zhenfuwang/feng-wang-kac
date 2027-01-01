import FengWangKac.BoltzmannMassLeftCriterion
import FengWangKac.BoltzmannTraceLocalEquivalence

/-! # Trading a slowly growing constant for a single terminal scale -/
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
namespace Left
open LocalMass.Kato LocalMass.Kato.InteriorTrace
open LocalMass.Kato.InteriorTrace.CriticalBand
variable {c₁ c₂ d₃ t₁ r₁ N₁ B₁ P₄ Y₂ : ℝ}

theorem ratio_light (hB : 1 ≤ B)
    (hr : r ∈ Ioc (0:ℝ) 1)
    (h : K*B^m * r^(j-κ-E*(1+m)) ≤ ε) :
    K*r^(-E)*r^j ≤ ε/(B*r^(-E))^m*r^κ := by
  have h₀ := hr.1
  have h₂ := one_pos.trans_le hB
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg h₀.le κ))
  rw [Real.mul_rpow h₂.le (by positivity),← Real.rpow_mul h₀.le,
    mul_assoc K,← Real.rpow_add h₀,← mul_assoc, mul_right_comm K,
    mul_assoc (K*B^m),← Real.rpow_add h₀,mul_assoc (K*B^m),
    ← Real.rpow_add h₀]
  congr 2
  ring

theorem truncated (hf : Density g) (hk : 0 < κ) (hj : κ < j) (he : 0 ≤ E)
    (hK : 1 ≤ K) (hr : r ∈ Ioc (0:ℝ) 1)
    (h : CapMass.Growth g r (K*r^(-E)) j) :
    Kato.Budget g r κ (CapMass.budget K j κ*r^(-E)) := by
  have h₁ := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr.1 hr.2 (neg_nonpos.mpr he)
  have hh := one_le_mul_of_one_le_of_one_le hK h₁
  intro x
  refine ((h.ball hf hh (hk.trans hj) x).full_cut hf (by linarith) hk hj hr.1 hr.2).le.trans ?_
  unfold CapMass.budget Interior.invCost
  rw [add_mul,one_mul]
  exact add_le_add (le_of_eq (by ring)) h₁

theorem trade_of_growth (hf : Density g) (hk : 0 < κ) (hj : κ < j)
    (he : 0 ≤ E) (hK : 1 ≤ K) (hm : E*(1+m) < j-κ)
    (h : ∃ᶠ r in 𝓝[>] (0:ℝ), CapMass.Growth g r (K*r^(-E)) j) :
    CriticalTrace.Trade g κ 0 m := by
  have hB : 1 ≤ CapMass.budget K j κ :=
    le_add_of_nonneg_left (Interior.invCost_nn (by linarith) hj)
  intro ε hε
  obtain ⟨r,hg,hr,hw⟩ := (h.and_eventually
    ((eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one)).and
      (small_cost (sub_pos.mpr hm) hε (K*(CapMass.budget K j κ)^m)))).exists
  have h₁ := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr.1 hr.2 (neg_nonpos.mpr he)
  refine ⟨r,hr,_,one_le_mul_of_one_le_of_one_le hB h₁,truncated hf hk hj he hK hr hg,?_⟩
  intro x
  rw [pow_zero,one_mul]
  exact ((CapMass.sample_peak hf hr.1 x).trans (hg _ hr.1 le_rfl hr.2)).trans
    (ratio_light hB hr hw)

end Left
end MassTime
end FengWangKac.Boltzmann.Continuation.Viscosity
