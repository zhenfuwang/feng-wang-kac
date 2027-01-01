import FengWangKac.BoltzmannDelayedScaling

/-! # A logarithmic growth test with a varying spatial scale -/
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
open Continuation.PairLimit
namespace Delayed
variable {G₀ : Velocity → Velocity} {P₃ Q₃ Y₀ A₃ α₃ σ₀ : ℝ}
open Sharp.Sobolev
open TopologicalSpace

open Continuation.PairLimit Continuation.Partial
open Real
variable {J₂ A₂ H₂ C₀ L₂ G₂ δ₁ δ₂ : ℝ}
variable {Y₂ P₂ R₂ : ℕ → ℝ}

/-- On each time interval the velocity cutoff follows the natural scaling. -/
def Budget (b : Angular) (γ A : ℝ) (u : ℝ → Velocity → ℝ)
    (s H c M α : ℝ) : Prop :=
  ∀ n : ℕ, (∑ i ∈ Finset.range n, bill b γ u s (lag H) (scale H A c) i) ≤
    M + α*(n*log 2)

theorem Necessary.slope (hn : Necessary b γ A u s H) (hH : 0 < H)
    (ha : 0 < A) (he : γ+2 = -A) :
    ∃ η > (0:ℝ), ∀ α < 2/A, ∀ c > (0:ℝ), ∀ M : ℝ, Budget b γ A u s H c M α →
      η * ((2:ℝ)^(2/A-α)-1) < exp M * c^(γ+4) := by
  obtain ⟨ε,hε,hh⟩ := hn.moving hH
  refine ⟨ε/H^(2/A),by positivity,fun α hα c hc M h => ?_⟩
  have h₁ : 0 < (2:ℝ)^(2/A-α)-1 :=
    sub_pos.mpr (Real.one_lt_rpow (by norm_num) (sub_pos.mpr hα))
  obtain ⟨n,hn'⟩ := (hh α hα.le (exp M * H^α) (by positivity) _ (scale_pos hH hc A)
    fun n => (moving_iff hH n).mp (h n)).exists
  have hx := mul_lt_mul_of_pos_left hn' h₁
  rw [mul_left_comm _ (exp M*_),scale_cost hH hc ha he] at hx
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity : 0 < H^(2/A)),mul_comm ε]
  refine hx.trans_le ?_
  calc
    _ ≤ exp M * H^α * (c^(γ+4) * H^(2/A-α)) := by
      have ht := lag_pos hH n
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (sub_le_self _ (Real.rpow_nonneg ht.le _)) (by positivity)) (by positivity)
    _ = exp M * c^(γ+4) * H^(2/A) := by
      rw [mul_mul_mul_comm,← Real.rpow_add hH,add_sub_cancel]

end Delayed
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
