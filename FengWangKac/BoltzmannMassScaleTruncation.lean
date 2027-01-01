import FengWangKac.BoltzmannMassScaleLog

/-! # Weak time bounds and divergent normalized truncations -/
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
namespace MorreyTest
open LogPeak
variable {c₁ c₂ d₃ t₁ r₁ N₁ B₁ P₄ Y₂ : ℝ}

theorem of_weak (ha : 0 < A) (hm : Measurable Z₁) (hz : ∀ t, 0 < Z₁ t)
    (he : 0 < ε) (h : TailBound s T (fun t => Z₁ t^A) ε) :
    LogCost s T A Z₁ := by
  have hi := one_pos.trans (increasing_gt ha)
  have hv := measureReal_nonneg (μ := (volume : Measure ℝ)) (s := Ioc s T)
  refine ⟨volume.real (Ioc s T) + increasing A*ε,by positivity,Eventually.frequently ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hh := h.clipped (hm.pow_const A) (fun t => Real.rpow_nonneg (hz t).le _)
    (increasing_gt ha).le n
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact hh.trans (by linarith only [le_mul_of_one_le_right hv hn'])

theorem divergence (h : ¬ LogCost s T A Z₁) :
    Tendsto (fun n : ℕ => (∫ t in Ioc s T, trunc A Z₁ n t)/(n:ℝ)) atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro M
  have hn : ¬ ∃ᶠ n in atTop, (∫ t in Ioc s T, trunc A Z₁ n t) ≤ max 1 M*n :=
    fun h' => h ⟨max 1 M,lt_max_of_lt_left one_pos,h'⟩
  rw [not_frequently] at hn
  filter_upwards [hn,eventually_gt_atTop 0] with n hn' hn₀
  have h₀ : (0:ℝ) < n := by exact_mod_cast hn₀
  exact (le_max_right (1:ℝ) M).trans ((le_div_iff₀ h₀).mpr (le_of_not_ge hn'))

theorem constant (hs : s < T) (hM : 0 < M) (A : ℝ) :
    LogCost s T A (fun _ => M) := by
  have hp := sub_pos.mpr hs
  refine ⟨(T-s)*M^A,by positivity,Eventually.frequently ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  simp only [trunc,setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le hs.le]
  exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hp.le).trans
    (le_mul_of_one_le_right (by positivity) hn')

end MorreyTest
end MassTime
end FengWangKac.Boltzmann.Continuation.Viscosity
