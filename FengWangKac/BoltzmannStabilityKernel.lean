import FengWangKac.BoltzmannAppendixMixed
import FengWangKac.BoltzmannContinuationLoss

/-! # A uniform loss kernel and an integrable remainder for the exponent perturbation -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}
variable {u q : ℝ → Velocity → ℝ} {h : Velocity → ℝ}
variable {x y p : Velocity} {L' C' A' a' c' K' α θ Λ U : ℝ}
variable {seq seq' : ℕ → Velocity → ℝ} {H : ℝ → ℝ} {times : ℕ → ℝ}
variable {n k j : ℕ} {p₀ p₁ p₂ : Pair} {σ : Direction} {W : Rate} {e : Direction}
variable {X Y x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ s₀ s₁ m q₀ a₀ b₀ d₀ : ℝ} {x₃ : Spin}
variable {F G : Pair → ℝ} {H₀ : Event → ℝ} {S : Set Velocity} {μ : Measure Velocity}
variable {t ρ η κ μ₀ χ ζ τ₀ θ₀ θ₁ a₁ δ₀ δ₁ e₀ e₁ : ℝ}
namespace Stability

variable {γ₀ γ₁ γ₂ : ℝ}

theorem local_le (hγ : VerySoft γ) (h₀ : γ₀ ≤ γ) (z : Velocity) :
    localPower γ z ≤ localPower γ₀ z := by
  by_cases h : ‖z‖ ∈ Iio (1:ℝ)
  · simp only [localPower,indicator_of_mem h]
    rcases eq_or_lt_of_le (norm_nonneg z) with hz|hz
    · have ha : γ ≠ 0 := by linarith [hγ.2]
      have hb : γ₀ ≠ 0 := by linarith [hγ.2]
      rw [← hz,Real.zero_rpow ha,Real.zero_rpow hb]
    exact Real.rpow_le_rpow_of_exponent_ge hz (le_of_lt h) h₀
  simp [localPower,h]

theorem price_le (hγ : VerySoft γ) (hγ₀ : VerySoft γ₀) (h₀ : γ₀ ≤ γ)
    (hM : 0 ≤ M) (b : Angular) : mixedPrice b γ M ≤ mixedPrice b γ₀ M := by
  have hc := integral_mono hγ.localPower_integrable hγ₀.localPower_integrable
    (local_le hγ h₀)
  have hp := b.second_pos
  unfold mixedPrice weightPrice momentCost
  gcongr

def surplus (γ₀ N : ℝ) (z : Velocity) := max (localPower γ₀ z - N) 0

theorem surplus_nonneg (γ₀ N : ℝ) (z : Velocity) : 0 ≤ surplus γ₀ N z :=
  le_max_right _ _

theorem surplus_bound (γ₀ : ℝ) (hN : 0 ≤ K) (z : Velocity) :
    ‖surplus γ₀ K z‖ ≤ localPower γ₀ z := by
  rw [Real.norm_eq_abs,abs_of_nonneg (surplus_nonneg _ _ _)]
  exact max_le (sub_le_self _ hN) (localPower_nonneg _ _)

theorem surplus_meas (γ₀ K : ℝ) : Measurable (surplus γ₀ K) := by
  have hm : Measurable (localPower γ₀) :=
    ((measurable_id.pow_const γ₀).indicator measurableSet_Iio).comp measurable_norm
  exact (hm.sub_const K).max measurable_const

theorem small_surplus (hγ₀ : VerySoft γ₀) (hδ : 0 < δ) :
    ∃ N > 0, Expected volume (surplus γ₀ N) δ := by
  have ht : Tendsto (fun n : ℕ => ∫ z, surplus γ₀ n z) atTop (𝓝 0) := by
    rw [← integral_zero (μ := (volume : Measure Velocity)) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence (localPower γ₀)
      (fun n => (surplus_meas _ _).aestronglyMeasurable)
      hγ₀.localPower_integrable (fun n => ae_of_all _ (surplus_bound _ (Nat.cast_nonneg n)))
      (ae_of_all _ fun z => ?_)
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (localPower γ₀ z))]
      with n hn
    exact (max_eq_right (sub_nonpos.mpr hn)).symm
  obtain ⟨n,hn,hs⟩ := ((eventually_gt_atTop (0:ℕ)).and (ht.eventually (ge_mem_nhds hδ))).exists
  refine ⟨n, by exact_mod_cast hn, ?_, hs⟩
  exact hγ₀.localPower_integrable.mono' (surplus_meas _ _).aestronglyMeasurable
    (ae_of_all _ (surplus_bound _ (Nat.cast_nonneg n)))

end Stability
end Continuation
end FengWangKac.Boltzmann
