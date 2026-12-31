import FengWangKac.BoltzmannHSLuDense

/-! # Quantitative reduction to the countable class away from infinity -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.PairLimit
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory LongTime Appendix
open Sharp.Sobolev

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {q : ℝ → Velocity → ℝ} {γ' : ℝ}
variable {G J H : Velocity → Velocity} {Gs : ℕ → Velocity → Velocity}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {μ : Measure Ω} {μ' : Measure Ω'}
variable {V W : Ω → Velocity} {Vs Ws : ℕ → Ω → Velocity}
variable {𝒰 : Ultrafilter ℕ}

variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}


open Appendix.Regularized Viscosity
open Partial.Smoothing
variable {P : Scheme b γ f} {Z : ∀ n, ℝ → State n}
variable {J₁ J₂ : Pair → ℝ} {X₁ X₂ : Configuration n → ℝ} {i₁ i₂ : Fin n}

variable {W₀ W' : Rate} {F F' : Event → ℝ} {X₀ : Spin}
variable {V₀ : Event} {M₀ : ℝ≥0∞}


namespace Action

theorem local_approximation (hψ : Continuous ψ) (hb : ∀ v, |ψ v| ≤ 1)
    (m : ℕ) (hε : 0 < ε) :
    ∃ n : ℕ, ∀ v, |ψ v - 2 * localized m n v| ≤ ε + 2*(1-windowTest m v) := by
  let χ := windowTest m
  have hn := window_probe m
  let F := fun v => χ v * ψ v * (1/2:ℝ)
  have hc : Continuous F := (hn.smooth.continuous.mul hψ).mul continuous_const
  have hk : HasCompactSupport F := (hn.compact.mul_right (f' := ψ)).mul_right
  have hu (v) : |F v| ≤ 1/2 := by
    simp only [F,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    exact mul_le_of_le_one_left (by norm_num) (mul_le_one₀ (hn.bound v) (abs_nonneg _) (hb v))
  let d := min (ε/4) (1/2)
  have hd : 0 < d := lt_min (by positivity) (by norm_num)
  obtain ⟨g,hg,hs,ha⟩ := Sharp.Lower.compact_approx hc hk hd
  have hp : Probe g := by
    refine ⟨hg.of_le (WithTop.coe_le_coe.mpr (le_top (a := (2:ENat)))),hs,fun v => ?_⟩
    have ht := abs_sub_le (g v) (F v) 0
    rw [sub_zero,sub_zero,abs_sub_comm (g v)] at ht
    linarith only [ht,hu v,ha v,show d ≤ 1/2 from min_le_right _ _]
  obtain ⟨n,h⟩ := row_uniform hp (show IsCompact (tsupport χ) from hn.compact) hd
  refine ⟨n,fun v => ?_⟩
  have hχ : χ v ∈ Icc (0:ℝ) 1 := window_mem m v
  have hv : 0 ≤ 1-χ v := sub_nonneg.mpr hχ.2
  have hh : |ψ v - 2 * χ v * F v| ≤ 2 * (1-χ v) := by
    rw [show ψ v - 2 * χ v * F v = (1-χ v)*(1+χ v)*ψ v by unfold F; ring,
      abs_mul,abs_mul,abs_of_nonneg hv,abs_of_nonneg (add_nonneg zero_le_one hχ.1)]
    refine (mul_le_of_le_one_right (mul_nonneg hv (add_nonneg zero_le_one hχ.1)) (hb v)).trans ?_
    nlinarith [hχ.2]
  have hj : |2 * χ v * F v - 2 * localized m n v| ≤ ε := by
    by_cases he : χ v = 0
    · change |2 * χ v * F v - 2 * (χ v * _)| ≤ ε
      simp [he,hε.le]
    have hi := (abs_sub_le (F v) (g v) (row n v)).trans
      (add_le_add (ha v) (h v (subset_tsupport χ he)).le)
    change |2 * χ v * F v - 2 * (χ v * _)| ≤ ε
    rw [← mul_assoc 2,← mul_sub,abs_mul,abs_of_nonneg (mul_nonneg zero_le_two hχ.1)]
    have ht : 2 * χ v ≤ 2 := by linarith [hχ.2]
    exact (mul_le_mul ht hi (abs_nonneg _) zero_le_two).trans
      (by linarith only [show d ≤ ε/4 from min_le_left _ _])
  exact (abs_sub_le _ _ _).trans ((add_le_add hh hj).trans_eq (add_comm _ _))

theorem window_limit (hf : Density f) :
    Tendsto (fun m => ∫ v, windowTest m v * f v) atTop (𝓝 1) := by
  rw [← hf.mass]
  refine tendsto_integral_of_dominated_convergence f (fun m =>
    (window_probe m).smooth.continuous.aestronglyMeasurable.mul hf.integrable.1)
    hf.integrable (fun m => ae_of_all _ fun v => ?_) (ae_of_all _ fun v => ?_)
  · rw [norm_mul,Real.norm_of_nonneg (hf.nonneg _)]
    exact mul_le_of_le_one_left (hf.nonneg v) ((window_probe m).bound v)
  apply tendsto_const_nhds.congr'
  filter_upwards [Sharp.First.cutoff_eventually v] with m hm
  rw [windowTest,hm.1,one_mul]

end Action

end Continuation.PairLimit
end FengWangKac.Boltzmann
