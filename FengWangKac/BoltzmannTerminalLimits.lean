import FengWangKac.BoltzmannTerminalEndpoint
import FengWangKac.BoltzmannLongMarginal

/-! # Uniform convergence of relative entropy and of fixed marginals on the closed interval -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Terminal
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}

namespace ClosedChaos

def peak (T : ℝ) (P : ℕ → ℝ → ℝ) (n : ℕ) := sSup (P n '' Icc 0 T)

theorem squeeze {P : ℕ → ℝ → ℝ} (hT : 0 ≤ T) (h₀ : ∀ᶠ n in atTop, 0 ≤ P n 0)
    (h : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, P n t ≤ ε) :
    Tendsto (peak T P) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun y hy => ?_,fun y hy => ?_⟩
  · filter_upwards [h₀,h 1 zero_lt_one] with n hn hn'
    refine lt_of_lt_of_le (hy.trans_le hn)
      (le_csSup ?_ (mem_image_of_mem _ (left_mem_Icc.mpr hT)))
    exact ⟨1,by rintro _ ⟨t,ht,rfl⟩; exact hn' t ht⟩
  filter_upwards [h (y/2) (half_pos hy)] with n hn
  refine lt_of_le_of_lt (csSup_le (Set.Nonempty.image _ (nonempty_Icc.mpr hT)) ?_) (half_lt_self hy)
  rintro _ ⟨t,ht,rfl⟩
  exact hn t ht

theorem entropy (h : ClosedChaos Z u T) (hT : 0 ≤ T) :
    Tendsto (peak T (entropyAt Z u)) atTop (𝓝 0) := by
  refine squeeze hT ?_ (fun ε hε => (h.small ε hε).mono fun _ hn => hn.pointwise)
  filter_upwards [h.small 1 one_pos] with n hn
  exact (hn.finite 0 (left_mem_Icc.mpr hT)).entropy_nonneg

theorem marginal (h : ClosedChaos Z u T) (hT : 0 ≤ T) {j : ℕ} (hj : 0 < j) :
    Tendsto (peak T (marginalDistance Z u j)) atTop (𝓝 0) := by
  refine squeeze hT ?_ ?_
  · filter_upwards [eventually_ge_atTop j] with n hn
    rw [marginalDistance,dif_pos hn]
    exact integral_nonneg fun _ => abs_nonneg _
  intro ε hε
  have hp : 0 < 2*(j:ℝ) := by positivity
  filter_upwards [eventually_ge_atTop j,h.small (ε^2/(2*j)) (by positivity)] with n hn he t ht
  rw [marginalDistance,dif_pos hn]
  refine (he.marginals hj hn t ht).2.trans_eq ?_
  rw [mul_div_cancel₀ _ hp.ne',sqrt_sq hε.le]

end ClosedChaos

end Continuation.Terminal
end FengWangKac.Boltzmann
