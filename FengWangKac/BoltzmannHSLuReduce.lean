import FengWangKac.BoltzmannHSLuDeviation

/-! # A countable convergence criterion for empirical probability laws -/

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

def fixedTests : Set (Velocity → ℝ) :=
  range windowTest ∪ range (Function.uncurry localized)

theorem fixedTests_countable : fixedTests.Countable :=
  (countable_range _).union (countable_range _)

theorem fixed_probe (hψ : ψ ∈ fixedTests) : Probe ψ := by
  rcases hψ with ⟨m,rfl⟩|⟨⟨m,n⟩,rfl⟩
  · exact window_probe m
  exact localized_probe m n

theorem variance_nonneg (hz : ProbabilityFamily (family Z s)) (hn : 0 < n)
    (ψ : Velocity → ℝ) (u : ℝ → Velocity → ℝ) : 0 ≤ variance Z u ψ n s :=
  integral_nonneg_of_ae ((hz n hn).1.mono fun _ h => mul_nonneg (sq_nonneg _) h)

theorem variance_compare {q : Velocity → ℝ} (hf : Density (u s))
    (hz : ProbabilityFamily (family Z s)) (hn : 0 < n)
    (hψ : Continuous ψ) (hb : ∀ v, |ψ v| ≤ 1)
    (hc : Probe g) (hd : Probe q)
    (ha : ∀ v, |ψ v - 2 * g v| ≤ ε + 2 * (1-q v))
    (he : 1-(∫ v, q v * u s v) ≤ ε) :
    variance Z u ψ n s ≤ 12 * variance Z u g n s + 12 * variance Z u q n s + 108 * ε^2 := by
  obtain ⟨hp,hm⟩ := hz n hn
  have hi := Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero)
  have h₁ := Empirical.integrable_variance hi hψ hb (∫ v, ψ v * u s v)
  have h₂ := (Empirical.integrable_variance hi hc.smooth.continuous hc.bound
    (∫ v, g v * u s v)).const_mul 12
  have h₃ := (Empirical.integrable_variance hi hd.smooth.continuous hd.bound
    (∫ v, q v * u s v)).const_mul 12
  have h₄ := hi.const_mul (108 * ε^2)
  refine (integral_mono_ae h₁ ((h₂.add'' h₃).add'' h₄) ?_).trans_eq ?_
  · filter_upwards [hp] with V hv
    have ht := fluctuation (sample_error hn ha V) (value_error hf hψ hb hc hd ha) he
    exact (mul_le_mul_of_nonneg_right ht hv).trans_eq (by ring)
  rw [integral_add (h₂.add'' h₃) h₄,integral_add h₂ h₃,integral_const_mul,integral_const_mul,
    integral_const_mul,hm,mul_one]
  rfl

theorem countable_criterion (hf : Density (u s)) (hz : ProbabilityFamily (family Z s))
    (h : ∀ ψ ∈ fixedTests, Tendsto (fun n => variance Z u ψ n s) atTop (𝓝 0)) :
    EmpiricalL2 Z u s := by
  intro ψ hψ hb
  refine tendsto_order.mpr ⟨fun r hr => ?_,fun r hr => ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact hr.trans_le (variance_nonneg hz hn ψ u)
  let ε := √(r/216)
  have hε : 0 < ε := by unfold ε; positivity
  have hk : 108*ε^2 < r := by
    unfold ε
    rw [Real.sq_sqrt (by positivity)]
    linarith
  obtain ⟨m,hm⟩ := ((window_limit hf).eventually (lt_mem_nhds
    (sub_lt_self 1 hε))).exists
  obtain ⟨j,hj⟩ := local_approximation hψ hb m hε
  have h₁ := h (localized m j) (Or.inr ⟨(m,j),rfl⟩)
  have h₂ := h (windowTest m) (Or.inl ⟨m,rfl⟩)
  have hh := (((h₁.const_mul 12).add (h₂.const_mul 12)).add_const (108*ε^2))
  rw [mul_zero,add_zero,zero_add] at hh
  filter_upwards [eventually_gt_atTop 0,hh.eventually (gt_mem_nhds hk)] with n hn hv
  exact (variance_compare hf hz hn hψ hb (localized_probe m j) (window_probe m) hj
    (by linarith)).trans_lt hv

end Action

end Continuation.PairLimit
end FengWangKac.Boltzmann
