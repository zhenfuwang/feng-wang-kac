import FengWangKac.BoltzmannTiltUniformPrice

/-! # Uniform matching bound with a regularized binary likelihood at each population -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Matching

variable {n : ℕ} {i j k l : Fin n}
variable {I J : Finset (Fin n)} {M M' : Finset (Fin n × Fin n)} {e e' : Fin n × Fin n}
variable {w v : Fin n × Fin n → ℝ} {p q r s t a b c C R D K L B : ℝ}
open Finset
variable {N m h₀ : ℕ} {u f g : Velocity → ℝ} {T H P Q : Pair → ℝ}
variable {X Y : Configuration n} {x y z : Velocity} {μ : Measure Velocity}
variable {M₀ d δ a₀ A τ ε B₀ : ℝ}
open Sums Sharp.Rosenthal
variable {M d₀ B₁ θ : ℝ} {F G : Configuration n → ℝ}

namespace Tilt
open Uniformization
variable {W W' W₀ : Rate} {γ ν₀ L₀ L₁ L₂ R₀ C₀ A₀ T₀ : ℝ} {β : ℝ → ℝ}
variable {V : Configuration n} {S : Set (Configuration n)}
variable {p₀ : Pair} {σ ω : Direction} {x₀ : State n}
variable {p₁ p₂ : Pair} {v₀ v₁ v₂ w₀ w₁ w₂ : Velocity} {b₀ : Angular}
variable {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ d₁ d₂ d₃ : ℝ}
open scoped InnerProductSpace NNReal
variable {φ ψ : ℝ → Configuration n → ℝ} {z₀ : State n} {Φ Ψ : Configuration n → ℝ}

structure Trial (n : ℕ) (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (Q : Pair → ℝ)
    (a₀ C₀ a L B L₁ B₁ : ℝ) : Prop where
  geometry : Controlled Q (logRadius a₀ n) L₁ B₁
  gaussian : ∀ v, partner f Q v * f v ≤ bell C₀ a v
  motion : ∃ C : ℝ, PowerBound n C 196 ∧ SmallMotion Q C
  clock : ∃ ε K : ℝ, ε ≤ scalePow n (-185) ∧ PowerBound n K 2 ∧
    CutControl b γ f Q L (logRadius a₀ n) B ε K

theorem Trial.law (h : Trial n b₀ γ f Q a₀ C₀ a L B L₁ B₁) : Law f Q := by
  obtain ⟨_,_,_,_,hc⟩ := h.clock
  exact hc.law

theorem Trial.mixture_entropy (h : Trial n b₀ γ f Q a₀ C₀ a L B L₁ B₁)
    (hn : 2 ≤ n) (hγ : VerySoft γ) (hb : b₀.Folded) (hf : LogSlice f c C₀ a A L₀)
    (hr : 0 < a₀) (hB : 0 ≤ B) (hP : 0 ≤ B₀)
    (hj : CenteredPrice b₀ γ c C₀ a L₀ (tailLevel C₀ a) B₀)
    (hu : Regime n b₀ B₀ L₀ C₀ a (logRadius a₀ n) L B B₁)
    (ht : t ∈ Icc (0:ℝ) ((n:ℝ)^((-5:ℝ)/6))) :
    let Y := hf.datum.solution hn hb hγ.nonpos t
    let g := mixture f Q (speed n L*t)
    EntropyPair Y (tensorDensity g) ∧ normalizedEntropy Y (tensorDensity g) ≤
      mixtureConstant c C₀ a A a₀ L₁ * shortFactor n := by
  obtain ⟨ε,K,he,hk,hc⟩ := h.clock
  obtain ⟨C,hd,hm⟩ := h.motion
  have hv := hu.large.power_time ht
  have hw := hu.clock_window hv
  have ht' := hw.mem (Set.right_mem_Icc.mpr ht.1)
  have hg := h.law.upper_mixture hf.bounds ht' h.gaussian
  have hτ := ((hu.clock hv).mono hu.large (by norm_num : (-799:ℝ) ≤ -796)).le
  have hh := hc.mixture_bound hn hγ hb hf h.gaussian hP hj hd.nonneg hm h.geometry hw
    (hv.at_most_one hu.large (by norm_num)) (hu.clock_tail hv) hu.radius
    (scalePow_pos n 192) hB (hu.initial hv) hτ hu.large.budget_one
    (scalePow_mono hu.large.one (by norm_num : (-796:ℝ) ≤ -185)) he hu.budget
  exact ⟨hh.1,hh.2.trans (hu.price hv hk hd hr hg L₁)⟩

end Tilt

end Matching

end FengWangKac.Boltzmann
