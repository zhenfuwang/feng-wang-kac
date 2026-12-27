import FengWangKac.BoltzmannTiltUniformSwitch

/-! # A finite population bound from the lower Gaussian alone -/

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
variable {u₀ : ℝ → Velocity → ℝ} {a₄ a₅ c₄ c₅ L₃ L₄ C₁ C₂ : ℝ}

structure ShortReference (u : ℝ → Velocity → ℝ) (T c A : ℝ) : Prop where
  time : 0 ≤ T
  amplitude : 0 < c
  exponent : 0 < A
  density : ∀ t ∈ Icc (0:ℝ) T, PositiveDensity (u t)
  lower : ∀ t ∈ Icc (0:ℝ) T, ∀ᵐ v ∂volume, bell c A v ≤ u t v

def duration (n : ℕ) (T : ℝ) := min T ((n:ℝ)^((-5:ℝ)/6))

theorem duration_nonneg (n : ℕ) (ht : 0 ≤ T₀) : 0 ≤ duration n T₀ :=
  le_min ht (by positivity)

theorem in_window (ht : t ∈ Icc (0:ℝ) (duration n T₀)) :
    t ∈ Icc (0:ℝ) ((n:ℝ)^((-5:ℝ)/6)) :=
  ⟨ht.1,ht.2.trans (min_le_right _ _)⟩

theorem in_time (ht : t ∈ Icc (0:ℝ) (duration n T₀)) : t ∈ Icc (0:ℝ) T₀ :=
  ⟨ht.1,ht.2.trans (min_le_left _ _)⟩

theorem duration_one (hn : 2 ≤ n) : duration n T₀ ≤ 1 :=
  (min_le_right _ _).trans (rpow_le_one_of_one_le_of_nonpos
    (by exact_mod_cast (show 1 ≤ n by omega) : (1:ℝ) ≤ n) (by norm_num))

def coarsePrice (b : Angular) (c C a A L : ℝ) :=
  (1+1/order a A)*|shortConstant C a L b.betaTwo| +
    |comparisonMoment c C a (order a A)| / order a A

theorem coarsePrice_nonneg (b : Angular) (c C L : ℝ) (ha : 0 < a) (hA : 0 < A) :
    0 ≤ coarsePrice b c C a A L := by
  have hr := order_pos ha hA
  unfold coarsePrice
  positivity

theorem ShortReference.coarse (h : ShortReference u₀ T₀ c₁ A₁)
    (hf : LogSlice f c C a A L) (hn : 2 ≤ n) (hb : b₀.Folded) (hγ : VerySoft γ)
    (ht : t ∈ Icc (0:ℝ) (duration n T₀)) :
    let Y := hf.datum.solution hn hb hγ.nonpos t
    EntropyPair Y (tensorDensity (u₀ t)) ∧ normalizedEntropy Y (tensorDensity (u₀ t)) ≤
      coarsePrice b₀ c₁ C a A₁ L := by
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1,ht.2.trans (duration_one hn)⟩
  have hh := hf.short_noncutoff hn hγ hb ht'
  have hg : GaussianComparison f (u₀ t) c₁ C a A₁ :=
    ⟨hf.density,h.density t (in_time ht),h.amplitude,hf.bounds.upper_pos,hf.bounds.decay,
      h.exponent,ae_of_all _ hf.bounds.upper,h.lower t (in_time ht)⟩
  have hr := order_pos hg.decay h.exponent
  have hj : order a A₁*A₁ ≤ a/2 := by
    linarith only [order_small a h.exponent,mul_pos hr h.exponent]
  obtain ⟨hi,hu⟩ := hg.moment hr.le hj
  have hs := entropy_change_of_reference (show 0 < n by omega) hr hg.source hg.target hi hh.1
  have hp := zero_lt_one.trans_le (renyiMoment_one_le hr hg.source hg.target hi)
  refine ⟨hs.1,hs.2.trans (add_le_add
    (mul_le_mul_of_nonneg_left (hh.2.trans ?_) (by positivity))
    (div_le_div_of_nonneg_right ?_ hr.le))⟩
  · exact (mul_le_mul_of_nonneg_right (le_abs_self _) ht.1).trans
      (mul_le_of_le_one_right (abs_nonneg _) ht'.2)
  exact (log_le_sub_one_of_pos hp).trans ((sub_le_self _ zero_le_one).trans
    (hu.trans (le_abs_self _)))

end Tilt

end Matching

end FengWangKac.Boltzmann
