import FengWangKac.BoltzmannTiltCoarse
import FengWangKac.BoltzmannFiniteRate

/-! # Extending a uniform estimate at large population to every particle number -/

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

theorem factor_lower (hn : 2 ≤ n) (hN : n ≤ N) :
    1 ≤ N * shortFactor n := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hu := population_le (show 1 ≤ n by omega)
  have he := mul_le_mul (show (n:ℝ) ≤ N by exact_mod_cast hN) hu
    (inv_pos.mpr hp).le (by positivity)
  rwa [mul_inv_cancel₀ hp.ne'] at he

theorem ShortReference.complete (h : ShortReference u₀ T₀ c₁ A₁)
    (hf : LogSlice f c C a A L) (hb : b₀.Folded) (hγ : VerySoft γ)
    (he : ∀ᶠ n : ℕ in atTop, ∀ hn : 2 ≤ n, ∀ t ∈ Icc (0:ℝ) (duration n T₀),
      let Y := hf.datum.solution hn hb hγ.nonpos t
      EntropyPair Y (tensorDensity (u₀ t)) ∧ normalizedEntropy Y (tensorDensity (u₀ t)) ≤
        M * shortFactor n) :
    ∃ B > 0, ∀ {n : ℕ} (hn : 2 ≤ n),
      FiniteRate (fun t => hf.datum.solution hn hb hγ.nonpos t) u₀ (duration n T₀)
        (B * shortFactor n) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  let U := coarsePrice b₀ c₁ C a A₁ L
  have hu : 0 ≤ U := coarsePrice_nonneg _ _ _ _ hf.bounds.decay h.exponent
  let B := 1+|M|+U*N
  have hp : 0 < B := by unfold B; positivity
  refine ⟨B,hp,?_⟩
  intro n hn
  have hf' := shortFactor_pos (show 1 ≤ n by omega)
  refine finite_rate (duration_nonneg n h.time)
    (fun _ ht => (hf.datum.law hn hb hγ.nonpos ht.1).symmetric)
    (fun t ht => h.density t (in_time ht)) ?_
  intro t ht
  rcases le_total N n with hi | hi
  · have hh := hN n hi hn t ht
    have hh' : M ≤ B := by
      unfold B
      linarith only [le_abs_self M,mul_nonneg hu (Nat.cast_nonneg (α := ℝ) N)]
    exact ⟨hh.1,hh.2.trans (mul_le_mul_of_nonneg_right hh' hf'.le)⟩
  have hh := h.coarse hf hn hb hγ ht
  have hh' : U*N ≤ B := le_add_of_nonneg_left (by positivity)
  refine ⟨hh.1,hh.2.trans ?_⟩
  have hv := mul_le_mul_of_nonneg_left (factor_lower hn hi) hu
  rw [mul_one,← mul_assoc] at hv
  exact hv.trans (mul_le_mul_of_nonneg_right hh' hf'.le)

end Tilt

end Matching

end FengWangKac.Boltzmann
