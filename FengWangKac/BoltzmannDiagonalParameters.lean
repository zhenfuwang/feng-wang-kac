import FengWangKac.BoltzmannBoundedExcess

/-! # Choice of shell constants solely from the logarithmic and Gaussian bounds -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums

structure DiagonalParameters (c C a L : ℝ) where
  τ : ℝ
  m : ℝ
  M : ℝ
  temperature : 0 < τ
  decay : 1/(2*τ) = a
  positive : 0 < M
  lower : thermalScale τ*m = c
  upper : C ≤ thermalScale τ*M
  gain : gainGrowth L (2*L) ≤ softScale m M
  log : 3*L ≤ softScale m M

theorem diagonal_parameters (hc : 0 < c) (hC : 0 < C) (ha : 0 < a) (hl : 0 ≤ L) :
    Nonempty (DiagonalParameters c C a L) := by
  let τ := 1/(2*a)
  have ht : 0 < τ := by unfold τ; positivity
  have hs := thermalScale_pos ht
  let m := c / thermalScale τ
  have hm : 0 < m := by unfold m; positivity
  let D := 1 + gainGrowth L (2*L) + 3*L
  have hg := gainGrowth_nonneg hl (2*L)
  have hd : 1 ≤ D := by unfold D; linarith
  let M := C / thermalScale τ + D*m
  have hx : D*m ≤ M := le_add_of_nonneg_left (by positivity)
  have hp : 0 < D := one_pos.trans_le hd
  have hM : 0 < M := (mul_pos hp hm).trans_le hx
  have he : D ≤ softScale m M := by
    rw [softScale,le_div_iff₀ (sq_pos_of_pos hm)]
    have h₁ := pow_le_pow_left₀ (mul_pos hp hm).le hx 2
    have h₂ := mul_le_mul_of_nonneg_right (le_self_pow₀ hd (by decide : 2 ≠ 0)) (sq_nonneg m)
    rw [mul_pow] at h₁
    linarith only [h₁,h₂,sq_nonneg M]
  refine ⟨⟨τ,m,M,ht,?_,hM,mul_div_cancel₀ _ hs.ne',?_,?_,?_⟩⟩
  · unfold τ
    field_simp
  · rw [mul_comm,← div_le_iff₀ hs]
    exact le_add_of_nonneg_right (mul_pos hp hm).le
  · exact le_trans (by unfold D; linarith) he
  exact le_trans (by unfold D; linarith) he

theorem DiagonalParameters.density (P : DiagonalParameters c C a L)
    (hf : LogSlice f c C a A L) : ShellDensity f P.τ P.m P.M := by
  refine ⟨hf.density,hf.continuous,P.temperature,P.positive,A,?_⟩
  rw [P.lower,P.decay]
  exact ⟨hf.bounds.lower_pos,hf.bounds.upper_pos.trans_le P.upper,
    hf.bounds.decay,hf.bounds.exponent,hf.bounds.lower,fun v => (hf.bounds.upper v).trans
      (mul_le_mul_of_nonneg_right P.upper (exp_pos _).le)⟩

end FengWangKac.Boltzmann
