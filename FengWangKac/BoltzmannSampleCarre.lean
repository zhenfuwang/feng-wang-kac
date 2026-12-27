import FengWangKac.BoltzmannSectorObservable

/-! # From two-velocity square bounds to the normalized particle estimate -/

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
variable {g : Velocity → ℝ} {v w ξ η : Velocity}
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
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}
variable {Φ Ψ : Configuration n → ℝ} {U₀ D₀ M₀ R₀ K₁ K₂ : ℝ}
variable {χ ψ₀ : Pair → ℝ} {e₀ : ℝ} {ζ₀ : Direction → ℝ}

def pairDelta (g : Velocity → ℝ) (p : Pair) (σ : Direction) :=
  pairSum g (outgoing p σ) - pairSum g p

theorem pairDelta_log (hf : PositiveDensity f) (p : Pair) (σ : Direction) :
    pairDelta (logDensity f) p σ = logIncrement f p σ := by
  rw [pairDelta,logIncrement,gainRatio,Real.log_div (product_pos hf _).ne'
    (product_pos hf _).ne']
  simp only [after,before,product,pairSum,logDensity,Real.log_mul (hf.pos _).ne' (hf.pos _).ne']

theorem carre_step_sum (W : Rate) (hij : i ≠ j) (g : Velocity → ℝ) (V : Configuration n) :
    carreStep W i j (sampleSum g) V = ∫ σ, W (extract i j V,σ) *
      pairDelta g (extract i j V) σ ^ 2 ∂surface := by
  apply integral_congr_ae
  filter_upwards with σ
  simp only [sampleSum,sum_collide g hij,decompose_sum g hij,pairDelta,pairSum,extract]
  ring

theorem carre_sum (hn : 2 ≤ n) (V : Configuration n)
    (hp : ∀ p, (∫ σ, W (p,σ) * pairDelta g p σ ^ 2 ∂surface) ≤
      D * (h p.1 + h p.2)) :
    carreMean W (sampleSum g) V ≤ D * sampleMean h V := by
  rw [carreMean,← normalized_projection hn h V,mul_left_comm,pairs_mul _ D]
  refine mul_le_mul_of_nonneg_left (pairs_mono (fun i j hij => ?_)) (normalization_pos hn).le
  rw [carre_step_sum W hij.ne]
  exact hp (extract i j V)

theorem LogSlice.carre_log (hf : LogSlice f c C a A L)
    (hn : 2 ≤ n) (hγ : VerySoft γ) (hb : b.Folded) (hw : ∀ z, W z ≤ full b γ z)
    (V : Configuration n) :
    carreMean W (sampleSum (logDensity f)) V ≤
      36*L^2*b.betaTwo * sampleMean (softMoment γ) V := by
  apply carre_sum hn V
  intro p
  simp only [pairDelta_log hf.density]
  exact hf.log_square_moment hγ hb hw p

theorem carre_moment (hn : 2 ≤ n) (hγ : VerySoft γ) (hb : b.Folded)
    (hw : ∀ z, W z ≤ full b γ z) (V : Configuration n) :
    carreMean W (sampleSum (softMoment γ)) V ≤
      2048*b.betaTwo * sampleMean (softMoment γ) V :=
  carre_sum hn V (momentJump_square hγ hb hw)

end FengWangKac.Boltzmann
