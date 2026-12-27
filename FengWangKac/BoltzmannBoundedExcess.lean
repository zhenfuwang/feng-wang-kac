import FengWangKac.BoltzmannDiagonalInput

/-! # A frequency-independent production estimate for uniformly bounded excess -/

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

def excessCost (D : ℝ) := (1+3*D) * additiveConstant 1 (exp 1)

theorem excessCost_pos (hD : 0 ≤ D) : 0 < excessCost D :=
  mul_pos (by positivity) (additiveConstant_pos one_pos (exp_pos _).le)

theorem SectorLaw.bounded_excess (hx : SectorLaw S x) (hs : Sector S R)
    (hn : 2 ≤ n) (hw : W.pair.Bounded K) (hf : PositiveDensity f) (hm : Measurable f)
    (hg : TwoGaussians f c C a A) (hD : 0 ≤ D)
    (he : ∀ p, |excess W f p| ≤ D) (k : Fin n) :
    production W x f k ≤ excessCost D * entropyScale x f := by
  have hu : ExpWeight (hf.law : Measure Velocity) (fun _ => 1) 1 (exp 1) :=
    ⟨one_pos,fun _ => zero_le_one,measurable_const,integrable_const _,by simp⟩
  apply hx.additive_production hs hn hw hf hm hg hu (by positivity : 0 < 1+3*D)
  intro v w
  have hh : ∀ v w, |excess W f (v,w)| ≤ D*((1:ℝ)+1) :=
    fun v w => (he _).trans (by linarith)
  exact (centered_additive hf (Expected.const _ 1) hD hh v w).trans (by linarith)

theorem InDiagonal.far_excess (hz : InDiagonal W γ) (h : SoftPart b γ W K)
    (hf : ShellInput W b f a m L) (hr : 0 < ρ) (p : Pair) :
    |excess (W.far ρ) f p| ≤ softScale m L * b.betaTwo * ρ⁻¹ := by
  have hc := mul_nonneg (softScale_nonneg m L) b.second_pos.le
  by_cases he : ∃ σ, W.far ρ (p,σ) ≠ 0
  · obtain ⟨σ,hσ⟩ := he
    have hp := (hz.mono (W.far_le ρ) (p,σ) hσ).1
    exact (hf.excess _ (W.far_le ρ) (h.far ρ).axial p hp).trans
      (mul_le_mul_of_nonneg_left (far_active W (γ := -3) le_rfl hr p hp ⟨σ,hσ⟩) hc)
  push Not at he
  simp only [excess,he,zero_mul,integral_zero,abs_zero]
  exact mul_nonneg hc (inv_nonneg.mpr hr.le)

end FengWangKac.Boltzmann
