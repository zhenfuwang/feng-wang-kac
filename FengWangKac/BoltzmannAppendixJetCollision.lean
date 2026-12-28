import FengWangKac.BoltzmannAppendixJetFlux

/-! # A bilinear collision estimate independent of the derivative and tail scales -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}

variable [IsFiniteMeasure ρ]

theorem guard_trilinear (hγ : VerySoft γ) (hp : MaxwellBounds a Λ)
    (hf : Guard n f K L R) (hg : Guard n g M L R) (hl : 1 ≤ L)
    (hi : I.length + n ≤ 3) :
    Guard n (trilinear ρ γ (partialD I (thermal a 0)) f g)
      (3^n * fluxPrice ρ γ a Λ * K * M) L R := by
  have h₀ := zero_le_one.trans hl
  have hc := fluxPrice_nonneg ρ γ a hp.base.pos.le
  induction n generalizing I f g K M with
  | zero =>
    rw [pow_zero,one_mul]
    exact cap_trilinear hγ (hp I (by omega)) hf.cap hg.cap
  | succ n ih =>
    have hk := hf.cap.nonneg
    have hm := hg.cap.nonneg
    let U := 3*(K*L)+3*(M*L)
    have hf' : FirstBound f U := by
      apply hf.firstBound
      · unfold U
        nlinarith only [le_mul_of_one_le_right hk hl,hk,mul_nonneg hm h₀]
      exact le_add_of_nonneg_right (by positivity)
    have hg' : FirstBound g U := by
      apply hg.firstBound
      · unfold U
        nlinarith only [le_mul_of_one_le_right hm hl,hm,mul_nonneg hk h₀]
      exact le_add_of_nonneg_left (by positivity)
    have hm' := hp I (by omega)
    refine ⟨(cap_trilinear hγ hm' hf.cap hg.cap).mono ?_,
      fun v => (trilinear_derivative (ρ := ρ) hγ hm' hf' hg' v).2.differentiableAt,
      fun i => ?_⟩
    · gcongr
      exact le_mul_of_one_le_left hc (one_le_pow₀ (by norm_num))
    rw [trilinear_direction (ρ := ρ) (i := i) hγ hm' hf' hg' (hp (i::I) (by simp; omega))]
    have h₁ := ih (I := i::I) hf.truncate hg.truncate (by simp; omega)
    have h₂ := ih (I := I) (hf.direction i) hg.truncate (by omega)
    have h₃ := ih (I := I) hf.truncate (hg.direction i) (by omega)
    refine ((h₁.add h₂).add h₃).mono h₀ ?_
    let Y := 3^n * fluxPrice ρ γ a Λ * K * M
    have hy : 0 ≤ Y := by unfold Y; positivity
    rw [pow_succ]
    unfold Y at *
    linarith only [le_mul_of_one_le_right hy hl]

/-- Bilinear form for the quotient by the normalized Maxwellian. -/
def rhs (ρ : Measure ℝ) (γ a : ℝ) (f g : Velocity → ℝ) :=
  trilinear ρ γ (thermal a 0) f g

def price (ρ : Measure ℝ) (γ a Λ : ℝ) := 1 + 3^2 * fluxPrice ρ γ a Λ

theorem price_one (ρ : Measure ℝ) (γ a : ℝ) (hp : 0 ≤ Λ) : 1 ≤ price ρ γ a Λ :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) (fluxPrice_nonneg _ _ _ hp))

theorem guard_rhs (hγ : VerySoft γ) (hp : MaxwellBounds a Λ)
    (hf : Guard 2 f K L R) (hg : Guard 2 g M L R) (hl : 1 ≤ L) :
    Guard 2 (rhs ρ γ a f g) (price ρ γ a Λ * K * M) L R := by
  refine (guard_trilinear (ρ := ρ) (I := []) hγ hp hf hg hl (by simp)).mono
    (zero_le_one.trans hl) ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one) hf.cap.nonneg) hg.cap.nonneg

end Regularized
end Appendix

end FengWangKac.Boltzmann
