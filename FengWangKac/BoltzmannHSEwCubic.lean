import FengWangKac.BoltzmannHSEwSobolev

/-! # Uniform weighted cubic estimate independent of the stopping time -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Fisher.Weighted
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

variable {c C a A L B K M R T r s t d δ ε τ γ l D ν₀ Λ α : ℝ}
variable {c' C' a' A' L' : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n k j : ℕ} {p : Pair} {σ : Direction}

variable {m : ℕ}

def cubicCap (b : Angular) (γ K : ℝ) (m : ℕ) (f : Velocity → ℝ) (T : ℝ) :=
  sobolevFactor^6 * (capacity b γ K m f T / 2 + 8 * Relaxation.moment 2 f)^3

theorem WorkBound.cubic (hw : WorkBound b γ ν₀ K m)
    (hu : LogSolution b γ u τ c C a A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hg : SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hT : τ ≤ T) (ht : t ∈ Icc 0 τ) :
    Expected volume (fun v => weight v^3 * u t v^3) (cubicCap b γ K m (u 0) T) := by
  have hf := hu.slice t ht
  have he := Relaxation.energy_conserved hf hu.initial (LongTime.moments hu hb.folded hγ ht)
  have hc := Weighted.cubic hf
  rw [he] at hc
  refine hc.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ 3) (by positivity))
  · have hi := info_nonneg (u t)
    have hm := Relaxation.moment_nonneg hu.initial.density 2
    positivity
  exact add_le_add (div_le_div_of_nonneg_right (hw.propagate hu hb hγ hg hd hT ht)
    zero_le_two) le_rfl

theorem WorkBound.uniform (hw : WorkBound b γ ν₀ K m)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hg : SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ) (f : Velocity → ℝ) (T : ℝ) :
    ∃ B > (0:ℝ), ∀ ⦃τ c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
      τ ≤ T → u 0 = f → LogSolution b γ u τ c C a A L →
      ∀ t ∈ Icc 0 τ, info (u t) ≤ B ∧
        Expected volume (fun v => weight v^3 * u t v^3) B := by
  refine ⟨1 + |capacity b γ K m f T| + |cubicCap b γ K m f T|,by positivity,?_⟩
  intro τ c C a A L u hτ hi hu t ht
  have hp := hw.propagate hu hb hγ hg hd hτ ht
  have hc := hw.cubic hu hb hγ hg hd hτ ht
  rw [hi] at hp hc
  refine ⟨hp.trans ((le_abs_self _).trans ?_),hc.trans ((le_abs_self _).trans ?_)⟩
  · exact (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (abs_nonneg _))
  exact le_add_of_nonneg_left (by positivity)

end FengWangKac.Boltzmann.Fisher.Weighted
