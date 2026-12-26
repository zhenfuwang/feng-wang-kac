import FengWangKac.KacEntropyYoungAlgebra
import FengWangKac.KacLocalCost
import FengWangKac.DiagonalEnergy

/-!
# Entropy tests supported away from particle collisions

Multiplication by the squared diagonal cutoff gives admissible tests for
the local entropy law. In the mixed term, differentiating the energy
multiplier gives a radial vector, which is orthogonal to the flux.
-/

noncomputable section
open MeasureTheory Filter Real Set
open scoped InnerProductSpace ContDiff

namespace FengWangKac

variable {N : ℕ} {ψ : ℝ → ℝ}

/-- Truncate an energy multiplier in a neighborhood of the diagonals. -/
def localEntropyWeight (ψ : ℝ → ℝ) (n : ℕ) : Configuration N → ℝ :=
  (ψ ∘ energy) * diagonalCutoff n ^ 2

theorem localEntropyWeight_apply (ψ : ℝ → ℝ) (n : ℕ) (V : Configuration N) :
    localEntropyWeight ψ n V = ψ (energy V) * diagonalCutoff n V ^ 2 := rfl

theorem localEntropyWeight_smooth (hc : ContDiff ℝ ∞ ψ) (n : ℕ) :
    ContDiff ℝ ∞ (localEntropyWeight (N := N) ψ n) := by
  simp only [localEntropyWeight,sq]
  exact (hc.comp contDiff_energy).mul ((diagonalCutoff_smooth n).mul (diagonalCutoff_smooth n))

theorem localEntropyWeight_compact (hk : HasCompactSupport ψ) (n : ℕ) :
    HasCompactSupport (localEntropyWeight (N := N) ψ n) :=
  (hasCompactSupport_comp_energy hk).mul_right

theorem localEntropyWeight_support (ψ : ℝ → ℝ) (n : ℕ) :
    tsupport (localEntropyWeight (N := N) ψ n) ⊆ tsupport (ψ ∘ energy) :=
  tsupport_mul_subset_left (f := ψ ∘ energy) (g := diagonalCutoff n ^ 2)

theorem localEntropyWeight_distinct (ψ : ℝ → ℝ) (n : ℕ) (V : Configuration N)
    (hv : V ∈ tsupport (localEntropyWeight ψ n)) : Function.Injective V := by
  rw [localEntropyWeight,sq] at hv
  exact diagonalCutoff_support_distinct (n := n)
    (tsupport_mul_subset_left (f := diagonalCutoff n) (g := diagonalCutoff n)
    (tsupport_mul_subset_right (f := ψ ∘ energy) (g := diagonalCutoff n * diagonalCutoff n) hv))

theorem localEntropyWeight_range (hb : ∀ x, 0 ≤ x → ψ x ∈ Icc 0 1)
    (n : ℕ) (V : Configuration N) : localEntropyWeight ψ n V ∈ Icc 0 1 := by
  have hw := hb _ ((Nat.cast_nonneg N).trans (energy_ge_count V))
  have h := diagonalCutoff_range n V
  exact ⟨mul_nonneg hw.1 (sq_nonneg _),
    (mul_le_of_le_one_right hw.1 (pow_le_one₀ h.1 h.2)).trans hw.2⟩

theorem localEntropyWeight_ae_eq (ψ : ℝ → ℝ) :
    ∀ᵐ V : Configuration N ∂volume, ∀ᶠ n in atTop, localEntropyWeight ψ n V = ψ (energy V) := by
  filter_upwards [diagonalCutoff_ae_one] with V hv
  filter_upwards [hv] with n hn
  rw [localEntropyWeight_apply,hn,one_pow,mul_one]

namespace KacEntropyYoung

private theorem mixed_pair (hc : Differentiable ℝ ψ) {ρ : Configuration N → ℝ}
    (hd : Differentiable ℝ ρ) (V : Configuration N) (i j : Fin N) (p : Velocity) (x : ℝ) :
    ⟪particleGradient ((ψ ∘ energy) * ρ ^ 2) i V -
      particleGradient ((ψ ∘ energy) * ρ ^ 2) j V,
      x • coulomb (V i - V j) p⟫_ℝ =
    ψ (energy V) * x * (2 * ρ V) *
      ⟪particleGradient ρ i V - particleGradient ρ j V,coulomb (V i - V j) p⟫_ℝ := by
  have hw := hc.comp ((contDiff_energy (N := N)).differentiable (by simp))
  have hs := hd.mul hd
  rw [sq,particleGradient_mul (hw V) (hs V),particleGradient_mul (hw V) (hs V),
    ims_particleGradient_square hd,ims_particleGradient_square hd,
    particleGradient_comp_energy hc,particleGradient_comp_energy hc,add_sub_add_comm,
    ← smul_sub,← smul_sub,← smul_sub,← smul_sub,real_inner_smul_right,inner_add_left,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_left,real_inner_smul_left,
    coulomb_orthogonal]
  simp only [Function.comp_apply]
  ring

/-- Exact flux remainder prior to applying the Young estimate. -/
theorem cost_difference (hc : Differentiable ℝ ψ) (F : Configuration N → ℝ)
    (A : Configuration N → Configuration N) (n : ℕ) (V : Configuration N) :
    localEntropyCost (localEntropyWeight ψ n) F A V / N -
      localEntropyWeight ψ n V * dissipationDensity F A V =
    ψ (energy V) * F V * (2 * diagonalCutoff n V * (log (F V) + 1) *
      mixed V (fun i => particleGradient (diagonalCutoff n) i V) (A V)) / N := by
  have hd : Differentiable ℝ (diagonalCutoff (N := N) n) :=
    (diagonalCutoff_smooth n).differentiable (by simp)
  simp only [localEntropyCost,dissipationDensity,localEntropyWeight,mixed,mixed_pair hc hd,
    ← Finset.mul_sum]
  ring

end KacEntropyYoung
end FengWangKac
