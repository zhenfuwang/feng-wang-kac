import FengWangKac.BoltzmannPhysicalPeakDifference

/-! # Continuity of the exact weighted potential on the open regular set -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
namespace SharpPeak.Physical
open Fisher.LocalCap Nested.Endpoint.Polynomial
open Viscosity
variable {I J W E U₀ H₀ D₀ R₀ t t₀ t₁ α₀ p₀ q₀ γ₃ Λ : ℝ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f} {i m₀ : ℕ}
open Peaks Smoothing
open Appendix.Regularized hiding height
variable {F B₀ : ℝ → ℝ}
open Appendix.ClassicalUpgrade Appendix.ClassicalUpgrade.HigherOrder
open Appendix.ClassicalUpgrade.HigherOrder.Spacetime
variable {Z₀ Z₁ : ℝ → ℝ} {E₀ : Set ℝ} {a₀ a₁ a₂ d₁ V₀ A₀ : ℝ}
variable {ξ : Velocity} {m₁ : ℕ}

theorem soft_order (H : Law γ ν₀ σ k) : VerySoft (-(2+ν₀)) :=
  ⟨by linarith [H.small],by linarith [H.angle]⟩

def coeff (S : Scheme b γ f) (φ : ℕ → ℕ) (i : ℕ) (α t : ℝ) :=
  peak i α (version S φ t)

theorem nonnegative (hf : PositiveDensity f) (i : ℕ) (α : ℝ) :
    0 ≤ peak i α f := by
  by_cases h : BddAbove (Set.range (value i α f))
  · refine le_trans ?_ (le_ciSup h (0:Velocity))
    exact integral_nonneg fun w => mul_nonneg
      (mul_nonneg (pow_nonneg (bracket_pos w).le i) (hf.pos w).le)
      (Real.rpow_nonneg (norm_nonneg _) _)
  rw [peak,Real.iSup_of_not_bddAbove h]

theorem chart (H : Law γ ν₀ σ k) (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (ht : t ∈ smoothTimes u) :
    ∃ a b, t ∈ Ioo a b ∧ Ioo a b ⊆ smoothTimes u ∧
      Stable (Ioo a b) (version S φ) := by
  obtain ⟨a,b,ht,h₀,he,hr⟩ := FullRange.chart H.small hb hl ht
  have hi : Ioo a b ⊆ Ioc 0 b := fun _ h => ⟨h₀.trans h.1,h.2.le⟩
  exact ⟨a,b,ht,Ioo_subset_Icc_self.trans he,
    ((hr.restrict Ioo_subset_Icc_self).order hi isOpen_Ioo (convex_Ioo _ _) hl 0).stable⟩

theorem continuous (H : Law γ ν₀ σ k) (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D) (i : ℕ) :
    ContinuousOn (coeff S φ i (2+ν₀)) (smoothTimes u) := by
  intro t ht
  obtain ⟨a,b,ht',he,hr⟩ := chart H hl hb ht
  have hm (s) (hs : s ∈ Ioo a b) : Measurable (version S φ s) :=
    ((version_limit hl).density _ (show 0 < s from (he hs).1).le).measurable
  have hh := stable (soft_order H) hr.estimates hr.variation hm i
  exact (hh.continuousAt (isOpen_Ioo.mem_nhds ht')).continuousWithinAt

end SharpPeak.Physical
end FengWangKac.Boltzmann.Continuation.Partial
