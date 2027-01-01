import FengWangKac.BoltzmannPhysicalPeakBound

/-! # Stability of the all-center potential under weighted uniform approximation -/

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

theorem increment (hγ : VerySoft (-α)) (hM : 0 ≤ M) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hf : Measurable f) (hg : Measurable g)
    (hs : Size (i+4) M f) (ht : Size (i+4) K g) (hh : Size (i+4) B (f-g)) :
    peak i α f ≤ peak i α g + B*Decay.mass 4 (-α) := by
  refine ciSup_le fun v => ?_
  refine le_trans ?_ (add_le_add (value_le hγ hK hg ht v) le_rfl)
  rw [← sub_le_iff_le_add',value,value,← integral_sub
    ((integrable_norm_iff (potential_meas _ hf v α).aestronglyMeasurable).mp
      (estimate hγ hM hf hs v).integrable)
    ((integrable_norm_iff (potential_meas _ hg v α).aestronglyMeasurable).mp
      (estimate hγ hK hg ht v).integrable)]
  have he : ∀ w, potential i f v α w - potential i g v α w =
      potential i (f-g) v α w := by
    intro w
    simp only [Nested.Endpoint.Polynomial.potential,Pi.sub_apply,mul_sub,sub_mul]
  simp_rw [he]
  exact (le_abs_self _).trans ((norm_integral_le_integral_norm _).trans
    (estimate hγ hB (hf.sub hg) hh v).le)

theorem stable (hγ : VerySoft (-α)) (hU : Uniform E₀ u) (hv : Spacetime.Lipschitz E₀ u)
    (hm : ∀ t ∈ E₀, Measurable (u t)) (i : ℕ) :
    ContinuousOn (fun t => peak i α (u t)) E₀ := by
  obtain ⟨K,hK,hk⟩ := hU (i+4) 0
  obtain ⟨M,hM,hb⟩ := hv (i+4) 0
  have he (s) (hs : s ∈ E₀) (t) (ht : t ∈ E₀) :
      peak i α (u t) ≤ peak i α (u s)+M*|t-s| * Decay.mass 4 (-α) :=
    increment hγ hK hK (by positivity) (hm _ ht) (hm _ hs) (hk _ ht).size
      (hk _ hs).size (hb _ hs _ ht).size
  have ha := Decay.mass_nonneg 4 (-α)
  apply LipschitzOnWith.continuousOn (K := ⟨M*Decay.mass 4 (-α),by positivity⟩)
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  rw [Real.dist_eq,Real.dist_eq]
  have h₁ := he s hs t ht
  rw [abs_sub_comm t s] at h₁
  change |peak i α (u s)-peak i α (u t)| ≤ M*Decay.mass 4 (-α)* |s-t|
  exact abs_le.mpr ⟨by linarith only [h₁],by linarith only [he t ht s hs]⟩

end SharpPeak.Physical
end FengWangKac.Boltzmann.Continuation.Partial
