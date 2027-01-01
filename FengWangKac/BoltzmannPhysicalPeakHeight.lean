import FengWangKac.BoltzmannPhysicalPeakRegular
import FengWangKac.BoltzmannFrequentWindowGlobal

/-! # Continuity of the height and its powers on the regular set -/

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

theorem height_lipschitz (hs : Stable E₀ u) :
    ∃ M ≥ (0:ℝ), ∀ t ∈ E₀, ∀ s ∈ E₀, height (u t)-height (u s) ≤ M*|t-s| := by
  obtain ⟨K,_,hk⟩ := hs.estimates 0 0
  obtain ⟨M,hM,hm⟩ := hs.variation 0 0
  refine ⟨M,hM,fun t ht s hs => sub_le_iff_le_add.mpr (ciSup_le fun v => ?_)⟩
  have he : u s v ≤ height (u s) := le_ciSup (f := u s) ⟨K,by
    rintro _ ⟨w,rfl⟩
    exact (le_abs_self _).trans ((hk s hs).size.bound w)⟩ v
  have hv : |u t v-u s v| ≤ M*|t-s| := (hm s hs t ht).size.bound v
  exact (sub_le_iff_le_add.mp ((le_abs_self _).trans hv)).trans (add_le_add le_rfl he)

theorem height_cont (hs : Stable E₀ u) : ContinuousOn (fun t => height (u t)) E₀ := by
  obtain ⟨M,hM,hm⟩ := height_lipschitz hs
  refine (LipschitzOnWith.of_dist_le_mul (K := ⟨M,hM⟩) ?_).continuousOn
  intro s hs t ht
  rw [Real.dist_eq,Real.dist_eq]
  have hh := hm t ht s hs
  rw [abs_sub_comm] at hh
  exact abs_le.mpr ⟨by change -(M*|s-t|) ≤ _; linarith only [hh],hm s hs t ht⟩

theorem on_regular (H : Law γ ν₀ σ k) (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D) (ht : t ∈ smoothTimes u) :
    0 < height (version S φ t) ∧ ∀ v, version S φ t v ≤ height (version S φ t) := by
  have hv : t ∈ smoothTimes (version S φ) := by
    rw [FullRange.version_times H.small hb hl]
    exact ht
  have hm := at_regular (FullRange.classical_solution H.small hb hl) hv
  exact ⟨((version_density hl (show 0 < t from ht.1).le).pos 0).trans_le (hm 0),hm⟩

theorem power_cont (H : Law γ ν₀ σ k) (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D) (p : ℝ) :
    ContinuousOn (fun t => height (version S φ t)^p) (smoothTimes u) := by
  intro t ht
  obtain ⟨a,b,hr,_,hs⟩ := chart H hl hb ht
  exact (((height_cont hs).continuousAt (isOpen_Ioo.mem_nhds hr)).rpow_const
    (Or.inl (on_regular H hl hb ht).1.ne')).continuousWithinAt

end SharpPeak.Physical
end FengWangKac.Boltzmann.Continuation.Partial
