import FengWangKac.BoltzmannCriticalMissOccupation

/-! # Turning a duration lower bound into a temporal moment estimate -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LossWindow
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap
open Comparison hiding remainder
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ : ℝ} {P₂ : Powers γ ν₀ A}
open Partial
variable {θ p₀ c₀ d₂ L₁ : ℝ} {Z₀ : ℝ → ℝ}
variable {P Q W₀ G₀ F₀ D₁ A₀ V₀ a₀' k₀ k₁ e₀ e₁ R₃ Q₀ m₁ μ τ₂ ζ : ℝ}
open BalanceTail
variable {z₃ E₀ W₁ N₀ G₁ P₃ P₄ : ℝ}
open CriticalTail
open HighTail (index index_mem)
variable {F₁ : ℝ → ℝ} {e W₂ D₂ a₃ X₁ H₃ ζ₀ : ℝ}
variable {J₀ J₁ H₄ H₅ M₀ ε₀ : ℝ}
open HighTail (Weak)
namespace Critical
open LocalMass.Kato.InteriorTrace.CriticalBand.Adaptive
variable {p₁ q₁ w₀ ε₁ ε₂ κ₀ η₀ η₁ z₂ d₃ A₁ B₀ D₃ r₁ r₂ ι₀ θ₀ : ℝ}

def moment (u : ℝ → Velocity → ℝ) (T P e D α M : ℝ) :=
  M^e * ∫ t in Ioc (T-D/M^e) T, (tail M (u t)/M^(1-P))^α

theorem lower_moment (hl : S.Limit φ u) (hα : 0 < α) (hM : 0 < M) (hX : 0 < X)
    (hs : 0 ≤ T-H/M^e) (P : ℝ) :
    M^e * (X^α * occupation u T P e H M X) ≤ moment u T P e H α M := by
  let s := T-H/M^e
  let F := fun t => tail M (u t)
  let S₀ := {t ∈ Ioc s T | X*M^(1-P) < F t}
  have h₀ : ContinuousOn F (Icc s T) :=
    Superlevel.continuity hl hs hM (continuousOn_const (c := M)) (fun _ _ => le_rfl)
  have hm : MeasurableSet S₀ := by
    have hc : IsClosed {t ∈ Icc s T | F t ≤ X*M^(1-P)} :=
      isClosed_Icc.isClosed_le h₀ continuousOn_const
    have he : S₀ = Ioc s T \ {t ∈ Icc s T | F t ≤ X*M^(1-P)} := by
      ext t
      exact ⟨fun h => ⟨h.1,fun g => h.2.not_ge g.2⟩,
        fun h => ⟨h.1,lt_of_not_ge fun g => h.2 ⟨Ioc_subset_Icc_self h.1,g⟩⟩⟩
    exact he.symm ▸ measurableSet_Ioc.diff hc.measurableSet
  have hi : IntegrableOn (fun t => (F t/M^(1-P))^α) (Ioc s T) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
    exact (h₀.div_const _).rpow_const (fun _ _ => Or.inr hα.le)
  have hsub : S₀ ⊆ Ioc s T := fun _ h => h.1
  have h₁ := integral_mono_ae
    (integrableOn_const (C := X^α) (measure_ne_top_of_subset hsub measure_Ioc_lt_top.ne))
    (hi.mono_set hsub) (by
      filter_upwards [ae_restrict_mem hm] with t ht
      exact Real.rpow_le_rpow hX.le ((le_div_iff₀ (by positivity)).mpr ht.2.le) hα.le)
  rw [setIntegral_const,smul_eq_mul,mul_comm] at h₁
  refine mul_le_mul_of_nonneg_left (h₁.trans (setIntegral_mono_set hi ?_ hsub.eventuallyLE))
    (by positivity)
  exact ae_of_all _ fun t => Real.rpow_nonneg
    (div_nonneg (Superlevel.tail_nn _ _) (by positivity)) _

theorem duration_moment (hl : S.Limit φ u) (hα : 0 < α) (hM : 0 < M) (hX : 0 < X)
    (hs : 0 ≤ T-H/M^e) (hc : c ≤ X^θ*M^e*occupation u T P e H M X) :
    c*X^(α-θ) ≤ moment u T P e H α M := by
  refine (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hX.le _)).trans
    (le_trans (le_of_eq ?_) (lower_moment hl hα hM hX hs P))
  rw [Real.rpow_sub hX]
  field_simp

end Critical
end LossWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
