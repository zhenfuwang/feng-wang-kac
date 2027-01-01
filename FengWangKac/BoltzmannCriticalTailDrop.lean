import FengWangKac.BoltzmannCriticalTailCancellation

/-! # A uniform joint distribution bound forces negative drift at every high contact -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace CriticalTail
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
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

def Thin (f : Velocity → ℝ) (P δ M : ℝ) : Prop :=
  ∀ U ≥ (1:ℝ), Expected volume (outer M f U) (δ*U^(-(3*P))*M^(1-P)/2)

theorem Thin.total (h : Thin f P δ M) : tail M f ≤ δ*M^(1-P)/2 := by
  have he : outer M f 1 = Superlevel.excess M f := by
    ext v
    exact indicator_of_mem (show v ∈ {v | 1 ≤ bracket v} from bracket_ge_one v) _
  have hv := h 1 le_rfl
  rw [he,Real.one_rpow,mul_one] at hv
  exact hv.le

theorem rescale (hM : 0 < M) (hz : z = X*M^(P-Q)) (a : ℝ) :
    z*M^(a-P) = X*M^(a-Q) := by
  rw [hz,mul_assoc,← Real.rpow_add hM,show P-Q+(a-P) = a-Q by ring]

theorem Choice.drop (h : Choice b ν₀ l R K P Q L δ)
    (hP : 0 < P) (he : P*(3+γ+ν₀) = 3) (hM : 1 ≤ M)
    (hX : 0 < X) (hs : X*M^(P-Q) ≤ δ) (hw : Thin f P δ M) :
    Drop f b ν₀ l R (BalanceTail.rate γ Q K X M) Q X M := by
  let z := X*M^(P-Q)
  have hm := one_pos.trans_le hM
  have hz : 0 < z := by unfold z; positivity
  have hL := one_pos.trans_le h.large
  have hU := cutoff_one hz hs hP
  refine ⟨radius L z M P,radius_pos hL hz hm P,cutoff δ z P,hU,h.fits hP hz hs hM,
    ?_,?_,h.wins hP he hX hm rfl⟩
  · have ha := rescale hm (show z = X*M^(P-Q) from rfl) 0
    rw [zero_sub,zero_sub] at ha
    rw [radius_cube hz hm]
    have ht := mul_le_mul_of_nonneg_right h.size (by positivity : 0 ≤ z*M^(-P))
    rw [ha] at ht
    rw [mul_assoc (L^3),ha]
    linarith only [ht]
  have hu := hw _ hU
  rw [cutoff_payment h.positive hz hP,rescale hm (show z = X*M^(P-Q) from rfl)] at hu
  exact hu

end CriticalTail
end FengWangKac.Boltzmann.Continuation.Viscosity
