import FengWangKac.BoltzmannMixedWindowCriterion

/-! # From joint velocity and density events to one weighted weak norm -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace MixedWindow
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
open LossWindow CriticalWindow
variable {p₁ q₁ w₀ ε₁ ε₂ κ₀ η₀ η₁ : ℝ}

def high (g : Velocity → ℝ) (α M : ℝ) := {v | M < bracket v^α*g v}

theorem finite (hl : S.Limit φ u) (ht : 0 ≤ t) (hM : 0 < M) (α : ℝ) :
    volume (high (u t) α M) ≠ ⊤ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 α)
  obtain ⟨hn',hn''⟩ := max_lt_iff.mp hn
  obtain ⟨K,_,hh⟩ := hl.moment n (by exact_mod_cast hn')
  have hs := (hh t ht).integrable.measure_ge_lt_top hM
  refine measure_ne_top_of_subset ?_ hs.ne
  intro v hv
  have he := Real.rpow_le_rpow_of_exponent_le (bracket_ge_one v) hn''.le
  rw [Real.rpow_natCast] at he
  exact le_trans (le_of_lt hv) (mul_le_mul_of_nonneg_right he ((hl.density _ ht).nonneg _))

theorem enlarge (hl : S.Limit φ u) (ht : 0 ≤ t) (hM : 0 < M) (hV : 1 ≤ V₀)
    (hp : 0 < p₁) (hw : 0 ≤ w₀) :
    M^p₁*volume.real (region M V₀ (u t))*V₀^w₀ ≤
      (V₀^(w₀/p₁)*M)^p₁*volume.real (high (u t) (w₀/p₁) (V₀^(w₀/p₁)*M)) := by
  have hv := one_pos.trans_le hV
  have hh := finite hl ht (by positivity : 0 < V₀^(w₀/p₁)*M) (w₀/p₁)
  have hs : region M V₀ (u t) ⊆ high (u t) (w₀/p₁) (V₀^(w₀/p₁)*M) := by
    rintro v ⟨h₁,h₂⟩
    exact (mul_lt_mul_of_pos_left h₂ (by positivity : 0 < V₀^(w₀/p₁))).trans_le
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hv.le h₁ (div_nonneg hw hp.le))
        ((hl.density _ ht).nonneg v))
  rw [Real.mul_rpow (by positivity) hM.le,← Real.rpow_mul hv.le,div_mul_cancel₀ _ hp.ne']
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (measureReal_mono hs hh)
    (by positivity : 0 ≤ V₀^w₀*M^p₁))

def large (u : ℝ → Velocity → ℝ) (U T p₁ q₁ w₀ A C K B : ℝ) :=
  Ioc U T ∩ {t | ∃ M > C*B^(1/A), K*B^q₁ < M^p₁*volume.real (high (u t) (w₀/p₁) M)}

theorem enlargement (hl : S.Limit φ u) (hu : 0 ≤ U) (hC : 0 < C) (hB : 0 < B)
    (hp : 0 < p₁) (hw : 0 ≤ w₀) (q₁ A K T : ℝ) :
    events u U T p₁ q₁ w₀ A C K B ⊆ large u U T p₁ q₁ w₀ A C K B := by
  rintro t ⟨ht,M,hM,V,hV,he⟩
  have hm := (show 0 < C*B^(1/A) by positivity).trans hM
  refine ⟨ht,V^(w₀/p₁)*M,hM.trans_le ?_,he.trans_le (enlarge hl (hu.trans ht.1.le) hm hV hp hw)⟩
  exact le_mul_of_one_le_left hm.le (Real.one_le_rpow hV (div_nonneg hw hp.le))

end MixedWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
