import FengWangKac.BoltzmannWindowMassExit
import FengWangKac.BoltzmannSpatialDamping

/-! # Integrating the localized exit probability in a band chosen for each velocity -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace WindowMass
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
open CriticalTail (Ready)
variable {J₁ : Spin} {j₁ : ℕ} {a₃ a₄ a₅ h₀ χ₀ ι E₁ N₂ : ℝ}

def row (M : ℝ) (f : Velocity → ℝ) (v : Velocity) (p : ℝ × Spin) :=
  Superlevel.sample M f p.1 (p.2,v)

abbrev law (b : Angular) (γ : ℝ) := (angleMeasure b).prod (spinLaw γ)

theorem disintegrate (hf : Density f) (hh : Expected (full b γ).law (leak M f) B) :
    Expected volume (fun v => ∫ p, row M f v p ∂law b γ) B ∧
      ∀ᵐ v, Integrable (row M f v) (law b γ) := by
  have hi := Superlevel.sample_expected hf hh
  have hp := measurePreserving_prodAssoc (angleMeasure b) (spinLaw γ)
    (volume : Measure Velocity)
  have hj : Integrable (fun p : (ℝ × Spin) × Velocity => row M f p.2 p.1)
      ((law b γ).prod volume) := hp.integrable_comp_of_integrable hi.integrable
  refine ⟨⟨hj.integral_prod_right,?_⟩,hj.prod_left_ae⟩
  exact (integral_prod_symm _ hj).symm.trans_le
    ((integral_preserving hp hi.integrable.aestronglyMeasurable).trans_le hi.le)

theorem angle_exit (h : Ready f γ R) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hM : 0 < M) (hr : 0 < r) (hr' : 2*r ≤ π/2)
    (ht : 256*R*((∫ y in closedBall v d, f y)/M) ≤ r^3)
    (hz : 2*r * ((1+R)*bracket v) ≤ d)
    (hi : Integrable (row M f v) (law b γ)) :
    bandCost l 1 ν₀ * r^(-ν₀) * Superlevel.excess M f v ≤
      2 * retention R (bracket v) * (∫ p, row M f v p ∂law b γ) := by
  have hx := bracket_pos v
  have hc := retention_pos h.radius (bracket_ge_one v)
  have hR := h.radius
  have hn : ∀ p, 0 ≤ row M f v p := fun p => leak_nn h.density M _
  obtain ⟨hk,h₂⟩ := Spatial.mass_band hb hr hr'
  have hj : Integrable ((band r).indicator (fun _ => Superlevel.excess M f v)) (angleMeasure b) :=
    (integrableOn_const hk).integrable_indicator measurableSet_Ioc
  unfold law at hi ⊢
  rw [integral_prod _ hi]
  refine (mul_le_mul_of_nonneg_right h₂ (excess_nn M f v)).trans ?_
  rw [← smul_eq_mul,← setIntegral_const,← integral_indicator (show MeasurableSet (band r) from measurableSet_Ioc),← integral_const_mul]
  refine integral_mono_ae hj (hi.integral_prod_left.const_mul _) ?_
  filter_upwards [hi.prod_right_ae] with s hs
  by_cases h' : s ∈ band r
  · rw [indicator_of_mem h']
    exact escaped h hM ⟨hr.trans h'.1,h'.2.trans hr'⟩ hr h'.1.le ht
      ((mul_le_mul_of_nonneg_right h'.2 (by positivity)).trans hz) hs
  rw [indicator_of_notMem h']
  exact mul_nonneg (by positivity) (integral_nonneg fun x => hn (s,x))

end WindowMass
end FengWangKac.Boltzmann.Continuation.Viscosity
