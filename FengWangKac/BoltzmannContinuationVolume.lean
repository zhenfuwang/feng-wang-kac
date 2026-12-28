import FengWangKac.BoltzmannContinuationClip
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Exact volume identities for the two clipped terms -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}
variable {u q : ℝ → Velocity → ℝ} {h : Velocity → ℝ}
variable {x y p : Velocity} {L' C' A' a' c' K' α θ Λ U : ℝ}
variable {seq seq' : ℕ → Velocity → ℝ} {H : ℝ → ℝ} {times : ℕ → ℝ}
variable {n k j : ℕ} {p₀ p₁ p₂ : Pair} {σ : Direction} {W : Rate} {e : Direction}
variable {X Y x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ s₀ s₁ m q₀ a₀ b₀ d₀ : ℝ} {x₃ : Spin}
variable {F G : Pair → ℝ} {H₀ : Event → ℝ} {S : Set Velocity} {μ : Measure Velocity}
variable {t ρ η κ μ₀ χ ζ τ₀ θ₀ θ₁ a₁ δ₀ δ₁ e₀ e₁ : ℝ}

theorem partner_volume (γ : ℝ) (v : Velocity) (hf : Measurable f) (hi : Integrable f) :
    Integrable (fun x => Spread.weight γ x * f (partner v x)) (spinLaw γ) ∧
    (∫ x, Spread.weight γ x * f (partner v x) ∂spinLaw γ) = ∫ z, f z := by
  obtain ⟨hx,he⟩ := Spread.compensate (f := fun z => f (v-z)) γ 0
    (hf.comp (measurable_const.sub measurable_id)) ((integrable_comp_sub_left _ v).mpr hi)
  rw [integral_sub_left_eq_self] at he
  exact ⟨hx,he⟩

theorem partner_expected (γ : ℝ) (v : Velocity) (hf : Measurable f) (hi : Expected volume f B) :
    Expected (spinLaw γ) (fun x => Spread.weight γ x * f (partner v x)) B := by
  obtain ⟨hx,he⟩ := partner_volume γ v hf hi.integrable
  exact ⟨hx,he.trans_le hi.le⟩

theorem tan_lower (hs : FoldAngle s) : s/2 ≤ tan (s/2) :=
  Real.le_tan (by linarith [hs.1]) (by linarith [hs.2,pi_pos])

theorem recoil_expected (γ : ℝ) (v : Velocity) (hs : FoldAngle s) (hf : Measurable f)
    (hi : Expected volume f B) :
    Expected (spinLaw γ) (fun x => Spread.weight γ x * f (v + recoil s x))
      ((tan (s/2)^3)⁻¹ * B) := by
  have ht : 0 < tan (s/2) := by linarith [tan_lower hs,hs.1]
  let F := fun z : Velocity => f (v+z)
  have hF : Measurable F := hf.comp (measurable_const.add measurable_id)
  have hI : Integrable F :=
    ((measurePreserving_add_left volume v).integrable_comp hf.aestronglyMeasurable).mpr hi.integrable
  obtain ⟨hx,he⟩ := Spread.compensate γ (π/2) (hF.comp (measurable_const.smul measurable_id))
    (hI.comp_smul ht.ne')
  refine ⟨hx,he.trans_le ?_⟩
  change (∫ z, F (tan (s/2) • z)) ≤ _
  rw [Measure.integral_comp_smul_of_nonneg volume F _ (hR := ht.le),smul_eq_mul]
  simp only [Velocity,finrank_euclideanSpace_fin,F,integral_add_left_eq_self]
  exact mul_le_mul_of_nonneg_left hi.le (by positivity)

end Continuation

end FengWangKac.Boltzmann
