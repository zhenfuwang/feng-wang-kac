import FengWangKac.BoltzmannCriticalTraceWindow

/-! # A family of terminal estimates with reciprocal window length -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace CriticalTrace
open LocalMass LocalMass.Interior CapMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ₀ γ' W : ℝ}
variable {z y h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F₁ G₁ : Ω → ℝ}
variable {p₁ p₂ α₁ θ₁ J₁ K₁ M₁ q₁ h δ₁ z₁ z₂ : ℝ} {Z₁ : ℝ → ℝ}
variable {χ η₁ a₁ ℓ z₀' X₁ J₂ θ₂ ι₁ ι₂ P₁ : ℝ} {ξ₁ : Velocity}
open Partial.Smoothing
variable {π₁ : CapMass.Powers κ ν₀ j}
variable {P₃ : ℕ → ℝ} {d₂ b₁ V W₁ E Q Y₁ K₂ L₀ L₁ : ℝ}
open LocalMass.Kato

theorem family (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hν : ν₀ < 1) (hk : 2 ≤ κ) (hu : κ ≤ 3)
    (he : κ = -(γ+ν₀)) (hT : 0 < T) (hα : 0 < α) (n : ℕ) :
    ∃ P δ : ℝ, 0 < P ∧ 0 < δ ∧ ∀ d ∈ Ioc (0:ℝ) 1, ∀ a ∈ Ioc (0:ℝ) 1, ∀ ε,
      Budget (u T) a κ (d^(-α)) → Light (u T) a κ (ε/(2*2^n)) n →
      0 ≤ T-(δ*d^α)*a^ν₀ ∧ Window u T κ ν₀ a (P*d^(-α)) (δ*d^α) ε n := by
  obtain ⟨G,hg⟩ := LocalMass.charges hb hν
  obtain ⟨H,h₀⟩ := Kato.tilt (n+3)
  let P := 2*(1 + 8 * 48^(n+3) : ℝ)
  have hp : 1 ≤ P := by
    have hh : 0 ≤ (8:ℝ)*48^(n+3) := by positivity
    unfold P
    linarith
  let F := Kato.fee γ ν₀ G H P
  have hF : 0 ≤ F := Kato.fee_nonneg S.soft (zero_le_one.trans hg.size)
    (zero_le_one.trans h₀.size) (zero_le_one.trans hp) ν₀
  let δ := min T (1/(2*(F+1)))
  have hd : 0 < δ := lt_min hT (by positivity)
  have hδ : F*δ ≤ 1/2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2*(F+1))).mp
      (min_le_right T (1/(2*(F+1))))
    change δ * _ ≤ _ at hh
    linarith
  refine ⟨P,δ,one_pos.trans_le hp,hd,fun d h' a ha ε h₁ h₂ => ?_⟩
  have hd' := h'.1
  have h₃ : 1 ≤ d^(-α) := by
    rw [Real.rpow_neg hd'.le]
    exact (one_le_inv₀ (by positivity)).mpr (Real.rpow_le_one hd'.le h'.2 hα.le)
  refine prepare hl hb hg hν hk hu he hT ha h₀ (by positivity)
    (one_le_mul_of_one_le_of_one_le hp h₃) ?_ (by positivity)
    ((mul_le_of_le_one_right hd.le (Real.rpow_le_one hd'.le h'.2 hα.le)).trans
      (min_le_left _ _)) ?_ h₁ h₂
  · unfold P
    linarith only [h₃]
  rw [cancel hd']
  exact hδ

end CriticalTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
