import FengWangKac.BoltzmannCriticalTraceSeries

/-! # Necessary logarithmic divergence at the summability endpoint -/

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
open LocalMass.Kato.InteriorTrace
open MassTime (radius_pos radius_one twice)
variable {W₂ : ℕ → ℝ} {N₂ : ℕ}

theorem lower_terms (hf : Density f) (hk : 0 < κ) (h : ¬ Trade f κ n m) :
    ∃ ε > (0:ℝ), ∀ W : ℕ → ℝ, (∀ i, 0 ≤ W i) →
      (∀ i, Light f (MassTime.radius i) κ (W i) n) → ∀ i,
      ε/(totalBound κ W i)^m ≤ W i := by
  unfold Trade at h
  push_neg at h
  obtain ⟨ε,hε,h⟩ := h
  refine ⟨ε,hε,fun W hw hh i => ?_⟩
  by_contra! hx
  apply h _ ⟨radius_pos _,radius_one _⟩ _ (totalBound_one κ hw i)
    (pressure_sum hf hk hh i)
  exact fun x => (hh i x).trans (mul_le_mul_of_nonneg_right hx.le
    (Real.rpow_nonneg (radius_pos _).le _))

theorem divergence (hf : Density f) (hk : 0 < κ) (hm : 0 < m)
    (h : ¬ Trade f κ n m) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ W : ℕ → ℝ, (∀ i, 0 ≤ W i) →
      (∀ i, Light f (MassTime.radius i) κ (W i) n) → ∀ N : ℕ, 0 < N →
      log (ε*N) ≤ C*initialSum (fun i => W i ^ index m) N := by
  obtain ⟨ε,hε,ha⟩ := accumulation hf hk hm h
  obtain ⟨d,hd,hh⟩ := lower_terms hf hk h
  refine ⟨ε,(m+1)*(128*2^κ * (d^m⁻¹)⁻¹),hε,by positivity,
    fun W hw hl N hN => ?_⟩
  have hp : 0 < ε*N := by positivity
  have he := Real.log_le_log (Real.rpow_pos_of_pos hp _)
    ((ha W hw hl N).trans (inflated κ hm hd hw (hh W hw hl) N))
  rw [Real.log_rpow hp,Real.log_exp,inv_mul_eq_div,div_le_iff₀ (by positivity)] at he
  linarith only [he]

/-- The dyadic masses may have divergent sum, even after taking the
power 1+1/m. A subsequence with sublogarithmic cost suffices. -/
def Thin (f : Velocity → ℝ) (κ : ℝ) (n : ℕ) (m : ℝ) :=
  ∃ W : ℕ → ℝ, (∀ i, 0 ≤ W i) ∧ (∀ i, Light f (MassTime.radius i) κ (W i) n) ∧
    ∀ ε C : ℝ, 0 < ε → 0 < C → ∃ N : ℕ, 0 < N ∧
      C*initialSum (fun i => W i ^ index m) N < log (ε*N)

theorem Thin.trade (h : Thin f κ n m) (hf : Density f) (hk : 0 < κ) (hm : 0 < m) :
    Trade f κ n m := by
  by_contra hh
  obtain ⟨ε,C,hε,hC,hg⟩ := divergence hf hk hm hh
  obtain ⟨W,hw,hl,he⟩ := h
  obtain ⟨N,hN,h'⟩ := he ε C hε hC
  exact h'.not_ge (hg W hw hl N hN)

end CriticalTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
