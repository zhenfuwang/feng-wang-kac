import FengWangKac.BoltzmannLorentzTraceLayer

/-! # Critical summability of the normalized mass above quantiles -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LorentzTrace
open CriticalTrace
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

open MassTime (radius_pos radius_one twice)
variable {F₂ : Velocity → ℝ} {Y₂ U₂ V₂ L₂ : ℕ → ℝ} {R₂ C₂ H₂ A₂ : ℝ}
variable {W₂ : ℕ → ℝ} {N₂ : ℕ}

theorem scalar (hu : ∀ i, 0 ≤ U₂ i) (hC : 0 ≤ C)
    (hs : Summable (fun i => U₂ i ^ q)) : Summable (fun i => (C*U₂ i)^q) :=
  (hs.mul_left (C^q)).congr (fun i => (Real.mul_rpow hC (hu i)).symm)

theorem bounded (hu : ∀ i, 0 ≤ U₂ i) (hq : 0 < q) (hs : Summable (fun i => U₂ i ^ q)) :
    ∃ M : ℝ, ∀ i, U₂ i ≤ M := by
  obtain ⟨M,hM⟩ := hs.tendsto_atTop_zero.bddAbove_range
  refine ⟨M^q⁻¹,fun i => ?_⟩
  have hp : U₂ i ^ q ≤ M := hM (mem_range_self i)
  exact (Real.rpow_rpow_inv (hu i) hq.ne').symm.trans_le
    (Real.rpow_le_rpow (Real.rpow_nonneg (hu i) _) hp (inv_pos.mpr hq).le)

theorem ordinate_nn (h : Quantiles F₂ L₂) (κ : ℝ) (i : ℕ) : 0 ≤ ordinate κ L₂ i :=
  mul_nonneg (h.nn i) (Real.rpow_nonneg (radius_pos _).le _)

theorem remainder_nn (hn : ∀ v, 0 ≤ F₂ v) (κ : ℝ) (L : ℕ → ℝ) (i : ℕ) :
    0 ≤ remainder κ F₂ L i :=
  div_nonneg (integral_nonneg hn) (Real.rpow_nonneg (radius_pos i).le κ)

theorem Quantiles.tail (h : Quantiles F₂ L₂) (hi : Integrable F₂) (hm : Measurable F₂)
    (hn : ∀ v, 0 ≤ F₂ v) (hk : 2 ≤ κ) (hq : 1 ≤ q)
    (hs : Summable (fun i => (ordinate κ L₂ i)^q)) :
    Summable (fun i => (remainder κ F₂ L₂ i)^q) := by
  have hp (i : ℕ) := mul_nonneg (by positivity : (0:ℝ) ≤ 2^(3-κ)) (ordinate_nn h κ (i+1))
  have hh := scalar (fun i => ordinate_nn h κ (i+1)) (by positivity : (0:ℝ) ≤ 2^(3-κ))
    ((summable_nat_add_iff 1).mpr hs)
  obtain ⟨M,hM⟩ := bounded hp (one_pos.trans_le hq) hh
  have h₁ := h.step hi hm hn κ
  exact recursion (remainder_nn hn κ L₂) hp hk hq h₁
    (uniform hp hk h₁ hM (h.limit hi hn κ)) hh

end LorentzTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
