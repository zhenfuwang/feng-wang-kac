import FengWangKac.BoltzmannDelayedGradient

/-! # A necessary lower bound uniform over all spatial cutoffs after a delay -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ H I : ℝ}
variable {f g h ψ ϕ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {α q x y z F G r₀ : ℝ}
variable {X : Spin} {P : Spin × Velocity → ℝ} {p : Pair} {e : Event}
variable {Z Φ : ℝ → ℝ}
variable {J : ℝ} {W' : Rate} {E : Event → ℝ}

open ParticleFI ParticleFI.Marginal KacFisherPropagation
variable {seq : ℕ → Velocity → ℝ} {ρ₀ : ℝ}
variable {U₀ : ∀ k, ℝ → Configuration k → ℝ} {r₁ : ℕ → ℝ}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : ∀ k, Configuration k → ℝ}
variable {F₁ : ℕ → Configuration k → ℝ} {i j₁ : Fin k}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Λ₀ : DeFinetti Y I} {σ : Direction}
variable {P₁ : Configuration (k+1) → ℝ} {i₁ : Fin (k+1)} {V : Configuration k}

variable {Φ₁ Φ₂ Q Z₁ : ℝ → ℝ} {p₀ : Polynomial ℝ}
variable {A₀ : Mixture b γ f I U₀}
variable {τ₀ a₀ a₁ q₀ q₁ r₂ r₃ : ℝ}
variable {a₀' a₁' q₀' q₁' : Velocity → ℝ} {V₁ : ℝ → Velocity → ℝ}
variable {χ : ℝ → ℝ → ℝ}
variable {A₁ : Velocity → ℝ}

open Fluctuation

variable {K₀ K₁ L₁ B₁ E₁ : ℝ}
variable {D₀ : Parameters γ κ n} {D₁ : ℕ → Parameters γ κ n}
variable {B₂ E₂ : ℝ → ℝ} {X₁ : ℕ → ℝ → ℝ}
open Continuation.PairLimit
namespace Delayed
variable {G₀ : Velocity → Velocity} {P₃ Q₃ Y₀ A₃ α₃ σ₀ : ℝ}
open Sharp.Sobolev
open TopologicalSpace

open Continuation.PairLimit Continuation.Partial
open Real
variable {J₂ A₂ H₂ C₀ L₂ G₂ δ₁ δ₂ : ℝ}

/-- For arbitrarily large K the first lower bound is valid unless the
spatial cutoff alone accounts for a fixed positive amount of the gap. -/
def Barrier (b : Angular) (γ A : ℝ) (u : ℝ → Velocity → ℝ) (s t : ℝ) : Prop :=
  ∃ η > (0:ℝ), ∀ K > (0:ℝ), ∃ δ > (0:ℝ), ∀ τ ∈ Ioo (0:ℝ) δ, ∀ ρ > (0:ℝ),
    K < exp (action b γ u (s+τ) t ρ) * τ^(2/A) ∨
    η < exp (action b γ u (s+τ) t ρ) * ρ^(γ+4)

theorem alternatives (hx : 0 < x) (hK : 0 < K) (hC : 0 ≤ C)
    (he : 0 ≤ E₁) (hb : 0 ≤ B)
    (hh : x ≤ E₁ * (x/(4*K)*a + C*B)) :
    K < E₁*a ∨ x/(4*(C+1)) < E₁*B := by
  by_contra! h
  have h₁ := mul_le_mul_of_nonneg_left h.1 (by positivity : 0 ≤ x/(4*K))
  have h₂ := (le_div_iff₀ (by positivity : 0 < 4*(C+1))).mp h.2
  have h₃ := div_mul_cancel₀ x (by positivity : 4*K ≠ 0)
  linarith only [hx,h₁,h₂,h₃,hh,mul_nonneg he hb]

theorem barrier (hl : S.Limit φ u) (hs : 0 ≤ s) (hT : s < T) (ht : T ≤ t)
    (ha : 0 < A) (he : γ+2 = -A) (B : Mixture b γ f I U₀)
    (hz : mixtureGap B u s = 0) (hx : 0 < mixtureGap B u T) :
    Barrier b γ A u s t := by
  let G := mixtureGap B u T
  have hg : 0 < G := hx
  let C := (t-s)*error b f γ I
  have hC : 0 ≤ C := mul_nonneg (sub_nonneg.mpr (hT.le.trans ht)) (error_nn hl I)
  refine ⟨G/(4*(C+1)),by positivity,fun K hK => ?_⟩
  obtain ⟨d,hd,h⟩ := Arrival.contact hl hs ha he I (show 0 < G/(4*K) by positivity)
  refine ⟨min d (T-s),lt_min hd (sub_pos.mpr hT),fun τ hτ ρ hρ => ?_⟩
  obtain ⟨hd',ht'⟩ := lt_min_iff.mp hτ.2
  have hτ' := hτ.1
  have hi := h (s+τ) ⟨by linarith,by linarith⟩ _ B
  rw [hz,mul_zero,zero_add,add_sub_cancel_left] at hi
  apply alternatives hg hK hC (exp_pos _).le (by positivity)
  exact (later hl hs hτ' (by linarith : s+τ ≤ T) ht hρ B).trans
    (mul_le_mul_of_nonneg_left (add_le_add hi le_rfl) (exp_pos _).le)

end Delayed
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
