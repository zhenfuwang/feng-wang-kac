import FengWangKac.BoltzmannHSUbdOsgood

/-! # From a single row estimate to the integrated transfer criterion -/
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

theorem TransferAt.mono (h : TransferAt b γ f B E₁) (hf : Density f)
    (hB : B ≤ B₁) (hE : E₁ ≤ K₁) :
    TransferAt b γ f B₁ K₁ :=
  fun ε he => (h ε he).mono fun _ hr =>
    hr.mono hf (add_le_add_right hB _) (add_le_add_right hE _)

theorem Control.osgood (hr : Control b γ u Z (fun _ => 0) s t)
    (hf : ∀ r ∈ Ioc s t, Density (u r)) : Osgood b γ u Z s t := by
  intro n hn
  refine ⟨hr.rate.const_mul _,hr.rate.const_mul _,?_⟩
  filter_upwards [hr.row,ae_restrict_mem measurableSet_Ioc] with r h h'
  have hz := h.1
  exact ⟨by positivity,by positivity,h.2.2.mono (hf _ h')
    (le_mul_of_one_le_left hz (by exact_mod_cast hn)) (by positivity)⟩

def RowControl (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ)
    (B : ℝ → ℝ) (s t : ℝ) : Prop :=
  IntegrableOn B (Ioc s t) ∧ ∀ᵐ r ∂volume.restrict (Ioc s t),
    0 ≤ B r ∧ ∀ᶠ m in atTop, RowBound (approximate b γ m) (u r) (B r)

theorem RowControl.control (hr : RowControl b γ u Z s t)
    (hf : ∀ r ∈ Ioc s t, Density (u r)) :
    Control b γ u (fun r => 2*Z r) (fun _ => 0) s t := by
  refine ⟨hr.1.const_mul _,integrable_zero _ _ _,?_⟩
  filter_upwards [hr.2,ae_restrict_mem measurableSet_Ioc] with r h h'
  exact ⟨mul_nonneg (by norm_num) h.1,le_rfl,transfer_of_row (hf _ h') h.2⟩

def Stable (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) : Prop :=
  ∀ T ≥ (0:ℝ), ∃ Z, Osgood b γ u Z 0 T

def Rows (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) : Prop :=
  ∀ T ≥ (0:ℝ), ∃ Z, RowControl b γ u Z 0 T

theorem Rows.stable (hr : Rows b γ u) (H : S.Limit φ u) : Stable b γ u := by
  intro T hT
  obtain ⟨Z,hZ⟩ := hr T hT
  have hf (r) (hr : r ∈ Ioc 0 T) := H.density r hr.1.le
  exact ⟨_,(hZ.control hf).osgood hf⟩

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
