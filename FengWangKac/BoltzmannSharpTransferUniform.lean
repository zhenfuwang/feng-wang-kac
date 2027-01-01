import FengWangKac.BoltzmannSharpTransferLimit
import FengWangKac.BoltzmannOsgoodTruncated

/-! # Uniform transfer at every positive relative-speed scale -/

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
namespace SharpTransfer
variable {D₂ P₂ r₂' r₃' X₀ γ₀ α₀ A₂ Y₀ D₃ : ℝ}

theorem far (H : S.Limit φ u) (ht : 0 ≤ t) (hρ : 0 < ρ) :
    FarTurns b γ (u t) ρ
      (cutRate b (Fisher.information f) * (ρ/2)^(γ+2)) := by
  intro w
  let L := (ρ/2)^(γ+2)
  have hL : 0 < L := by unfold L; positivity
  refine ⟨fun s => 8*Fisher.information f*L*s,⟨S.base.first.const_mul _,?_⟩,?_⟩
  · rw [integral_const_mul,cutRate,ClassicalUpgrade.moment]
    exact le_of_eq (by unfold L; ring)
  filter_upwards [angleMeasure_range S.base.folded] with s hs
  have hp := (inverse_of_limit H ht).potential w
  have hm := rimPower_pre (H.density _ ht) hp (show 2*γ+2 ≤ -2 by linarith [S.soft.2])
    (half_pos hρ)
  rw [show (ρ/2)^(2*γ+2-(-2)) = L^2 by
    unfold L
    rw [show 2*γ+2-(-2) = (γ+2)*2 by ring,Real.rpow_mul (by positivity),Real.rpow_two]] at hm
  refine (rimBend_limit H ht hm hρ hs hL).trans (le_of_eq ?_)
  change 4*(L*Fisher.information f + L⁻¹*(L^2*Fisher.information f))*s = _
  field_simp
  ring

def growth (b : Angular) (γ : ℝ) (f : Velocity → ℝ) :=
  2 * cutRate b (Fisher.information f) * (1/2:ℝ)^(γ+2)

def error (b : Angular) (f : Velocity → ℝ) := 4*ClassicalUpgrade.moment b*coefficient f

theorem costs (H : S.Limit φ u) :
    0 ≤ growth b γ f ∧ 0 ≤ error b f := by
  have hi := referenceFI_nn H
  have hc := coefficient_nn H
  have hb := S.base.nonneg
  unfold growth error cutRate
  constructor <;> positivity

theorem uniform (H : S.Limit φ u) (ht : 0 ≤ t) (hρ : 0 < ρ) :
    TransferAt b γ (u t) (growth b γ f * ρ^(γ+2)) (error b f * ρ^(γ+4)) := by
  have he := at_time (far H ht hρ) H ht hρ
  convert he using 1
  · unfold growth
    rw [show ρ/2 = 1/2*ρ by ring, Real.mul_rpow (by norm_num) hρ.le]
    ring
  · unfold error discardedCost
    rw [show γ+4 = γ+3+1 by ring,Real.rpow_add hρ,Real.rpow_one]
    ring

end SharpTransfer
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
