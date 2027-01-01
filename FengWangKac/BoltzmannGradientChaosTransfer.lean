import FengWangKac.BoltzmannGradientChaosAverage
import FengWangKac.BoltzmannGradientChaosArc

/-! # A physical gradient estimate for the hierarchy at any truncation scale -/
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
namespace GradientChaos
variable {G₀ : Velocity → Velocity} {P₃ Q₃ Y₀ A₃ α₃ σ₀ : ℝ}
open Sharp.Sobolev

theorem bound (hf : Density f) (hg : SobolevSlice f (canonical f))
    (hh : Cost γ (ρ/2) f B) (hγ : VerySoft γ) (hρ : 0 < ρ)
    (hs : FoldAngle s) (w : Velocity) :
    Expected (spinLaw γ) (rimBend ρ f w s) (4*B*s) := by
  let Z := fun ε : ℝ => 4*B*s + (2*((ρ/2)^γ*ε)+ρ^γ*ε)
  have hj (n : ℕ) : Expected (spinLaw γ) (rimBend ρ f w s)
      (Z (velocityL1 (approx n f) f)) :=
    rimBend_compare (density hf n) hf hγ hρ hs
      (turn (smooth hf.integrable n) hγ hρ hs (pre hf hg hh (half_pos hρ) n w))
  have hc : Continuous Z := by unfold Z; fun_prop
  have h₀ : Z 0 = 4*B*s := by simp [Z]
  rw [← h₀]
  exact ⟨(hj 0).integrable,ge_of_tendsto' ((hc.tendsto _).comp (strong hf)) fun n => (hj n).le⟩

theorem turns (hl : S.Limit φ u) (ht : 0 ≤ t)
    (hh : Cost γ (ρ/2) (u t) B) (hρ : 0 < ρ) :
    FarTurns b γ (u t) ρ (4*B*ClassicalUpgrade.moment b) := by
  intro w
  refine ⟨fun s => 4*B*s,⟨S.base.first.const_mul _,?_⟩,?_⟩
  · rw [integral_const_mul,ClassicalUpgrade.moment]
  filter_upwards [angleMeasure_range S.base.folded] with s hs
  exact bound (hl.density _ ht) (hl.canonical_slice ht) hh S.soft hρ hs w

def factor (b : Angular) := 8 * ClassicalUpgrade.moment b

theorem transfer (hl : S.Limit φ u) (ht : 0 ≤ t)
    (hh : Cost γ (ρ/2) (u t) B) (hρ : 0 < ρ) :
    TransferAt b γ (u t) (factor b * B) (SharpTransfer.error b f * ρ^(γ+4)) := by
  convert SharpTransfer.at_time (turns hl ht hh hρ) hl ht hρ using 1
  · unfold factor
    ring
  unfold SharpTransfer.error discardedCost
  rw [show γ+4 = γ+3+1 by ring,Real.rpow_add hρ,Real.rpow_one]
  ring

theorem control (hl : S.Limit φ u) (hs : 0 ≤ s) (hρ : 0 < ρ)
    (hi : IntegrableOn Z (Ioc s t))
    (hh : ∀ᵐ r ∂volume.restrict (Ioc s t), 0 ≤ Z r ∧ Cost γ (ρ/2) (u r) (Z r)) :
    Control b γ u (fun r => factor b * Z r) (fun _ => SharpTransfer.error b f * ρ^(γ+4)) s t := by
  refine ⟨hi.const_mul _,integrableOn_const measure_Ioc_lt_top.ne,?_⟩
  filter_upwards [hh,ae_restrict_mem measurableSet_Ioc] with r hr h
  have h₁ : 0 ≤ factor b := mul_nonneg (by norm_num) S.base.nonneg
  have h₂ := (SharpTransfer.costs hl).2
  exact ⟨mul_nonneg h₁ hr.1,by positivity,transfer hl (hs.trans h.1.le) hr.2 hρ⟩

end GradientChaos
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
