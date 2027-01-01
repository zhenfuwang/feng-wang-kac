import FengWangKac.BoltzmannSharpTransferCut

/-! # A full extra power of the cutoff in the averaged low-speed transfer -/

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

theorem average (hg : LogSlice g c C a A L) (hi : Fisher.information g ≤ K)
    (hb : Expected volume (fun w => g w^3) B)
    (hf : Density f) (hD : 0 < D) (hh : Expected volume (fun w => f w^3) (M*D^3))
    (hρ : 0 < ρ) :
    Expected volume (fun w => f w * fee ρ g w) (D*(K+(M+B))*(2*ρ*Morrey.price (-2))) := by
  let P : Pair → ℝ := fun p => truncated ρ p.1 * (f p.2 * Temporal.slope g (p.2-p.1))
  have hm : Measurable P := ((truncated_meas ρ).comp measurable_fst).mul
    ((hf.measurable.comp measurable_snd).mul ((slope_continuous hg).measurable.comp
      (measurable_snd.sub measurable_fst)))
  have hn (p : Pair) : 0 ≤ P p :=
    mul_nonneg (truncated_nn _ _) (mul_nonneg (hf.nonneg _) (slope_nonneg _ _))
  have hj : 0 ≤ D*(K+(M+B)) :=
    (integral_nonneg fun _ => mul_nonneg (hf.nonneg _) (slope_nonneg _ _)).trans
      (gradient hg hi hb hf hD hh 0).le
  have he (v : Velocity) : Expected volume (fun w => P (v,w)) (D*(K+(M+B))*truncated ρ v) := by
    rw [mul_comm]
    exact (gradient hg hi hb hf hD hh v).scale (truncated_nn ρ v)
  have hu := Temporal.joint hm hn ((truncated_bound hρ).scale hj) (ae_of_all _ he)
  have hx : Expected volume (fun w => ∫ v, P (v,w)) (D*(K+(M+B))*(2*ρ*Morrey.price (-2))) :=
    ⟨hu.integrable.integral_prod_right,(integral_prod_symm _ hu.integrable).symm.trans_le hu.le⟩
  have h : (fun w => ∫ v, P (v,w)) = fun w => f w * fee ρ g w := by
    funext w
    rw [fee,← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun v => mul_left_comm _ _ _)
  rwa [h] at hx

end SharpTransfer
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
