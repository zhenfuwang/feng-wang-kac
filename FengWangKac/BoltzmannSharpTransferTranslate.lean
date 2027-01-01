import FengWangKac.BoltzmannHSUbjTruncated
import FengWangKac.BoltzmannHSLxaSite

/-! # Uniform integrability of translated density times reference gradient -/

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

theorem shifted {f : Velocity → ℝ} (hf : Expected volume f B) (v : Velocity) :
    Expected volume (fun w => f (w-v)) B :=
  ⟨hf.integrable.comp_sub_right v,by rw [integral_sub_right_eq_self]; exact hf.le⟩

theorem product_le (hx : 0 ≤ x) (hy : 0 ≤ y) : x^2*y ≤ x^3+y^3 := by
  rcases le_total y x with he|he
  · exact (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans
      (by rw [← pow_succ]; exact le_add_of_nonneg_right (by positivity))
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx he 2) hy).trans
    (by rw [← pow_succ]; exact le_add_of_nonneg_left (by positivity))

theorem gradient (hg : LogSlice g c C a A L) (hi : Fisher.information g ≤ K)
    (hb : Expected volume (fun w => g w^3) B)
    (hf : Density f) (hD : 0 < D) (hh : Expected volume (fun w => f w^3) (M*D^3))
    (v : Velocity) :
    Expected volume (fun w => f w * Temporal.slope g (w-v)) (D*(K+(M+B))) := by
  have he : Expected volume (energyDensity (amplitude g)) (K/4) :=
    ⟨amplitude_energy_int hg,by unfold Fisher.information at hi; linarith⟩
  have he' := he.scale (show (0:ℝ) ≤ 4 by norm_num)
  rw [show 4*(K/4) = K by ring] at he'
  have hf' : Expected volume (fun w => (f w/D)^3) M := by
    simp_rw [div_pow]
    exact ⟨hh.integrable.div_const _,by
      rw [integral_div];exact (div_le_iff₀ (by positivity)).mpr hh.le⟩
  refine (((shifted he' v).add (hf'.add (shifted hb v))).scale hD.le).mono
    (hf.measurable.mul ((slope_continuous hg).measurable.comp (measurable_id.sub measurable_const)))
    (fun _ => mul_nonneg (hf.nonneg _) (slope_nonneg _ _)) ?_
  intro w
  have h := div_nonneg (hf.nonneg w) hD.le
  have h₁ := young_slope hg (w-v) h one_pos
  rw [one_mul,inv_one,one_mul] at h₁
  have h₂ := h₁.trans (add_le_add le_rfl (product_le h (hg.density.pos (w-v)).le))
  exact le_trans (le_of_eq (by field_simp)) (mul_le_mul_of_nonneg_left h₂ hD.le)

end SharpTransfer
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
