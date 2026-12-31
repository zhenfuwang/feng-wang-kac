import FengWangKac.BoltzmannHSLsDual

/-! # Translated cubic tests control the singular part of the pair derivative -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory LongTime Appendix
open Sharp.Sobolev

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {q : ℝ → Velocity → ℝ} {γ' : ℝ}
variable {G J H : Velocity → Velocity} {Gs : ℕ → Velocity → Velocity}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {μ : Measure Ω} {μ' : Measure Ω'}
variable {V W : Ω → Velocity} {Vs Ws : ℕ → Ω → Velocity}
variable {𝒰 : Ultrafilter ℕ}

variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}


open Appendix.Regularized

variable {W₀ : Rate} {F F' : Event → ℝ} {X₀ : Spin}
variable {V₀ : Event} {M₀ : ℝ≥0∞}


namespace Modulus

theorem shifted_admissible (hg : Density g) (hB : Expected volume (fun v => g v^3) B)
    (z : Velocity) :
    Fisher.Temporal.Dual.Admissible (fun v => (1+B)⁻¹ * g (v+z)) := by
  have hn := (integral_nonneg fun v => pow_nonneg (hg.nonneg v) 3).trans hB.le
  refine ⟨measurable_const.mul (hg.measurable.comp (measurable_id.add measurable_const)),
    fun v => mul_nonneg (by positivity) (hg.nonneg _),?_⟩
  simp only [mul_pow,inv_pow]
  refine ⟨(hB.integrable.comp_add_right _).const_mul _,?_⟩
  rw [integral_const_mul,integral_add_right_eq_self (fun v => g v^3) z,inv_mul_le_iff₀ (by positivity)]
  exact hB.le.trans (by nlinarith [pow_nonneg hn 3,sq_nonneg B])

theorem averaged {P g : Velocity → ℝ} (hp : Measurable P) (hn : ∀ x, 0 ≤ P x)
    (hg : Density g) (hγ : VerySoft γ) (h : ∀ z, Expected volume (fun v => P v * g (v+z)) K) :
    Expected volume (fun p : Pair => localPower γ (p.1-p.2) * (P p.1 * g p.2)) (K*scale γ) := by
  have hm : Measurable (localPower γ) :=
    (Measurable.indicator (measurable_id.pow_const _) measurableSet_Iio).comp measurable_id.norm
  have hi : Expected volume (fun z => K * localPower γ z) (K*scale γ) :=
    ⟨hγ.localPower_integrable.const_mul _,by rw [integral_const_mul]; exact le_rfl⟩
  let A (x : Pair) := localPower γ x.1 * (P x.2 * g (x.2+x.1))
  have hh : Expected volume A (K*scale γ) := by
    refine Fisher.Temporal.joint ((hm.comp measurable_fst).mul ((hp.comp measurable_snd).mul
      (hg.measurable.comp (measurable_snd.add measurable_fst))))
      (fun _ => mul_nonneg (localPower_nonneg _ _) (mul_nonneg (hn _) (hg.nonneg _))) hi ?_
    filter_upwards with z
    rw [mul_comm]
    exact (h z).scale (localPower_nonneg _ _)
  have ht : MeasurePreserving (fun p : Pair => (p.2-p.1,p.1)) volume volume :=
    (measurePreserving_sub_prod _ _).comp Measure.measurePreserving_swap
  have he (p : Pair) : A (p.2-p.1,p.1) =
      localPower γ (p.1-p.2) * (P p.1 * g p.2) := by
    simp only [A,add_sub_cancel]
    unfold localPower
    rw [norm_sub_rev]
  simp_rw [← he]
  exact ⟨ht.integrable_comp_of_integrable hh.integrable,
    (integral_preserving ht hh.integrable.aestronglyMeasurable).trans_le hh.le⟩

end Modulus

end Continuation.Viscosity
end FengWangKac.Boltzmann
