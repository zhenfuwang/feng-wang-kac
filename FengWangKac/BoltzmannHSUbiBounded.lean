import FengWangKac.BoltzmannHSUbhCriterion
import FengWangKac.BoltzmannMorreyLoss

/-! # An integrable peak criterion using the inherited inverse-square bound -/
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

theorem InverseBound.potential (hi : InverseBound f I) :
    PotentialBound (-2) f I := by
  intro w
  have he := expectedReflection (hi w) w
  have hh (z : Velocity) : inverse (w-z-w) = ‖z‖ ^ (-2 : ℝ) := by
    rw [show w-z-w = -z by abel,inverse,norm_neg,Real.rpow_neg (norm_nonneg _),Real.rpow_two]
  simp only [hh] at he
  exact he

theorem bounded_potential (hf : Density f) (hi : InverseBound f I)
    (hκ : κ ∈ Ioo (0:ℝ) 1) (hL : 0 < L) (h : ∀ᵐ z ∂volume, f z ≤ L) :
    PotentialBound (-2-κ) f ((Morrey.price (-2-κ) + I)*L^κ) := by
  intro w
  have hq : VerySoft (-2-κ) := ⟨by linarith [hκ.2],by linarith [hκ.1]⟩
  have hr : 0 < L⁻¹ := inv_pos.mpr hL
  have hn := (Morrey.scaled_price hq hr).scale
    (show 0 ≤ L * (L⁻¹)^(-2-κ) by positivity)
  have hu := (hi.potential w).scale (Real.rpow_nonneg hL.le κ)
  have hm : Measurable (potential (-2-κ) f w) :=
    (measurable_id.norm.pow_const _).mul (hf.measurable.comp (measurable_const.sub measurable_id))
  refine ((hn.add hu).mono_ae hm (ae_of_all _ fun _ => mul_nonneg
    (Real.rpow_nonneg (norm_nonneg _) _) (hf.nonneg _)) ?_).trans ?_
  · filter_upwards [(volume.measurePreserving_sub_left w).quasiMeasurePreserving.ae h] with z hz
    by_cases h' : ‖z‖ < L⁻¹
    · exact le_add_of_le_of_nonneg (Morrey.local_loss hr hz h' _)
        (mul_nonneg (Real.rpow_nonneg hL.le _) (mul_nonneg
          (Real.rpow_nonneg (norm_nonneg _) _) (hf.nonneg _)))
    have hh := le_of_not_gt h'
    have hz' := hr.trans_le hh
    refine le_add_of_nonneg_of_le (mul_nonneg (by positivity) (localPower_nonneg _ _)) ?_
    rw [potential,potential,sub_eq_add_neg,Real.rpow_add hz',← mul_assoc (L^κ), mul_comm (L^κ)]
    have hk := Real.rpow_le_rpow_of_nonpos hr hh (neg_nonpos.mpr hκ.1.le)
    rw [Real.inv_rpow hL.le,← Real.rpow_neg hL.le,neg_neg] at hk
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk
      (Real.rpow_nonneg (norm_nonneg _) _)) (hf.nonneg _)
  have he : L * (L⁻¹)^(-2-κ) * (L⁻¹)^3 = L^κ := by
    rw [Real.inv_rpow hL.le,← Real.rpow_neg hL.le,mul_comm L,← Real.rpow_add_one hL.ne',
      ← Real.rpow_natCast,Real.inv_rpow hL.le,← Real.rpow_neg hL.le,← Real.rpow_add hL]
    ring_nf
  rw [← mul_assoc,he]
  exact le_of_eq (by ring)

def PeakControl (A : ℝ) (u : ℝ → Velocity → ℝ) :=
  ∀ T ≥ (0:ℝ), ∃ Z : ℝ → ℝ,
    IntegrableOn (fun t => (Z t)^A) (Ioc 0 T) ∧
    ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) T), 0 < Z t ∧ ∀ᵐ v ∂volume, u t v ≤ Z t

theorem PeakControl.potential (hp : PeakControl A u) (H : S.Limit φ u)
    (hκ : κ ∈ Ioo (0:ℝ) 1) : PotentialControl A κ u := by
  intro T hT
  obtain ⟨Z,hi,hh⟩ := hp T hT
  have hn : 0 ≤ Fisher.information f :=
    (integral_nonneg (fun _ => mul_nonneg (inverse_nn _) ((H.density 0 le_rfl).nonneg _))).trans
      (inverse_of_limit H le_rfl 0).le
  refine ⟨_,add_nonneg (Morrey.price_nonneg (-2-κ)) hn,Z,hi,?_⟩
  filter_upwards [hh,ae_restrict_mem measurableSet_Ioc] with t ht h
  exact ⟨ht.1,bounded_potential (H.density t h.1.le) (inverse_of_limit H h.1.le) hκ ht.1 ht.2⟩

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
