import FengWangKac.BoltzmannHSUayDeficit

/-! # Kato inequality and a single transfer row of the reference density -/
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

def row (W : Rate) (f ψ : Velocity → ℝ) (w : Velocity) :=
  ∫ v, f v * pairStep W ψ (v,w)

def transfer (W : Rate) (f h ψ : Velocity → ℝ) :=
  ∫ w, (f w-h w) * row W f ψ w

def RowBound (W : Rate) (f : Velocity → ℝ) (B : ℝ) :=
  ∀ ψ, UnitTest ψ → ∀ w, ‖row W f ψ w‖ ≤ B

theorem transfer_bound (hr : RowBound W f B) (hf : Density f) (hh : Density h)
    (ha : UnitTest ψ) : transfer W f h ψ ≤ B * velocityL1 f h := by
  have hi := (density_difference hf hh).integrable.const_mul B
  rw [transfer,velocityL1,← integral_const_mul]
  refine le_trans (b := ‖∫ w, (f w-h w)*row W f ψ w‖)
    (by rw [Real.norm_eq_abs]; exact le_abs_self _)
    (norm_integral_le_of_norm_le hi (ae_of_all _ fun w => ?_))
  rw [norm_mul,Real.norm_eq_abs (f w-h w),mul_comm]
  exact mul_le_mul_of_nonneg_right (hr ψ ha w) (abs_nonneg _)

theorem transfer_pair (hw : W.pair.Bounded R) (hf : Density f) (hh : Density h)
    (ha : UnitTest ψ) :
    (∫ p, product f (fun x => f x - h x) p * pairStep W ψ p) = transfer W f h ψ := by
  have hi := pairStep_int hw ha hf.integrable (hf.integrable.sub' hh.integrable)
  rw [Measure.volume_eq_prod,integral_prod_symm _ hi,transfer]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [product,row,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ => by ring)

theorem first_pair (hw : W.pair.Bounded R) (hf : Density f) (hh : Density h)
    (ha : UnitTest ψ) :
    (∫ p, product (fun x => f x - h x) h p * pairStep W ψ p) ≤
      R * ∫ v, deficit f h ψ v := by
  have hi := pairStep_int hw ha (hf.integrable.sub' hh.integrable) hh.integrable
  have hj := (deficit_int hf hh ha).mul_prod hh.integrable
  refine (integral_mono hi (hj.const_mul R) fun p => ?_).trans_eq ?_
  · exact (le_of_eq (by unfold product; ring)).trans
      ((mul_le_mul_of_nonneg_right (point_kato hw ha p (f p.1-h p.1))
        (hh.nonneg p.2)).trans_eq (mul_assoc _ _ _))
  rw [integral_const_mul,Measure.volume_eq_prod,integral_prod_mul,hh.mass,mul_one]

theorem kato (hw : W.pair.Bounded R) (hf : Density f) (hh : Density h)
    (ha : UnitTest ψ) :
    flow W f ψ - flow W h ψ ≤ (∫ v, deficit f h ψ v) * R + transfer W f h ψ := by
  have hi := pairStep_int hw ha hf.integrable hf.integrable
  have hj := pairStep_int hw ha hh.integrable hh.integrable
  have hk := pairStep_int hw ha (hf.integrable.sub' hh.integrable) hh.integrable
  have hl := pairStep_int hw ha hf.integrable (hf.integrable.sub' hh.integrable)
  rw [pairStep_integral (show Integrable (motion f ψ) W.law from
      flow_int hw hf.integrable hf.integrable ha),
    pairStep_integral (show Integrable (motion h ψ) W.law from
      flow_int hw hh.integrable hh.integrable ha),← integral_sub hi hj,
    mul_comm _ R,← transfer_pair hw hf hh ha]
  refine le_trans ?_ (add_le_add_right (first_pair hw hf hh ha) _)
  rw [← integral_add hk hl]
  exact le_of_eq (integral_congr_ae (ae_of_all _ fun _ => by simp only [product]; ring))

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
