import FengWangKac.BoltzmannHSUbdChaos

/-! # A signed transfer row controlled by angular variation of the density -/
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

def bend (f : Velocity → ℝ) (w : Velocity) (s : ℝ) (X : Spin) :=
  |f (partner w X - kick s X) - f (partner w X)|

theorem bend_meas (hf : Measurable f) (w : Velocity) (s : ℝ) :
    Measurable (bend f w s) := by
  have hp := continuous_partner (continuous_const (y := w)) (continuous_id (X := Spin))
  exact ((hf.comp (hp.sub (continuous_kick continuous_const continuous_id)).measurable).sub
    (hf.comp hp.measurable)).abs

def rowKick (f ψ : Velocity → ℝ) (δ : ℝ) (w : Velocity) (s : ℝ) (X : Spin) :=
  mask δ s X.1 * (f (partner w X) * (ψ (partner w X - kick s X) - ψ (partner w X)))

theorem masked_density (hf : Density f) (hγ : VerySoft γ) (hd : 0 < δ)
    (w : Velocity) (s : ℝ) :
    Integrable (fun X : Spin => mask δ s X.1 * f (partner w X)) (spinLaw γ) := by
  have hi := (partner_volume γ w hf.measurable hf.integrable).1
  refine (hi.const_mul ((δ^(-γ))⁻¹)).mono' ((mask_measurable _ _).mul
    (hf.measurable.comp (continuous_partner continuous_const continuous_id).measurable)
      ).aestronglyMeasurable (ae_of_all _ fun X => ?_)
  dsimp only
  rw [Real.norm_of_nonneg (mul_nonneg (mask_range _ _ _).1 (hf.nonneg _)),
    ← mul_assoc,Spread.weight]
  refine mul_le_mul_of_nonneg_right ?_ (hf.nonneg _)
  unfold Appendix.mask
  split
  · rename_i h
    exact one_le_inv_mul₀ (Real.rpow_pos_of_pos hd _) |>.mpr
      (Real.rpow_le_rpow hd.le h.2 (by linarith [hγ.2]))
  positivity

theorem rowKick_lower (hf : Density f) (ha : UnitTest ψ) (hγ : VerySoft γ)
    (hd : 0 < δ) (hs : FoldAngle s) (ht : Expected (spinLaw γ) (bend f w s) B) :
    -B ≤ ∫ X, rowKick f ψ δ w s X ∂spinLaw γ := by
  let m := fun X : Spin => mask δ s X.1 * f (partner w X)
  let Z := fun X : Spin => ψ (partner w X) * m X
  let Y := fun X : Spin => ψ (partner w X - kick s X) * m X
  have hi : Integrable m (spinLaw γ) := masked_density hf hγ hd w s
  have hp := continuous_partner (continuous_const (y := w)) (continuous_id (X := Spin))
  have hiZ : Integrable Z (spinLaw γ) := hi.bdd_mul
    (ha.meas.comp hp.measurable).aestronglyMeasurable ⟨1,fun _ => ha.abs_le _⟩
  have hiY : Integrable Y (spinLaw γ) := hi.bdd_mul
    (ha.meas.comp (hp.sub (continuous_kick continuous_const continuous_id)).measurable
      ).aestronglyMeasurable ⟨1,fun _ => ha.abs_le _⟩
  obtain ⟨T,hT,hr,_,hP⟩ := gain_transform hs.half_pos γ
  have hj := hiZ.smul_measure (c := ENNReal.ofReal (gainFactor γ s)) ENNReal.ofReal_ne_top
  have he := integral_preserving hT hj.aestronglyMeasurable
  rw [integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal (zero_le_one.trans (hs.gain_ge hγ))] at he
  have hm : 0 ≤ ∫ X, Z X ∂spinLaw γ := integral_nonneg fun X =>
    mul_nonneg (ha.range _).1 (mul_nonneg (mask_range _ _ _).1 (hf.nonneg _))
  have hu : (∫ X, Z X ∂spinLaw γ) ≤ (∫ X, Y X + bend f w s X ∂spinLaw γ) := by
    refine (le_mul_of_one_le_left hm (hs.gain_ge hγ)).trans (he.symm.trans_le ?_)
    refine integral_mono (hT.integrable_comp_of_integrable hj) (hiY.add ht.integrable) fun X => ?_
    simp only [Z,Y,m,hr,hP]
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mask_scaled _ _ _) (hf.nonneg _)) (ha.range _).1) ?_
    rw [← sub_le_iff_le_add',← mul_sub,← mul_sub,← mul_assoc]
    have hb := mul_le_mul (ha.range (partner w X - kick s X)).2 (mask_range δ s X.1).2
      (mask_range _ _ _).1 zero_le_one
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg (ha.range _).1
      (mask_range _ _ _).1)).trans (mul_le_of_le_one_left (abs_nonneg _) (hb.trans_eq (one_mul _)))
  rw [integral_add hiY ht.integrable] at hu
  have heq : rowKick f ψ δ w s = fun X => Y X - Z X := by
    funext X
    unfold rowKick Y Z m
    ring
  rw [heq,integral_sub hiY hiZ]
  linarith only [hu,ht.le]

theorem rowKick_bound (hf : Density f) (ha : UnitTest ψ) (hγ : VerySoft γ)
    (hd : 0 < δ) (hs : FoldAngle s) (ht : Expected (spinLaw γ) (bend f w s) B) :
    ‖∫ X, rowKick f ψ δ w s X ∂spinLaw γ‖ ≤ B := by
  rw [Real.norm_eq_abs,abs_le]
  refine ⟨rowKick_lower hf ha hγ hd hs ht,?_⟩
  have hc : UnitTest (fun v => 1 - ψ v) :=
    ⟨measurable_const.sub ha.meas,fun v => ⟨sub_nonneg.mpr (ha.range _).2,
      sub_le_self _ (ha.range _).1⟩⟩
  have hh := rowKick_lower hf hc hγ hd hs ht
  have heq : rowKick f (fun v => 1-ψ v) δ w s = fun X => -rowKick f ψ δ w s X := by
    funext X
    unfold rowKick
    ring
  rw [heq,integral_neg,neg_le_neg_iff] at hh
  exact hh

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
