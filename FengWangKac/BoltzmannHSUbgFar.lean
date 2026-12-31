import FengWangKac.BoltzmannHSUbgRadial

/-! # Continuity of the large-speed angular average in total variation -/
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

theorem rim_power (hq : γ ≤ q) (hρ : 0 < ρ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    rim ρ x (x^γ * y) ≤ ρ^(γ-q) * (x^q*y) := by
  unfold rim
  split
  · rename_i h
    have hr := Real.rpow_le_rpow_of_nonpos hρ h (sub_nonpos.mpr hq)
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hy
    exact le_trans (by rw [← Real.rpow_add (hρ.trans_le h),sub_add_cancel])
      (mul_le_mul_of_nonneg_right hr (Real.rpow_nonneg hx q))
  positivity

theorem rim_partner (hf : Measurable f) (hn : ∀ y, 0 ≤ f y)
    (hi : Expected volume f B) (w : Velocity) (hγ : γ ≤ 0) (hρ : 0 < ρ) :
    Expected (spinLaw γ) (fun X => rim ρ |X.1| (f (partner w X))) (ρ^γ*B) := by
  let G := fun z : Velocity => rim ρ ‖z‖ (f (w-z))
  have hm : Measurable G :=
    rim_meas _ measurable_id.norm (hf.comp (measurable_const.sub measurable_id))
  have hh : Expected (powerLaw γ) G (ρ^γ*B) := by
    rw [powerLaw_expected]
    have hp : Expected volume (fun z => f (w-z)) B := by
      refine ⟨(integrable_comp_sub_left _ w).mpr hi.integrable,?_⟩
      rw [integral_sub_left_eq_self]
      exact hi.le
    refine (hp.scale (Real.rpow_nonneg hρ.le _)).mono
      ((measurable_id.norm.pow_const _).mul hm) (fun _ =>
        mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (rim_nn _ _ (hn _))) ?_
    intro z
    have he := rim_power hγ hρ (norm_nonneg z) (hn (w-z))
    simp only [sub_zero,rpow_zero,one_mul] at he
    simpa only [G,rim,mul_ite,mul_zero] using he
  simpa only [G,spoke_norm,partner] using spinLaw_expected γ 0 hm hh

theorem rim_post (hf : Measurable f) (hn : ∀ y, 0 ≤ f y)
    (hi : Expected volume f B) (w : Velocity)
    (hγ : VerySoft γ) (hρ : 0 < ρ) (hs : FoldAngle s) :
    Expected (spinLaw γ) (fun X => rim ρ |X.1| (f (partner w X - kick s X)))
      (2*((ρ/2)^γ*B)) := by
  have hj := rim_partner hf hn hi w hγ.nonpos (half_pos hρ)
  have hb := (integral_nonneg fun _ => rim_nn _ _ (hn _)).trans hj.le
  obtain ⟨T,hT,hr,_,hP⟩ := gain_transform hs.half_pos γ
  have hm : Measurable (fun X : Spin => rim ρ |X.1| (f (partner w X - kick s X))) :=
    rim_meas ρ measurable_fst.abs
      (hf.comp ((continuous_partner continuous_const continuous_id).sub
        (continuous_kick continuous_const continuous_id)).measurable)
  refine (gain_upper_expected hT hj hm (fun _ => rim_nn _ _ (hn _))
    (zero_le_one.trans (hs.gain_ge hγ)) zero_le_one ?_).trans ?_
  · intro X
    rw [hr,hP,one_mul]
    by_cases hh : ρ ≤ |X.1|
    · have hl : ρ/2 ≤ |cos (s/2)*X.1| := by
        rw [abs_mul,abs_of_pos hs.half_pos]
        linarith only [mul_le_mul hs.half_lower hh hρ.le hs.half_pos.le]
      rw [rim,rim,if_pos hh,if_pos hl]
    rw [rim,if_neg hh]
    exact rim_nn _ _ (hn _)
  rw [one_mul]
  exact mul_le_mul_of_nonneg_right (hs.gain_le hγ) hb

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
