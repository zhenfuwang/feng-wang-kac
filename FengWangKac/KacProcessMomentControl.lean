import FengWangKac.KacProcessRateSplit

/-! # One integrable remainder controlling both increment balances -/

noncomputable section
open MeasureTheory Filter Real Set
open scoped ContDiff Topology ENNReal

namespace FengWangKac.KacProcess
open ParticleFisher

variable {N : ℕ} {a : InitialBounds} {W R : RadialWeight N}
variable {f g φ : Configuration N → ℝ} {F G : ℝ → Configuration N → ℝ}
variable {μ ν : Measure (Configuration N)} {t s r c B : ℝ} {A D : Set (Configuration N)}
variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {X Y : ℝ → Ω → Configuration N}
variable {hn : 0 < N} {H : Ω → ℝ} {U : Set Ω}
open KacDiffusion Finset Metric Sharp.Difference
variable {z : Velocity} {V : Configuration N} {δ C K D : ℝ}
  {i j : Fin N} {k : Fin 3} {S : Set (Configuration N)}

structure MomentControl (W : RadialWeight N) (φ : Configuration N → ℝ)
    (C : ℝ) (g : Configuration N → ℝ) : Prop where
  nonneg : 0 ≤ C
  integrable : Integrable g W.law
  square : ∀ V U, squareRate φ (φ U) V ≤ g V
  fourth : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ V U, fourthRate φ (φ U) V ≤
    C * (δ⁻¹)^3 * (φ V - φ U)^2 + δ * g V

theorem split_fourth_scalar {a b u v : ℝ} (hu : |u| ≤ K) (hv : |v| ≤ K)
    (hd : 0 < δ) (hC : 0 ≤ C) (hb : 0 ≤ b) (ha : |a| ≤ C*(δ⁻¹)^3 + δ*b) :
    (u-v)^2*a ≤ C*(δ⁻¹)^3*(u-v)^2 + δ * (C+b+(2*K)^2*b) := by
  have h : (u - v)^2 ≤ (2*K)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by rw [two_mul]; exact add_le_add hu hv)) _
  have hx := mul_le_mul_of_nonneg_right h (mul_nonneg hd.le hb)
  refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans ha) (sq_nonneg _)).trans ?_
  linarith only [hx,mul_nonneg hd.le (add_nonneg hC hb)]

theorem moment_control (W : RadialWeight N) (hn : 0 < N)
    (hc : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) : ∃ C g, MomentControl W φ C g := by
  obtain ⟨K,hK⟩ := hk.exists_bound_of_continuous hc.continuous
  simp only [Real.norm_eq_abs] at hK
  have hp := (abs_nonneg _).trans (hK 0)
  obtain ⟨C,hC,g,hg,pg,bg⟩ := split_envelope W hn hc hk hp
  have hi : Integrable (fun V => C + g V + (2*K)^2*g V) W.law := by
    exact ((integrable_const C).add hg).add (hg.const_mul ((2*K)^2))
  refine ⟨C,_,hC,hi,?_,?_⟩
  · intro V U
    have he := bg 1 zero_lt_one le_rfl V
    simp only [inv_one,one_pow,mul_one,one_mul] at he
    exact (square_bound φ (hK U) V).trans (((le_abs_self _).trans he).trans
      (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (pg V))))
  intro δ hd he V U
  exact (fourth_bound (hK V) (hK U)).trans
    (split_fourth_scalar (hK V) (hK U) hd hC (pg V) (bg δ hd he V))

end FengWangKac.KacProcess
