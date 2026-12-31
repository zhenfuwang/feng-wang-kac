import FengWangKac.BoltzmannHSUapTail

/-! # Reversal in the exterior speed band for bounded reversible rates -/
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

def impact (ψ : Velocity → ℝ) (e : Event) := ψ (after e).1 - ψ (before e).1

def flow (W : Rate) (h ψ : Velocity → ℝ) :=
  ∫ e, impact ψ e * product h h (before e) ∂W.law

def returned (h ψ : Velocity → ℝ) (δ : ℝ) (e : Event) :=
  (remote δ (relative (before e)) * ψ (after e).1) * product h h (before e)

def debit (h ψ : Velocity → ℝ) (δ : ℝ) (e : Event) :=
  -(impact ψ e * product h h (before e)) +
    (returned h ψ δ e - returned h ψ δ (reversal e))

theorem before_meas : Measurable before := measurable_fst

theorem after_meas : Measurable after := by
  rw [show after = before ∘ reversal from funext fun x => (before_reverse x).symm]
  exact measurable_fst.comp reversal.measurable

theorem impact_meas (hm : Measurable ψ) : Measurable (impact ψ) :=
  (hm.comp after_meas.fst).sub (hm.comp measurable_fst.fst)

theorem impact_bound (ha : UnitTest ψ) (e : Event) : ‖impact ψ e‖ ≤ 1 := by
  rw [impact,Real.norm_eq_abs]
  obtain ⟨h₀,h₁⟩ := ha.range (after e).1
  obtain ⟨h₂,h₃⟩ := ha.range (before e).1
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem flow_int (hw : W.pair.Bounded R) (hi : Integrable f) (hj : Integrable g)
    (ha : UnitTest ψ) :
    Integrable (fun e => impact ψ e * product f g (before e)) W.law := by
  have hp : Integrable (product f g) := hi.mul_prod hj
  exact (hw.source hp).bdd_mul (impact_meas ha.meas).aestronglyMeasurable ⟨1,impact_bound ha⟩

theorem returned_int (hw : W.pair.Bounded R) (hi : Integrable h) (ha : UnitTest ψ) (δ : ℝ) :
    Integrable (returned h ψ δ) W.law := by
  have hp : Integrable (product h h) := hi.mul_prod hi
  have hm := ((remote_meas δ).comp ((show Measurable relative by unfold relative; fun_prop).comp
    before_meas)).mul (ha.meas.comp after_meas.fst)
  refine (hw.source hp).bdd_mul hm.aestronglyMeasurable ⟨1,fun e => ?_⟩
  rw [Real.norm_of_nonneg (mul_nonneg (remote_nn _ _) (ha.range _).1)]
  exact mul_le_one₀ (remote_le _ _) (ha.range _).1 (ha.range _).2

theorem return_trick {G E : Event → ℝ} (h₁ : Integrable E W.law)
    (h₃ : Integrable G W.law) :
    Integrable (fun e => -G e + (E e - E (reversal e))) W.law ∧
      (∫ e, -G e + (E e - E (reversal e)) ∂W.law) = -(∫ e, G e ∂W.law) := by
  have h₂ : Integrable (fun e => E (reversal e)) W.law :=
    W.reverse_preserving.integrable_comp_of_integrable h₁
  have h₄ : Integrable (fun e => -G e) W.law := h₃.neg
  have he : (∫ e, E (reversal e) ∂W.law) = ∫ e, E e ∂W.law :=
    W.reverse_preserving.integral_comp' E
  refine ⟨h₄.add'' (h₁.sub' h₂),?_⟩
  rw [integral_add h₄ (h₁.sub' h₂),integral_sub h₁ h₂,he,sub_self,add_zero,integral_neg]

theorem debit_integral (hw : W.pair.Bounded R) (hi : Integrable h) (ha : UnitTest ψ) (δ : ℝ) :
    Integrable (debit h ψ δ) W.law ∧
    (∫ e, debit h ψ δ e ∂W.law) = -flow W h ψ :=
  return_trick (returned_int hw hi ha δ) (flow_int hw hi hi ha)

theorem debit_le (hh : ∀ v, 0 ≤ h v) (ha : UnitTest ψ) (δ : ℝ) (e : Event) :
    debit h ψ δ e ≤ charge ψ h δ e := by
  have hr : remote δ (relative (before (reversal e))) = remote δ (relative (before e)) := by
    have he : ‖relative (before (reversal e))‖ = ‖relative (before e)‖ := reverse_speed e
    rw [remote,he,remote]
  have hn : 0 ≤ product h h (before e) := mul_nonneg (hh _) (hh _)
  rw [debit,returned,returned,hr,before_reverse,after_reverse,impact,
    charge,remoteLoss,nearLoss,difference]
  rcases lt_or_ge ‖relative (before e)‖ δ with hd|hd
  · simp only [remote,close,if_neg (not_le.mpr hd),if_pos hd,zero_mul,one_mul,zero_add,sub_zero,
      add_zero]
    exact le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hn)
  simp only [remote,close,if_pos hd,if_neg (not_lt.mpr hd),zero_mul,one_mul,add_zero]
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (ha.range _).1)

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
