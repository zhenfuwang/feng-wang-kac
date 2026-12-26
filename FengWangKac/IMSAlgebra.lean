import FengWangKac.SmoothPartition
import FengWangKac.FluxRewriteScore
import FengWangKac.Dissipation

/-!
# Score and quadratic identities for the IMS partition

The localized score is defined everywhere, including at zeros of the
cutoff. A smooth nonnegative cutoff has zero gradient there, so the
weighted score identities hold pointwise without a positivity condition.
-/

noncomputable section

open MeasureTheory Real Finset
open scoped InnerProductSpace ContDiff

namespace FengWangKac

variable {N : ℕ} {ρ σ : Configuration N → ℝ} {f : Velocity → ℝ} {δ C : ℝ}

/-- Logarithmic score after multiplication of the density by the square
of the cutoff. Values on the zero set of the cutoff have no effect. -/
def imsScore (ρ : Configuration N → ℝ) (P : Configuration N → Configuration N)
    (V : Configuration N) (i : Fin N) : Velocity :=
  P V i + (2 / ρ V) • particleGradient ρ i V

theorem imsScore_square (ρ : Configuration N → ℝ) (P : Configuration N → Configuration N)
    (V : Configuration N) (i : Fin N) :
    ρ V ^ 2 • imsScore ρ P V i =
      ρ V ^ 2 • P V i + (2 * ρ V) • particleGradient ρ i V := by
  rw [imsScore, smul_add, smul_smul]
  by_cases hz : ρ V = 0
  · simp [hz]
  rw [show ρ V ^ 2 * (2 / ρ V) = 2 * ρ V by field_simp]

private theorem imsScore_smul (hr : ∀ V, 0 ≤ ρ V) (P : Configuration N → Configuration N)
    (V : Configuration N) :
    ρ V • imsScore ρ P V = ρ V • P V + (2 : ℝ) • (fun i => particleGradient ρ i V) := by
  funext i
  simp only [Pi.smul_apply, Pi.add_apply, imsScore, smul_add, smul_smul]
  by_cases hz : ρ V = 0
  · have hm : IsLocalMin (fun x => ρ (Function.update V i x)) (V i) := by
      apply Filter.Eventually.of_forall
      intro x
      simp only [Function.update_eq_self, hz]
      exact hr _
    simp [particleGradient, gradient, hm.fderiv_eq_zero, hz]
  rw [mul_div_cancel₀ _ hz]

theorem ims_particleGradient_square (hr : Differentiable ℝ ρ)
    (V : Configuration N) (i : Fin N) :
    particleGradient (ρ * ρ) i V = (2 * ρ V) • particleGradient ρ i V := by
  rw [particleGradient_mul (hr V) (hr V), two_mul, add_smul]

namespace SmoothPartition

theorem gradient_cancel (s : SmoothPartition f δ C ρ σ) (V : Configuration N) (i : Fin N) :
    ρ V • particleGradient ρ i V + σ V • particleGradient σ i V = 0 := by
  have hr := s.smooth₀.differentiable (by simp)
  have ht := s.smooth₁.differentiable (by simp)
  have he : ρ * ρ + σ * σ = fun _ => 1 := by
    funext W
    simpa [sq] using s.square_sum W
  have hsum : particleGradient (ρ * ρ + σ * σ) i V =
      particleGradient (ρ * ρ) i V + particleGradient (σ * σ) i V := by
    have ha := (hr V).mul (hr V)
    have hb := (ht V).mul (ht V)
    rw [particleGradient_eq (ha.add hb), particleGradient_eq ha, particleGradient_eq hb,
      fderiv_add ha hb, ContinuousLinearMap.add_comp, map_add]
  rw [he, ims_particleGradient_square hr, ims_particleGradient_square ht] at hsum
  have hz : particleGradient (fun _ : Configuration N => 1) i V = 0 := by
    simp [particleGradient, gradient]
  rw [hz, mul_smul, mul_smul, ← smul_add] at hsum
  exact (smul_eq_zero.mp hsum.symm).resolve_left (by norm_num)

theorem score_balance (s : SmoothPartition f δ C ρ σ) (P : Configuration N → Configuration N)
    (V : Configuration N) (i : Fin N) :
    ρ V ^ 2 • imsScore ρ P V i + σ V ^ 2 • imsScore σ P V i = P V i := by
  rw [imsScore_square, imsScore_square, add_add_add_comm, ← add_smul, s.square_sum, one_smul,
    mul_smul, mul_smul, ← smul_add, s.gradient_cancel, smul_zero, add_zero]

end SmoothPartition

private theorem coulomb_affine (z p q : Velocity) (a b : ℝ) :
    coulomb z (a • p + b • q) = a • coulomb z p + b • coulomb z q := by
  simp only [coulomb, inner_add_right, real_inner_smul_right, div_eq_mul_inv]
  module

private theorem coulomb_scale (z p : Velocity) (a : ℝ) : coulomb z (a • p) = a • coulomb z p := by
  simpa using coulomb_affine z p p a 0

theorem ims_pairCost_smul (V p : Configuration N) (a : ℝ) (i j : Fin N) :
    pairCost V (a • p) i j = a ^ 2 * pairCost V p i j := by
  simp only [pairCost, Pi.smul_apply, ← smul_sub, coulomb_scale, real_inner_smul_left,
    real_inner_smul_right]
  ring

theorem ims_collisionForm_smul (V p : Configuration N) (a : ℝ) :
    collisionForm V (a • p) = a ^ 2 * collisionForm V p := by
  simp only [collisionForm, ims_pairCost_smul, ← mul_sum, mul_div_assoc]

private theorem pairCost_expand (V p q : Configuration N) (r : ℝ) (i j : Fin N) :
    pairCost V (r • p + (2 : ℝ) • q) i j =
      r ^ 2 * pairCost V p i j +
      4 * ⟪r • q i - r • q j, coulomb (V i - V j) (p i - p j)⟫_ℝ +
      4 * pairCost V q i j := by
  have he : ⟪p i - p j, coulomb (V i - V j) (q i - q j)⟫_ℝ =
      ⟪q i - q j, coulomb (V i - V j) (p i - p j)⟫_ℝ := by
    rw [coulomb_symmetric, real_inner_comm]
  simp only [pairCost, Pi.add_apply, Pi.smul_apply, add_sub_add_comm, ← smul_sub,
    coulomb_affine, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, he]
  ring

theorem SmoothPartition.pairCost_balance (s : SmoothPartition f δ C ρ σ)
    (P : Configuration N → Configuration N) (V : Configuration N) (i j : Fin N) :
    ρ V ^ 2 * pairCost V (imsScore ρ P V) i j + σ V ^ 2 * pairCost V (imsScore σ P V) i j =
    pairCost V (P V) i j + 4 * (pairCost V (fun k => particleGradient ρ k V) i j +
      pairCost V (fun k => particleGradient σ k V) i j) := by
  rw [← ims_pairCost_smul, ← ims_pairCost_smul, imsScore_smul s.nonneg₀,
    imsScore_smul s.nonneg₁, pairCost_expand, pairCost_expand]
  have hz : ⟪ρ V • particleGradient ρ i V - ρ V • particleGradient ρ j V,
      coulomb (V i - V j) (P V i - P V j)⟫_ℝ +
      ⟪σ V • particleGradient σ i V - σ V • particleGradient σ j V,
      coulomb (V i - V j) (P V i - P V j)⟫_ℝ = 0 := by
    rw [← inner_add_left, sub_add_sub_comm, s.gradient_cancel, s.gradient_cancel, sub_self,
      inner_zero_left]
  linarith only [hz, congrArg (fun x : ℝ => x * pairCost V (P V) i j) (s.square_sum V)]

/-- Pointwise cancellation of the mixed terms, with the exact coefficient four. -/
theorem SmoothPartition.collision_balance (s : SmoothPartition f δ C ρ σ)
    (P : Configuration N → Configuration N) (V : Configuration N) :
    ρ V ^ 2 * collisionForm V (imsScore ρ P V) + σ V ^ 2 * collisionForm V (imsScore σ P V) =
    collisionForm V (P V) + 4 * (collisionForm V (fun k => particleGradient ρ k V) +
      collisionForm V (fun k => particleGradient σ k V)) := by
  simp only [collisionForm, ← mul_div_assoc, ← add_div, mul_sum, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => s.pairCost_balance P V i j

end FengWangKac
