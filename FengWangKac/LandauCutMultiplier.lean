import FengWangKac.LandauCutSecond

/-! # Spatial cutoffs with derivative bounds independent of the radius -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {S : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Cut

open Walk
variable {seq : ℕ → Velocity → ℝ} {φ : ℕ → ℕ} {ι : Type*} [Fintype ι]

theorem cutoff_dilate (hr : 0 < R) :
    bernsteinCutoff R = fun x => bernsteinCutoff 1 (R⁻¹ • x) := by
  funext x
  simp [bernsteinCutoff,radialProfile,norm_smul,abs_of_pos hr,mul_pow,div_eq_inv_mul]

theorem cutoff_bound (n : ℕ) : ∃ K : ℝ, 0 < K ∧ ∀ R ≥ (1:ℝ), ∀ I : Word,
    I.length ≤ n → ∀ x, |partialD I (bernsteinCutoff R) x| ≤ K := by
  have hs : Supported (bernsteinCutoff 1) (2*1) := fun _ => cutoff_zero zero_lt_one
  obtain ⟨K,hK,hk⟩ := hs.bound (bernsteinCutoff_smooth _) n
  refine ⟨K,hK,?_⟩
  intro R hr I hi x
  have hR := zero_lt_one.trans_le hr
  rw [cutoff_dilate hR,dilation_word (bernsteinCutoff_smooth _),abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ R⁻¹^I.length)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (by positivity)
    (inv_le_one_of_one_le₀ hr))).trans ((component hi _ _).trans (hk _))

theorem cut_decay (ha : 0 < A) (n : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ ⦃R f⦄, 1 ≤ R → ContDiff ℝ ∞ f → LocalDecay (2*R) n 3 A f →
      Decay n 3 K (fun x => bernsteinCutoff R x * f x) := by
  obtain ⟨B,hB,hb⟩ := cutoff_bound n
  refine ⟨2^n*(B*A),by positivity,?_⟩
  intro R f hr hf hl I hi x
  have hR := zero_lt_one.trans_le hr
  have hw := weight_pos 3 x
  rcases le_or_gt ‖x‖ (2*R) with hx|hx
  · rw [mul_assoc,mul_assoc B]
    refine product_bound (bernsteinCutoff_smooth _) hf hi (by positivity) ?_
    intro J L h
    exact mul_le_mul (hb _ hr J (by omega) x)
      (hl L (by omega) x hx) (abs_nonneg _) hB.le
  have hs : Supported (fun y => bernsteinCutoff R y * f y) (2*R) := by
    intro y hy
    simp [cutoff_zero hR hy]
  rw [hs.word I _ hx,abs_zero]
  positivity

end Cut

end Landau

end FengWangKac
