import FengWangKac.LandauCutLocalPower

/-! # Choosing the two spatial factors for positive-time smoothing -/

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

def topCutoff (r : ℝ) (x : Velocity) := weightedCutoff 1 (bernsteinCutoff r) x ^ 2

theorem top_smooth (r : ℝ) : ContDiff ℝ ∞ (topCutoff r) :=
  (weightedCutoff_smooth 1 (bernsteinCutoff_smooth r)).pow 2

theorem top_value (r : ℝ) (x : Velocity) :
    topCutoff r x = bernsteinCutoff r x ^ 2 * weight 2 x := by
  rw [topCutoff,weighted_value,mul_pow,← square_weight]

theorem top_contact (h : bernsteinCutoff r x = 0) : topCutoff r x = 0 := by
  rw [top_value,h]
  norm_num

theorem top_inside (hr : 0 < r) (hx : ‖x‖ ≤ r) : topCutoff r x = weight 2 x := by
  rw [top_value,bernsteinCutoff_one hr hx,one_pow,one_mul]

theorem two_localizers (hl : 0 < L) :
    ∃ K : ℝ, 0 < K ∧ ∀ ⦃r S x⦄, 1 ≤ r → frameTrace S ≤ L → 0 < bernsteinCutoff r x →
      Localizer K 1 S (bernsteinCutoff r) x ∧
      Localizer K (bernsteinCutoff r x * weight 2 x) S (topCutoff r) x := by
  obtain ⟨M,hm,h⟩ := Cutoff.radial
  have hm' := zero_lt_one.trans_le hm
  have hc := zero_lt_one.trans_le (Cutoff.scale_ge_one hm 1)
  refine ⟨M*L+4*(Cutoff.scale M 1*L),by positivity,?_⟩
  intro r S x hr hs hx
  have h₀ := localizer (h r hr) hm' hs hx
  have h₁ := (localizer ((h r hr).all hm (bernsteinCutoff_smooth r) 1) hc hs hx).pow
    (weightedCutoff_smooth _ (bernsteinCutoff_smooth _))
  have hz : weightedCutoff 0 (bernsteinCutoff r) = bernsteinCutoff r := by
    funext y; simp [weightedCutoff]
  rw [hz,show weight 0 x = 1 by simp [weight]] at h₀
  rw [weighted_value,mul_assoc,← weight_add] at h₁
  exact ⟨h₀.mono (le_add_of_nonneg_right (by positivity)),
    h₁.mono (le_add_of_nonneg_left (by positivity))⟩

end Cut

end Landau

end FengWangKac
